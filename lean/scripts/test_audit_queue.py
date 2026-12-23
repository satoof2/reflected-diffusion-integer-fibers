#!/usr/bin/env python3
"""Tests of `audit-queue` in temporary projects with a fake `lake` and `check.sh`; Lean is not used.

    python3 scripts/test_audit_queue.py
"""
import json, os, re, shutil, signal, subprocess, sys, tempfile, time, unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
LAKE = "#!/bin/bash\nexit 0\n"
# Reads the verdict when it starts, like an audit that has loaded its files, ends when the file `go`
# exists, and reports overlaps.
CHECK = """#!/bin/bash
cd "$(dirname "$0")/.."
mkdir busy || echo overlap >> overlaps
echo run >> runs
code=$(cat verdict)
touch started
until [[ -e go || $SECONDS -gt 60 ]]; do sleep 0.02; done  # not forever if the tests are killed
rmdir busy
[[ -e silent ]] || for m in Main Test.Main; do echo "ReflectedFiber.$m: 1 declarations, axioms []"; done
exit "$code"
"""


class AuditQueue(unittest.TestCase):
    def setUp(self):
        self.root = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.root)
        self.write("scripts/lake", LAKE).chmod(0o755)
        self.write("scripts/check.sh", CHECK).chmod(0o755)
        shutil.copy(HERE / "audit-queue", self.root / "scripts")
        self.write("ReflectedFiber/Dep.lean", "module\n")
        self.write("ReflectedFiber/Main.lean", "module\npublic import ReflectedFiber.Dep\n")
        self.write("ReflectedFiber/Test/Main.lean", "import all ReflectedFiber.Main\n")
        self.write("ReflectedFiber/Other.lean", "module\n")
        self.write(".lake/build/lib/lean/ReflectedFiber/Dep.olean.private", "good")
        self.write("verdict", "0")

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def start(self, *args, **env):
        return subprocess.Popen([self.root / "scripts/audit-queue", *(args or ["main"])], text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                env={**os.environ, **env})

    def start_running(self, *args, **env):
        """Return once the audit of this request is running."""
        for name in ("started", "go"):
            (self.root / name).unlink(missing_ok=True)
        p = self.start(*args, **env)
        self.until(lambda: (self.root / "started").exists())
        return p

    def start_waiting(self, *args, **env):
        """Return once this request waits for the lock."""
        p = self.start(*args, **env)
        self.assertIn("waiting", p.stdout.readline())
        return p

    def until(self, condition):
        end = time.time() + 20
        while not condition():
            self.assertLess(time.time(), end, "timeout")
            time.sleep(0.02)

    def codes(self, *processes):
        """Let the running and all later audits end."""
        self.write("go", "")
        self.outputs = [p.communicate(timeout=60)[0] for p in processes]
        return [p.returncode for p in processes]

    def runs(self):
        self.assertFalse((self.root / "overlaps").exists(), "two audits at the same time")
        return (self.root / "runs").read_text().count("run")

    def test_later_request_runs_again(self):
        self.assertEqual(self.codes(self.start()), [0])
        self.assertEqual(self.codes(self.start()), [0])
        self.assertEqual(self.runs(), 2)

    def test_simultaneous_requests_cost_two_runs(self):
        first = self.start_running()
        others = [self.start_waiting() for _ in range(5)]
        self.assertEqual(self.codes(first, *others), [0] * 6)
        self.assertEqual(self.runs(), 2)
        self.assertEqual(sum("started after this request" in o for o in self.outputs), 4)
        self.assertTrue(all("ReflectedFiber.Main: 1 decl" in o for o in self.outputs))

    def test_run_started_before_the_request_is_not_used(self):
        """A dependency breaks after the first run has read it: later requests must see that."""
        first = self.start_running()
        self.write("verdict", "3")  # 1 would also be a Python error
        waiters = [self.start_waiting() for _ in range(2)]
        self.assertEqual(self.codes(first, *waiters), [0, 3, 3])

    def test_failure_is_not_shared(self):
        self.write("verdict", "3")
        first = self.start_running()
        waiters = [self.start_waiting() for _ in range(2)]
        self.assertEqual(self.codes(first, *waiters), [3, 3, 3])
        self.assertEqual(self.runs(), 3)

    def test_fresh_never_shares(self):
        first = self.start_running()
        waiters = [self.start_waiting("--fresh", "main") for _ in range(2)]
        self.assertEqual(self.codes(first, *waiters), [0, 0, 0])
        self.assertEqual(self.runs(), 3)

    def test_interrupted_run(self):
        """The audit is stopped with the request; the next one runs its own."""
        for s in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
            with self.subTest(s):
                first = self.start_running()
                waiter = self.start_waiting()
                (self.root / "busy").rmdir()
                first.send_signal(s)
                first.wait(timeout=20)
                self.assertEqual(self.codes(first, waiter), [128 + s, 0])
                self.assertNotIn("started after this request", self.outputs[1])
        self.runs()

    def test_killed_run(self):
        """After SIGKILL the audit goes on without its parent: it keeps the lock, proves nothing."""
        first = self.start_running()
        waiter = self.start_waiting()
        first.kill()
        first.wait()
        time.sleep(0.5)  # enough for the other request to start, if it could
        self.assertEqual(self.runs(), 1)
        self.write("verdict", "3")
        self.assertEqual(self.codes(first, waiter), [-signal.SIGKILL, 3])
        self.assertEqual(self.runs(), 2)

    def test_changed_inputs_are_inconclusive(self):
        for name in ("ReflectedFiber/Dep.lean", "scripts/AxiomAudit.lean",
                     ".lake/build/lib/lean/ReflectedFiber/Dep.olean.private"):
            with self.subTest(name):
                first = self.start_running()
                self.write(name, "changed")
                self.assertEqual(self.codes(first), [75])
                self.assertIn(name, self.outputs[0])
        first = self.start_running()
        self.write("ReflectedFiber/Other.lean", "not imported by the target")
        self.assertEqual(self.codes(first), [0])

    def test_unreported_module_is_inconclusive(self):
        self.write("silent", "")
        self.assertEqual(self.codes(self.start()), [75])

    def test_other_environment_is_not_shared(self):
        first = self.start_running()
        waiters = [self.start_waiting(LEAN_NUM_THREADS=str(n)) for n in (1, 2)]
        self.assertEqual(self.codes(first, *waiters), [0, 0, 0])
        self.assertEqual(self.runs(), 3)

    def test_unknown_variables_do_not_reach_the_audit(self):
        self.write("scripts/check.sh", CHECK.replace("rmdir busy", "rmdir busy; env > env"))
        self.assertEqual(self.codes(self.start(LEAN_PATH="/elsewhere", BASH_ENV="/nowhere")), [0])
        self.assertNotRegex((self.root / "env").read_text(), "LEAN_PATH|BASH_ENV")

    def test_deleted_state(self):
        """A run that lost its journal cannot be used, and does not disturb the new one."""
        first = self.start_running()
        waiter = self.start_waiting()
        shutil.rmtree(self.root / ".lake/audit")
        self.write("verdict", "3")
        self.assertEqual(self.codes(first, waiter), [0, 3])

    def test_deleted_state_keeps_exclusion(self):
        """A request that waited on the deleted file must lock the new one."""
        first = self.start_running()
        waiter = self.start_waiting()
        shutil.rmtree(self.root / ".lake/audit")
        for name in ("started", "runs"):
            (self.root / name).unlink()
        first.terminate()
        first.wait(timeout=20)
        (self.root / "busy").rmdir()  # before the waiter's audit, or that is reported as an overlap
        self.until(lambda: (self.root / "started").exists())
        (self.root / "overlaps").unlink(missing_ok=True)
        (self.root / "busy").mkdir(exist_ok=True)
        third = self.start_waiting()
        self.assertEqual(self.codes(first, waiter, third), [128 + signal.SIGTERM, 0, 0])
        self.runs()

    def test_torn_journal(self):
        self.write(".lake/audit/main.runs", '\n{"event": "start", "pi')
        self.assertEqual(self.codes(self.start()), [0])
        lines = (self.root / ".lake/audit/main.runs").read_text().splitlines()
        self.assertEqual([json.loads(x)["event"] for x in lines[2:] if x], ["start", "pass"])

    def test_targets_agree_with_check(self):
        text = (HERE / "check.sh").read_text()
        for target in ("main", "consequences"):
            modules = re.search(rf"^  {target}\)\n\s+modules=\((.*?)\)", text, re.M).group(1)
            self.assertIn(f'"{target}": [f"{{LIB}}.', (HERE / "audit-queue").read_text())
            listed = re.search(rf'"{target}": \[(.*?)\]', (HERE / "audit-queue").read_text()).group(1)
            self.assertEqual(modules.split(), re.findall(r'f"(.*?)"', listed.replace("{LIB}", "ReflectedFiber")))


def main():
    """The tests only wait for each other's processes, so run them side by side."""
    def run(test):
        test.run(result := unittest.TestResult())
        return test, result
    tests = list(unittest.defaultTestLoader.loadTestsFromTestCase(AuditQueue))
    with ThreadPoolExecutor(6) as pool:
        results = list(pool.map(run, tests))
    for test, result in results:
        print("ok  " if result.wasSuccessful() else "FAIL", test.id().split(".")[-1])
        for _, trace in result.failures + result.errors:
            print(trace)
    return not all(r.wasSuccessful() for _, r in results)


if __name__ == "__main__":
    sys.exit(main())
