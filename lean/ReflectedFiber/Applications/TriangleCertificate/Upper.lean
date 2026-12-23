module

public import ReflectedFiber.Applications.TriangleCertificate.Compute
public import ReflectedFiber.Applications.TriangleCertificate.Jobs

/-!
# The sum at `t = 0.071266463`

The integers are recomputed by the kernel (`decide +kernel`, not `native_decide`). The checks are
sequential to limit the memory. The file takes about 40 s and 2.4 GB.
-/

@[expose] public section

namespace ReflectedFiber.TriangleCertificate

set_option Elab.async false
set_option maxRecDepth 100000

/-- The contributions of the lists `jobs 0, ..., jobs 9` at the upper end. -/
def sumsUpper : ℕ → ℕ
  | 0 => 6344048552620961081959706218588625703604483421970598832962912016384
  | 1 => 18635601327957783795488903102139936095414766992530199345200874544
  | 2 => 70669807080093918679589023435212812032895477280120753088146550492
  | 3 => 23639694539579317152782704681068278027216154783692287951375927192
  | 4 => 80741221438919490378890241892454384935542574023210232896612796636
  | 5 => 64640100602854503873874062707638912157415063711225149896357977524
  | 6 => 54433949969375175478981823487217050499505985503058418053842771424
  | 7 => 58336233991885475349931109920691050321945115836050333423027211172
  | 8 => 14106164032840260389474641861872002286806132129167296293463802700
  | 9 => 10735291752722525345855823762954940618831929797411371633451713516
  | _ => 0

theorem weightedUpper_0 : weighted qUpper (jobs 0) = sumsUpper 0 := by decide +kernel

theorem weightedUpper_1 : weighted qUpper (jobs 1) = sumsUpper 1 := by decide +kernel

theorem weightedUpper_2 : weighted qUpper (jobs 2) = sumsUpper 2 := by decide +kernel

theorem weightedUpper_3 : weighted qUpper (jobs 3) = sumsUpper 3 := by decide +kernel

theorem weightedUpper_4 : weighted qUpper (jobs 4) = sumsUpper 4 := by decide +kernel

theorem weightedUpper_5 : weighted qUpper (jobs 5) = sumsUpper 5 := by decide +kernel

theorem weightedUpper_6 : weighted qUpper (jobs 6) = sumsUpper 6 := by decide +kernel

theorem weightedUpper_7 : weighted qUpper (jobs 7) = sumsUpper 7 := by decide +kernel

theorem weightedUpper_8 : weighted qUpper (jobs 8) = sumsUpper 8 := by decide +kernel

theorem weightedUpper_9 : weighted qUpper (jobs 9) = sumsUpper 9 := by decide +kernel

theorem weightedUpper : ∀ k < 10, weighted qUpper (jobs k) = sumsUpper k
  | 0, _ => weightedUpper_0
  | 1, _ => weightedUpper_1
  | 2, _ => weightedUpper_2
  | 3, _ => weightedUpper_3
  | 4, _ => weightedUpper_4
  | 5, _ => weightedUpper_5
  | 6, _ => weightedUpper_6
  | 7, _ => weightedUpper_7
  | 8, _ => weightedUpper_8
  | 9, _ => weightedUpper_9
  | n + 10, h => absurd h (by simp)

end ReflectedFiber.TriangleCertificate
