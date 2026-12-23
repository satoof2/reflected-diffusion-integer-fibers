module

public import ReflectedFiber.Applications.TriangleCertificate.Compute
public import ReflectedFiber.Applications.TriangleCertificate.Jobs

/-!
# The sum at `t = 0.071266462`

The integers are recomputed by the kernel (`decide +kernel`, not `native_decide`). The checks are
sequential to limit the memory. The file takes about 40 s and 2.4 GB.
-/

@[expose] public section

namespace ReflectedFiber.TriangleCertificate

set_option Elab.async false
set_option maxRecDepth 100000

/-- The contributions of the lists `jobs 0, ..., jobs 9` at the lower end. -/
def sumsLower : ℕ → ℕ
  | 0 => 6344048675428209405986001359017785005027278358680999665517964079104
  | 1 => 18635601723779313258496430765943718241869318994286334362835199552
  | 2 => 70669808424922903957846006557783652034814914100809737998204860564
  | 3 => 23639694794342532184863995907552497267109529418231434121750309860
  | 4 => 80741222778348336087212670543203647213015269115408755696112864588
  | 5 => 64640101784230488380763537323551847849797005981702536555559907004
  | 6 => 54433950859025861034503630978710126735038150970528979710490880938
  | 7 => 58336235048894607013666001894866373375611903195547030838094678624
  | 8 => 14106164173709996760592253128315518195068935609721453101364972616
  | 9 => 10735292102957143229110838088851477639902969883385902497410566464
  | _ => 0

theorem weightedLower_0 : weighted qLower (jobs 0) = sumsLower 0 := by decide +kernel

theorem weightedLower_1 : weighted qLower (jobs 1) = sumsLower 1 := by decide +kernel

theorem weightedLower_2 : weighted qLower (jobs 2) = sumsLower 2 := by decide +kernel

theorem weightedLower_3 : weighted qLower (jobs 3) = sumsLower 3 := by decide +kernel

theorem weightedLower_4 : weighted qLower (jobs 4) = sumsLower 4 := by decide +kernel

theorem weightedLower_5 : weighted qLower (jobs 5) = sumsLower 5 := by decide +kernel

theorem weightedLower_6 : weighted qLower (jobs 6) = sumsLower 6 := by decide +kernel

theorem weightedLower_7 : weighted qLower (jobs 7) = sumsLower 7 := by decide +kernel

theorem weightedLower_8 : weighted qLower (jobs 8) = sumsLower 8 := by decide +kernel

theorem weightedLower_9 : weighted qLower (jobs 9) = sumsLower 9 := by decide +kernel

theorem weightedLower : ∀ k < 10, weighted qLower (jobs k) = sumsLower k
  | 0, _ => weightedLower_0
  | 1, _ => weightedLower_1
  | 2, _ => weightedLower_2
  | 3, _ => weightedLower_3
  | 4, _ => weightedLower_4
  | 5, _ => weightedLower_5
  | 6, _ => weightedLower_6
  | 7, _ => weightedLower_7
  | 8, _ => weightedLower_8
  | 9, _ => weightedLower_9
  | n + 10, h => absurd h (by simp)

end ReflectedFiber.TriangleCertificate
