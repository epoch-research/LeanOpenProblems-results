import Submission.Upper.Interface

/-! Threshold extension does not change any shorter good or heavy paths. -/
namespace Erdos571.Upper
open Finset

namespace FPath
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Goodness at length `k` uses exactly the thresholds at indices at most `k`. -/
theorem good_congr {C D : ℕ → ℕ} (k : ℕ)
    (h : ∀ i, i ≤ k → C i = D i) (p : FPath G k) :
    Good C k p ↔ Good D k p := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hadm (q : FPath G k) : Admissible C k q ↔ Admissible D k q := by
      unfold Admissible
      apply forall_congr'; intro a
      apply forall_congr'; intro b
      apply forall_congr'; intro hab
      apply forall_congr'; intro hb
      apply forall_congr'; intro hbk
      exact ih b hbk (fun i hi => h i (hi.trans (le_of_lt hbk))) _
    rw [good_iff, good_iff, hadm, h k le_rfl]
    have he : admissiblePaths (G := G) C k p.val.start p.val.finish =
        admissiblePaths (G := G) D k p.val.start p.val.finish := by
      ext q
      simp only [mem_admissiblePaths, hadm]
    rw [he]

theorem admissible_congr {C D : ℕ → ℕ} (k : ℕ)
    (h : ∀ i, i < k → C i = D i) (p : FPath G k) :
    Admissible C k p ↔ Admissible D k p := by
  unfold Admissible
  apply forall_congr'; intro a
  apply forall_congr'; intro b
  apply forall_congr'; intro hab
  apply forall_congr'; intro hb
  apply forall_congr'; intro hbk
  exact good_congr b (fun i hi => h i (hi.trans_lt hbk)) _

theorem heavy_congr {C D : ℕ → ℕ} (k : ℕ)
    (h : ∀ i, i ≤ k → C i = D i) (p : FPath G k) :
    Heavy C k p ↔ Heavy D k p := by
  rw [Heavy, Heavy, good_congr k h, admissible_congr k (fun i hi => h i hi.le)]

theorem collisionConstant_congr {C D : ℕ → ℕ} (k : ℕ)
    (h : ∀ i, i < k → C i = D i) : collisionConstant C k = collisionConstant D k := by
  apply sum_congr rfl
  intro i hi
  have hi0 : 0 < i.val := (mem_Ioo.mp hi).1
  have hik : i.val < k := (mem_Ioo.mp hi).2
  rw [h i.val hik, h (k - i.val) (by omega)]
end FPath

theorem heavyCount_congr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C D : ℕ → ℕ} (k : ℕ)
    (h : ∀ i, i ≤ k → C i = D i) : heavyCount G C k = heavyCount G D k := by
  classical
  unfold heavyCount
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, FPath.heavy_congr k h]
end Erdos571.Upper
