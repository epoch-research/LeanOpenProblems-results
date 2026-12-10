import Submission.RollNorm10
import Submission.RollRawMean27

/-! Normalize the unbuffered pair count by the two wall densities. -/

namespace Erdos66.Roll.Raw27
open Finset

variable (M : Model)

/-- Reindex a whole wall on the coordinates of a grid containing it. -/
private theorem den_eq_active_prod27 {u d t : ℕ} (hut : u ≤ M.left t) (htu : t ≤ u + d) :
    M.den t = ∏ c : Fin d, if c ∈ active M u d t then M.p (u + c.val) else 1 := by
  rw [prod_ite_mem_eq, Model.den]
  symm
  refine prod_bij (fun c _ ↦ u + c.val) (fun _ hc ↦ (mem_filter.mp hc).2) ?_ ?_ (fun _ _ ↦ rfl)
  · intro a _ b _ hab
    exact Fin.ext (Nat.add_left_cancel hab)
  · intro b hb
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hb
    let c : Fin d := ⟨b - u, by omega⟩
    have hc : u + c.val = b := by dsimp [c]; omega
    refine ⟨c, mem_filter.mpr ⟨mem_univ _, ?_⟩, hc⟩
    simpa only [hc] using hb

/-- On every coordinate the free mass and the two wall denominators together
supply exactly two factors of its prime. -/
theorem freeMass_mul_den_mul_den_eq {u d : ℕ} (t s : ℕ)
    (hut : u ≤ M.left t) (htu : t ≤ u + d) (hus : u ≤ M.left s) (hsu : s ≤ u + d) :
    freeMass M u d t s * M.den t * M.den s = ∏ c : Fin d, M.p (u + c.val) ^ 2 := by
  classical
  rw [freeMass, ← prod_ite_mem_eq (univ \ shared M u d t s),
    den_eq_active_prod27 M hut htu, den_eq_active_prod27 M hus hsu,
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun c _ ↦ ?_
  by_cases ht : c ∈ active M u d t <;> by_cases hs : c ∈ active M u d s <;>
    simp [shared, ht, hs, sq]

/-- The normalized unrestricted grid count is the uniform prefix average of
the shared-field solution counts with their two deterministic labels. -/
theorem gridDensity_eq_corr {u d : ℕ} (t s : ℕ) (z : WallGrid M u d)
    (hut : u ≤ M.left t) (htu : t ≤ u + d) (hus : u ≤ M.left s) (hsu : s ≤ u + d)
    (hA : ∀ c ∈ active M u d t, ∀ i < M.k t, (M.slope (u+c.val) i : ZMod (M.p (u+c.val))) ≠ 0)
    (hB : ∀ c ∈ active M u d s, ∀ j < M.k s, (M.slope (u+c.val) j : ZMod (M.p (u+c.val))) ≠ 0) :
    M.gridDensity u d t s (fun _ _ ↦ True) z =
      (∑ r : ZMod (M.U u), (singleCorr M t s z (M.label t r.val) (M.label s (z.1-r).val) : ℝ)) /
        (M.U u : ℝ) := by
  classical
  have hcard : Fintype.card (WallGrid M u d) = M.U u * (freeMass M u d t s * M.den t * M.den s) := by
    rw [M.wallGrid_card, freeMass_mul_den_mul_den_eq M t s hut htu hus hsu,
      Fin.prod_univ_eq_prod_range (fun i ↦ M.p (u+i) ^ 2)]
  have hc : (Fintype.card (WallGrid M u d) : ℝ) ≠ 0 := by positivity
  have hu : (M.U u : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (M.U u)
  rw [Model.gridDensity, div_eq_div_iff hc hu,
    sum_gridWeight_eq M t s z (fun _ _ ↦ True) hA hB, hcard]
  simp only [if_true, Model.label, Int.cast_mul, Int.cast_sum, Int.cast_natCast, Nat.cast_mul]
  ring

end Erdos66.Roll.Raw27

#print axioms Erdos66.Roll.Raw27.freeMass_mul_den_mul_den_eq
#print axioms Erdos66.Roll.Raw27.gridDensity_eq_corr
