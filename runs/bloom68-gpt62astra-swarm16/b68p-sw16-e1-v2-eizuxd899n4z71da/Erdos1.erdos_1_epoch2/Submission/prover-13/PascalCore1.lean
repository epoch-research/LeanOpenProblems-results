import Submission.PascalAdapt1
import Submission.PascalTail7

/-! ## Single Pascal blocks of arbitrary prescribed height. -/

namespace PascalCore1
open Finset Matrix PascalMatrix2

/-- Every prescribed height is attained by a block whose normalized determinant
is at most three quarters. -/
theorem core (r : ℕ) : ∃ n : ℕ, 0 < n ∧ ∃ B : Matrix (Fin n) (Fin n) ℤ,
    0 < B.det ∧ (B.det : ℝ) ≤ (2:ℝ)^n * (3/4) ∧
    ∀ z : Fin n → ℤ, z ≠ 0 → (∀ i, |(B *ᵥ z) i| ≤ 1) →
      (r : ℤ) ≤ |∑ i, (B *ᵥ z) i| := by
  classical
  obtain ⟨m,a,hm,_,ha,harm,hstrict,hlarge⟩ := PascalTail7.tail_mass_exists r
  let T := mat a hm
  let e := Fintype.equivFin (Idx m)
  let n := Fintype.card (Idx m)
  let B := Matrix.reindex e e T
  have hdet : B.det = T.det := det_reindex_self e T
  let M := PascalHarm13.mass a m 0 0
  have hl : (M : ℝ) < (2:ℝ)^m := by
    exact_mod_cast (show M < 2^m by simpa [M, PascalHarm13.mass] using hstrict)
  have hu : (2:ℝ)^m ≤ 4*(M:ℝ) := by
    exact_mod_cast (show 2^m ≤ 4*M by simpa [M, PascalHarm13.mass] using hlarge)
  have hform : (B.det : ℝ) = (2:ℝ)^n * (1 - (M : ℝ)/2^m) := by
    rw [hdet]; exact det_mat a hm
  have hp : 0 < (2:ℝ)^m := by positivity
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨root hm⟩
  refine ⟨n,hn,B,?_,?_,?_⟩
  · have hh : 0 < (B.det : ℝ) := by rw [hform]; exact mul_pos (by positivity) (sub_pos.mpr ((div_lt_one hp).2 hl))
    exact_mod_cast hh
  · rw [hform]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hv : (1:ℝ)/4 ≤ (M:ℝ)/2^m := (le_div_iff₀ hp).mpr (by linarith)
    linarith
  · intro z hz hs
    let w : Idx m → ℤ := z ∘ e
    have heq (i : Idx m) : (B *ᵥ z) (e i) = (T *ᵥ w) i := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← e.sum_comp (fun j => B (e i) j * z j)]
      simp [B, w]
    have hne : w ≠ 0 := by
      intro he
      apply hz; funext j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact congrFun he i
    have hsum := PascalAdapt1.short_height hm (by omega : a ≤ m+1) w hne (fun i => (heq i) ▸ hs (e i))
    rw [← e.sum_comp (fun i => (B *ᵥ z) i)]
    simp only [heq]
    exact le_trans (by omega) hsum

end PascalCore1
