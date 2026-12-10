import Submission.OddFilter
import Submission.FilterLattice
import Submission.CutLattice

/-!
# Iteration of the odd cycle construction

The cost in determinant of a block of length `2*k+1` tends to one, whereas its
column sum is always `3/2`. Thus we can pay for a whole layer of such blocks
with a determinant factor below `9/8`, no matter how many blocks are needed.
-/

namespace Erdos1

open Matrix Filter
open scoped BigOperators Topology

private theorem small_layer_cost (n : ℕ) :
    ∃ k : ℕ, (1 + (1/2:ℚ)^(2*k+1))^n < 9/8 := by
  have hm : Tendsto (fun k : ℕ ↦ 2*k+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun k ↦ by change k ≤ 2*k+1; omega) tendsto_id
  have hlim : Tendsto (fun k : ℕ ↦ (1/2 : ℚ)^(2*k+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℚ)) (by norm_num) (by norm_num)).comp hm
  exact (((hlim.const_add 1).pow n).eventually_lt tendsto_const_nhds (by norm_num : ((1:ℚ)+0)^n < 9/8)).exists

/-- Iterate, allowing the finite pointed index type to grow freely. -/
private theorem layer_seq (u : ℕ) :
    ∃ (τ : Type) (_ : Fintype τ) (_ : DecidableEq τ) (B : Matrix τ τ ℚ) (d : τ) (H : ℚ),
      0 < H ∧ 0 < |B.det| ∧ CubeAdmissible B ∧ LatticeColumnSums B d H ∧
        |B.det| ≤ (3/4:ℚ)^u * H := by
  induction u with
  | zero =>
    refine ⟨Fin 1, inferInstance, inferInstance, 1, 0, 1, by decide, by simp, ?_, ?_, by simp⟩
    · intro z hz
      funext i
      have hq : |(z i : ℚ)| < 1 := by simpa only [one_mulVec] using hz i
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast hq)
    · intro j
      fin_cases j
      simp [Matrix.one_apply]
  | succ u ih =>
    obtain ⟨τ, ft, de, B, d, H, hp, hd, ha, hs, hb⟩ := ih
    obtain ⟨k, hk⟩ := small_layer_cost (Fintype.card τ)
    let v : ℚ := 1+(1/2:ℚ)^(2*k+1)
    have hv : 0 < v := by dsimp [v]; positivity
    obtain ⟨ha', hs', hp', hd'⟩ := filterLattice_compose B (oddCyc k) d ha hs hp
      (oddCyc_col_sum k) (by norm_num) (oddCyc_det k) hv (oddCyc_filter k)
    refine ⟨τ × Fin (2*k+1), inferInstance, inferInstance, _, _, _, hp', ?_, ha', hs', ?_⟩
    · rw [hd']; exact mul_pos hd (pow_pos hv _)
    · rw [hd']
      have h1 := mul_le_mul_of_nonneg_left hk.le (abs_nonneg B.det)
      have h2 := mul_le_mul_of_nonneg_right hb (by norm_num : (0:ℚ) ≤ 9/8)
      calc
        _ ≤ |B.det| * (9/8) := h1
        _ ≤ ((3/4:ℚ)^u * H) * (9/8) := h2
        _ = _ := by rw [pow_succ]; ring

/-- Rational matrices with no nonzero integral parameter in the open unit cube and
arbitrarily small, nonzero chart determinant. -/
theorem thinLattice {ε : ℚ} (hε : 0 < ε) :
    ∃ (n : ℕ) (A : Matrix (Fin (n+1)) (Fin n) ℚ),
      (∀ z : Fin n → ℤ, (∀ i, |(A *ᵥ (fun j ↦ (z j : ℚ))) i| < 1) → z = 0) ∧
      (∀ j, ∑ i, A i j = 0) ∧ (A.submatrix Fin.castSucc id).det ≠ 0 ∧
      |(A.submatrix Fin.castSucc id).det| < ε := by
  obtain ⟨u, hu⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3/4:ℚ) < 1)
  obtain ⟨τ, ft, de, B, d, H, hp, hd, ha, hs, hb⟩ := layer_seq u
  obtain ⟨n, A, hsum, hdet, hlt, hadm⟩ := cutLattice_of_square B d (abs_pos.mp hd) hp hs
    (hb.trans_lt (mul_lt_mul_of_pos_right hu hp)) ha
  exact ⟨n, A, hadm, hsum, abs_pos.mp hdet, hlt⟩

end Erdos1
