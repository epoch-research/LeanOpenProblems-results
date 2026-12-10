import Submission.CycleDet
import Submission.CycleSep
import Submission.Subst

/-! # Iteration of the odd-cycle substitution

For any fixed number of old coordinates, a long enough odd cycle makes its
extra determinant factor arbitrarily close to one, while multiplying the
common column sum by `3/2`. Hence the determinant divided by the column sum
can be made arbitrarily small, preserving separation at every step.
-/

namespace E1

open Matrix Filter
open scoped BigOperators Matrix Topology

private theorem reindex_good {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Q : Matrix ι ι ℚ} {s : ℚ} (e : ι ≃ κ) (h : Good Q s) :
    Good (Matrix.reindex e e Q) s := by
  refine ⟨h.spos, (Matrix.det_reindex_self e Q).symm ▸ h.dpos, ?_, ?_⟩
  · intro j
    exact (e.symm.sum_comp (fun i => Q i (e.symm j))).trans (h.colsum _)
  · intro z hz hsmall
    have hz' : (fun i => z (e i)) = 0 := h.sep _ ((e.sum_comp z).trans hz) (by
      intro i
      have hi := hsmall (e i)
      simp only [Matrix.mulVec_apply_eq_sum, reindex_apply, submatrix_apply,
        e.symm_apply_apply] at hi ⊢
      rw [← e.sum_comp (fun j => Q i (e.symm j) * (z j : ℚ))] at hi
      simpa only [e.symm_apply_apply] using hi)
    funext j
    simpa only [e.apply_symm_apply, Pi.zero_apply] using congrFun hz' (e.symm j)

private theorem exists_cycle_length (h : ℕ) :
    ∃ k : ℕ, (1 + (1 / 2 : ℚ) ^ (2*k+1)) ^ h < 5/4 := by
  have hu : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun n => ⟨n, fun k hk => by omega⟩)
  have ht : Tendsto (fun k : ℕ => (1/2 : ℚ) ^ (2*k+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hu
  have hh : Tendsto (fun k : ℕ => (1 + (1/2 : ℚ) ^ (2*k+1)) ^ h) atTop (𝓝 1) := by
    simpa only [add_zero, one_pow] using (ht.const_add 1).pow h
  exact (hh.eventually_lt_const (by norm_num : (1 : ℚ) < 5/4)).exists

/-- Each step reduces the ratio by at least a constant factor. -/
private theorem good_iter (n : ℕ) :
    ∃ (d : ℕ) (Q : Matrix (Fin (d+1)) (Fin (d+1)) ℚ) (s : ℚ),
      Good Q s ∧ Q.det/s ≤ (5/6 : ℚ)^n := by
  induction n with
  | zero =>
    refine ⟨0, 1, 1, ⟨by norm_num, by simp, ?_, ?_⟩, by simp⟩
    · intro j
      change (∑ i : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℚ) i j) = 1
      simp only [Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · intro z _ h
      funext i
      have h' : |(z i : ℚ)| < 1 := by simpa using h i
      have h'' : |z i| < 1 := by exact_mod_cast h'
      obtain ⟨hl, hu⟩ := abs_lt.mp h''
      simp only [Pi.zero_apply]
      omega
  | succ n ih =>
    obtain ⟨d, Q, s, h, hb⟩ := ih
    obtain ⟨k, hk⟩ := exists_cycle_length (d+1)
    obtain ⟨R, hg, hd⟩ := subst_good h k (cycle_det k) (cycle_sep k)
    let d' := (2*k+1)*d + 2*k
    let e : Fin (2*k+1) × Fin (d+1) ≃ Fin (d'+1) :=
      Fintype.equivFinOfCardEq (by simp [d', Nat.mul_add, Nat.add_assoc])
    refine ⟨d', Matrix.reindex e e R, (3/2)*s, reindex_good e hg, ?_⟩
    rw [det_reindex_self, hd, Fintype.card_fin, pow_succ (5/6 : ℚ)]
    have hqs : 0 < Q.det/s := div_pos h.dpos h.spos
    have heq : (1+(1/2 : ℚ)^(2*k+1))^(d+1) * Q.det / (3/2*s) =
        (Q.det / s) * ((1+(1/2 : ℚ)^(2*k+1))^(d+1) * (2/3)) := by ring
    rw [heq]
    apply le_trans _ (mul_le_mul_of_nonneg_right hb (by norm_num : 0 ≤ (5/6 : ℚ)))
    apply mul_le_mul_of_nonneg_left _ hqs.le
    linarith

/-- A separating rational matrix with ratio smaller than any positive real bound. -/
theorem small_good {C : ℝ} (hC : 0 < C) :
    ∃ (d : ℕ) (Q : Matrix (Fin (d+1)) (Fin (d+1)) ℚ) (s : ℚ),
      Good Q s ∧ ((Q.det / s : ℚ) : ℝ) < C := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hC (by norm_num : (5/6 : ℝ) < 1)
  obtain ⟨d, Q, s, hg, hb⟩ := good_iter n
  refine ⟨d, Q, s, hg, lt_of_le_of_lt ?_ hn⟩
  simpa using (show ((Q.det / s : ℚ) : ℝ) ≤ (((5/6 : ℚ)^n : ℚ) : ℝ) by exact_mod_cast hb)

end E1
