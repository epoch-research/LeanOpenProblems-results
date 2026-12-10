import Submission.E97ConfigDef

/-! # Sums over paired bits with the same sign mask -/

namespace E97

variable {J : Type} [Fintype J] [DecidableEq J]

private theorem sum_mask_fibers (A : Finset (J × Bool)) (f : J × Bool → ℝ) :
    (∑ b ∈ A, f b) = ∑ k, ((if (k, true) ∈ A then f (k, true) else 0) +
      (if (k, false) ∈ A then f (k, false) else 0)) := by
  calc
    _ = ∑ b : J × Bool, if b ∈ A then f b else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]

/-- Opposite weights on a pair cancel on full fibers and read the sign on singleton fibers. -/
theorem signed_sum_mask (A : Finset (J × Bool)) (c : J → ℝ) :
    (∑ b ∈ A, (if b.2 then c b.1 else -(c b.1))) = ∑ j, (sgn A j : ℝ) * c j := by
  rw [sum_mask_fibers]
  apply Finset.sum_congr rfl
  intro k _
  by_cases ht : (k, true) ∈ A <;> by_cases hf : (k, false) ∈ A <;> simp [sgn, ht, hf]

/-- The full fibers carry both weights; the remaining contribution depends only on `sgn A`. -/
private theorem sum_split_full (A : Finset (J × Bool)) (f : J × Bool → ℝ) :
    (∑ b ∈ A, f b) = (∑ k ∈ full A, (f (k, false) + f (k, true))) +
      ∑ k, (if sgn A k = 1 then f (k, true) else if sgn A k = -1 then f (k, false) else 0) := by
  rw [sum_mask_fibers, full, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases ht : (k, true) ∈ A <;> by_cases hf : (k, false) ∈ A <;> simp [sgn, ht, hf, add_comm]

/-- Within a level and sign class, the difference comes entirely from the variable full pair. -/
theorem sum_diff_same {J E : Type} [Fintype J] [Fintype E] [DecidableEq J] [DecidableEq E]
    (cfg : ConfigData J E) {i j : E} (hl : cfg.lev i = cfg.lev j)
    (hs : sgn (cfg.sel i) = sgn (cfg.sel j)) (f : J × Bool → ℝ) :
    (∑ b ∈ cfg.sel j, f b) - (∑ b ∈ cfg.sel i, f b) =
      (f (cfg.var j, false) + f (cfg.var j, true)) -
      (f (cfg.var i, false) + f (cfg.var i, true)) := by
  rw [sum_split_full (cfg.sel j), sum_split_full (cfg.sel i), cfg.full_eq j, cfg.full_eq i,
    Finset.sum_insert (cfg.var_not_mem j), Finset.sum_insert (cfg.var_not_mem i),
    cfg.fixedFull_eq i j hl hs, hs]
  abel

/-- Distinct selections in the same level and sign class have distinct variable pairs. -/
theorem var_ne_of_ne {J E : Type} [Fintype J] [Fintype E] [DecidableEq J] [DecidableEq E]
    (cfg : ConfigData J E) {i j : E} (hl : cfg.lev i = cfg.lev j)
    (hs : sgn (cfg.sel i) = sgn (cfg.sel j)) (hij : i ≠ j) : cfg.var i ≠ cfg.var j := by
  intro hv
  apply hij
  apply cfg.sel_inj
  ext b
  have h := sum_diff_same cfg hl hs (fun a => if a = b then 1 else 0)
  rw [hv, sub_self, sub_eq_zero] at h
  by_cases hi : b ∈ cfg.sel i <;> by_cases hj : b ∈ cfg.sel j <;> simp [hi, hj] at h ⊢

end E97
