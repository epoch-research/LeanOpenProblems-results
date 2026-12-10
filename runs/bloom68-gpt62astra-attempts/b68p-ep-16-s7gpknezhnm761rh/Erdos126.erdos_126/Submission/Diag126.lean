import Submission.Base126

/-! Diagonal weight at a single prime for the restricted sums problem. -/
namespace Erdos126

/-- Removing the gcd from a sum costs at most `a.factorization p` powers of `p`. -/
private theorem pow_sub_val_le_two_mul_ht {p k a b : ℕ} (hp : Nat.Prime p)
    (ha : 0 < a) (hd : p ^ k ∣ a + b) : p ^ (k - a.factorization p) ≤ 2 * ht a b := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgs : g ∣ a + b := Nat.dvd_add hga (Nat.gcd_dvd_right a b)
  have hs : 0 < a + b := by omega
  have hq : 0 < (a + b) / g := Nat.div_pos (Nat.le_of_dvd hs hgs) hg
  have hgval : g.factorization p ≤ a.factorization p :=
    (Nat.factorization_le_iff_dvd hg.ne' ha.ne').2 hga p
  have hd' : p ^ (k - a.factorization p) ∣ (a + b) / g := by
    rw [hp.pow_dvd_iff_le_factorization hq.ne', Nat.factorization_div hgs, Finsupp.tsub_apply]
    exact tsub_le_tsub ((hp.pow_dvd_iff_le_factorization hs.ne').1 hd) hgval
  calc
    p ^ (k - a.factorization p) ≤ (a + b) / g := Nat.le_of_dvd hq hd'
    _ = a / g + b / g := Nat.add_div_of_dvd_right hga
    _ ≤ 2 * ht a b := by
      rw [two_mul]
      exact Nat.add_le_add (le_max_left _ _) (le_max_right _ _)

/-- The diagonal weight counts active levels above the valuation of `a`. A witness
at the deepest such level controls the count by its projective height with `a`. -/
theorem diag_weight_le {A : Finset ℕ} {p a : ℕ} {H : ℝ} (hp : Nat.Prime p) (ha : a ∈ A)
    (hA : ∀ x ∈ A, 0 < x) (h2 : Real.log 2 ≤ H) (hH : ∀ x ∈ A, ∀ y ∈ A, lh x y ≤ H) :
    weight A p a a ≤ 2 * H := by
  classical
  let T := (levels A).filter fun j => active A (p ^ j) a
  have hw : weight A p a a = Real.log p * T.card := by simp [weight, shared, together, T]
  rw [hw]
  rcases T.eq_empty_or_nonempty with hT | hT
  · rw [hT, Finset.card_empty, Nat.cast_zero, mul_zero]
    exact mul_nonneg (by norm_num) ((Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans h2)
  · let k := T.max' hT
    have hk : active A (p ^ k) a := (Finset.mem_filter.mp (T.max'_mem hT)).2
    obtain ⟨b, hb, hd⟩ := hk.2
    have hsub : T ⊆ Finset.Ioc (a.factorization p) k := by
      intro j hj
      have hjact : active A (p ^ j) a := (Finset.mem_filter.mp hj).2
      refine Finset.mem_Ioc.mpr ⟨lt_of_not_ge fun h => ?_, T.le_max' j hj⟩
      exact hjact.1 (dvd_mul_of_dvd_right ((hp.pow_dvd_iff_le_factorization (hA a ha).ne').2 h) 2)
    have hcard : T.card ≤ k - a.factorization p := by
      simpa only [Nat.card_Ioc] using Finset.card_le_card hsub
    have hpow : p ^ T.card ≤ 2 * ht a b :=
      (Nat.pow_le_pow_right hp.pos hcard).trans (pow_sub_val_le_two_mul_ht hp (hA a ha) hd)
    have hreal : (p : ℝ) ^ T.card ≤ 2 * (ht a b : ℝ) := by exact_mod_cast hpow
    have hpos : 0 < (p : ℝ) ^ T.card := pow_pos (by exact_mod_cast hp.pos) _
    have hht : 0 < (ht a b : ℝ) := by linarith only [hpos.trans_le hreal]
    calc
      Real.log p * T.card = Real.log ((p : ℝ) ^ T.card) := by rw [Real.log_pow, mul_comm]
      _ ≤ Real.log (2 * (ht a b : ℝ)) := Real.log_le_log hpos hreal
      _ = Real.log 2 + lh a b := Real.log_mul (by norm_num) hht.ne'
      _ ≤ 2 * H := by linarith only [h2, hH a ha b hb]

end Erdos126
