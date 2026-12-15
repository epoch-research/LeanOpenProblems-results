import Submission.Setup

/-!
# Shift estimates for Kátai's argument

For distinct dilates the product with the conjugate has a nontrivial
approximate eigenvalue. Telescoping one difference on an arbitrary interval
costs only two endpoint terms. The dependence on the two dilates and on the
separation of the eigenvalues is recorded in `pairCost`.
-/

noncomputable section
namespace ET.KT
open Finset ComplexConjugate

lemma iterate {z : ℂ} (hz : ‖z‖ = 1) {g : ℕ → ℂ} {τ : ℝ}
    (hstep : ∀ n, ‖g (n+1) - z * g n‖ ≤ τ) (n k : ℕ) :
    ‖g (n+k) - z^k * g n‖ ≤ (k:ℝ)*τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc, Nat.cast_succ, add_mul, one_mul, add_comm _ τ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (z * g (n+k)) _).trans (add_le_add (hstep _) ?_)
    rw [← mul_sub, norm_mul, hz, one_mul]
    exact ih

def pair (g : ℕ → ℂ) (p q m : ℕ) := g (p*m) * conj (g (q*m))

def ratio (z : ℂ) (p q : ℕ) := z^p * conj (z^q)

lemma pair_bound {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (p q m : ℕ) :
    ‖pair g p q m‖ ≤ 1 := by
  rw [pair, norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans (hg _)

lemma pair_step {z : ℂ} (hz : ‖z‖ = 1) {g : ℕ → ℂ} {τ : ℝ}
    (hg : ∀ n, ‖g n‖ ≤ 1) (hstep : ∀ n, ‖g (n+1) - z * g n‖ ≤ τ) (p q m : ℕ) :
    ‖pair g p q (m+1) - ratio z p q * pair g p q m‖ ≤ ((p:ℝ)+q)*τ := by
  have hd (k : ℕ) : ‖g (k*(m+1)) - z^k * g (k*m)‖ ≤ (k:ℝ)*τ := by
    rw [Nat.mul_add, Nat.mul_one]
    exact iterate hz hstep _ _
  rw [pair, pair, ratio, mul_mul_mul_comm (z^p), ← map_mul, add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z^p * g (p*m) * conj (g (q*(m+1)))) _).trans
    (add_le_add ?_ ?_)
  · rw [← sub_mul, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans (hd p)
  · rw [← mul_sub, ← map_sub, norm_mul, Complex.norm_conj, norm_mul, norm_pow, hz, one_pow,
      one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg _)).trans (hd q)

lemma ratio_ne_one {z : ℂ} (hz : ‖z‖ = 1) (hirr : ∀ q : ℕ, 0 < q → z^q ≠ 1)
    {p q : ℕ} (hpq : p ≠ q) : ratio z p q ≠ 1 := by
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; norm_num)
  have h (a b : ℕ) (hlt : a < b) (he : z^a = z^b) : False := by
    apply hirr (b-a) (Nat.sub_pos_of_lt hlt)
    rw [pow_sub₀ z hz₀ hlt.le, he, mul_inv_cancel₀ (pow_ne_zero _ hz₀)]
  intro hr
  have he : z^p = z^q := by
    have he := congrArg (· * z^q) hr
    simpa only [ratio, mul_assoc, Complex.conj_mul', norm_pow, hz, one_pow,
      Complex.ofReal_one, mul_one, one_mul] using he
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact h p q hlt he
  · exact h q p hgt he.symm

lemma telescoping {F : ℕ → ℂ} (hF : ∀ m, ‖F m‖ ≤ 1) (a b : ℕ) :
    ‖∑ m ∈ Ioc a b, (F (m+1) - F m)‖ ≤ 2 := by
  by_cases h : a < b
  · rw [← Icc_add_one_left_eq_Ioc, sum_Icc_sub (Nat.add_one_le_iff.mpr h)]
    exact (norm_sub_le _ _).trans ((add_le_add (hF _) (hF _)).trans (by norm_num))
  · simp [Ioc_eq_empty h]

lemma shift_sum {F : ℕ → ℂ} {u : ℂ} {δ : ℝ} (hF : ∀ m, ‖F m‖ ≤ 1)
    (hstep : ∀ m, ‖F (m+1) - u * F m‖ ≤ δ) (a b : ℕ) :
    ‖u - 1‖ * ‖∑ m ∈ Ioc a b, F m‖ ≤ 2 + ((Ioc a b).card:ℝ)*δ := by
  have he : (u - 1) * (∑ m ∈ Ioc a b, F m) =
      (∑ m ∈ Ioc a b, (F (m+1) - F m)) - ∑ m ∈ Ioc a b, (F (m+1) - u * F m) := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sub_mul, one_mul]
    abel
  rw [← norm_mul, he]
  refine (norm_sub_le _ _).trans (add_le_add (telescoping hF a b) ?_)
  simpa only [sum_const, nsmul_eq_mul] using norm_sum_le_of_le (Ioc a b) fun m _ ↦ hstep m

def pairCost (z : ℂ) (p q : ℕ) : ℝ := (2 + 2*((p:ℝ)+q)) / ‖ratio z p q - 1‖

lemma pairCost_nonneg (z : ℂ) (p q : ℕ) : 0 ≤ pairCost z p q := by
  unfold pairCost
  positivity

/-- Once `Nτ ≥ 1`, the boundary contribution is absorbed in the error from the shift. -/
lemma off_diagonal {z : ℂ} (hz : ‖z‖ = 1) (hirr : ∀ q : ℕ, 0 < q → z^q ≠ 1)
    {N τ : ℝ} (hτ : 0 < τ) (hNτ : 1 ≤ N*τ) {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1)
    (hstep : ∀ n, ‖g (n+1) - z * g n‖ ≤ τ) {p q : ℕ} (hpq : p ≠ q)
    {a b : ℕ} (hc : ((Ioc a b).card:ℝ) ≤ 2*N) :
    ‖∑ m ∈ Ioc a b, pair g p q m‖ ≤ N*τ * pairCost z p q := by
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr (ratio_ne_one hz hirr hpq))
  calc
    _ ≤ (2 + (Ioc a b).card * (((p:ℝ)+q)*τ)) / ‖ratio z p q - 1‖ := by
      rw [le_div_iff₀ hpos, mul_comm]
      exact shift_sum (pair_bound hg p q) (pair_step hz hg hstep p q) a b
    _ ≤ (2*(N*τ) + 2*N * (((p:ℝ)+q)*τ)) / ‖ratio z p q - 1‖ := by
      gcongr
      linarith only [hNτ]
    _ = _ := by unfold pairCost; ring

end ET.KT
