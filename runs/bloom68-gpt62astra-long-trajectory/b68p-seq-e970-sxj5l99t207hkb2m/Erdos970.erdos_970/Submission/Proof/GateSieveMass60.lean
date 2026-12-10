import Submission.Proof.GateDefs60
import Submission.Proof.BrunBands

/-! The local truncation error and augmentation ratio for nonconstant mask densities. -/
namespace Erdos970.Research.Gate60.SieveAux
open Finset
open Brun (block cut)
noncomputable section

/-- Independent joint hit weight. -/
def wt (ρ : ℕ → ℝ) (A : Finset ℕ) := ∏ p ∈ A, ρ p

/-- Weighting each subset by `2 ^ A.card` controls the omitted tail. -/
def boost (ρ : ℕ → ℝ) (P : Finset ℕ) := ∏ p ∈ P, (1 + 2 * ρ p)

theorem wt_nonneg {ρ : ℕ → ℝ} {A : Finset ℕ} (h : ∀ p ∈ A, 0 ≤ ρ p) : 0 ≤ wt ρ A :=
  prod_nonneg h

private theorem expansion (ρ : ℕ → ℝ) (P : Finset ℕ) (c : ℝ) :
    ∑ A ∈ P.powerset, c ^ A.card * wt ρ A = ∏ p ∈ P, (1 + c * ρ p) := by
  rw [prod_one_add]
  simp only [wt, prod_mul_distrib, prod_const]

private theorem signed_bound (F : Finset (Finset ℕ)) (f : Finset ℕ → ℝ) :
    |∑ A ∈ F, (-1 : ℝ) ^ A.card * f A| ≤ ∑ A ∈ F, |f A| := by
  simpa only [abs_mul, abs_neg_one_pow, one_mul] using
    abs_sum_le_sum_abs (fun A : Finset ℕ => (-1 : ℝ) ^ A.card * f A) F

private theorem weighted_bound {ρ : ℕ → ℝ} {P : Finset ℕ} (hρ : ∀ p ∈ P, 0 ≤ ρ p)
    {F : Finset (Finset ℕ)} (hF : F ⊆ P.powerset) {k : ℕ} (hk : ∀ A ∈ F, k ≤ A.card) :
    (2 : ℝ)^k * (∑ A ∈ F, wt ρ A) ≤ boost ρ P := by
  have hpos {A : Finset ℕ} (hA : A ∈ P.powerset) := wt_nonneg (fun p hp => hρ p (mem_powerset.mp hA hp))
  rw [mul_sum]
  calc
    _ ≤ ∑ A ∈ F, (2 : ℝ)^A.card * wt ρ A := sum_le_sum fun A hA =>
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hk A hA)) (hpos (hF hA))
    _ ≤ ∑ A ∈ P.powerset, (2 : ℝ)^A.card * wt ρ A :=
      sum_le_sum_of_subset_of_nonneg hF fun A hA _ => mul_nonneg (by positivity) (hpos hA)
    _ = boost ρ P := expansion ρ P 2

private theorem cut_sub (P : Finset ℕ) (u : ℕ) : cut P u ⊆ P.powerset := filter_subset _ _

private theorem tail {ρ : ℕ → ℝ} {P : Finset ℕ} (hρ : ∀ p ∈ P, 0 ≤ ρ p) (u : ℕ) :
    |(∑ A ∈ cut P u, (-1 : ℝ)^A.card * wt ρ A) - vol ρ P| ≤ boost ρ P * ((2 : ℝ)^u)⁻¹ := by
  let F := P.powerset \ cut P u
  have hsize (A : Finset ℕ) (hA : A ∈ F) : u ≤ A.card := by
    obtain ⟨hAP, hn⟩ := mem_sdiff.mp hA
    exact le_of_lt <| lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hAP, h⟩)
  have hsigned : ∑ A ∈ P.powerset, (-1 : ℝ)^A.card * wt ρ A = vol ρ P := by
    simpa only [vol, sub_eq_add_neg, neg_one_mul] using expansion ρ P (-1)
  calc
    _ = |∑ A ∈ F, (-1 : ℝ)^A.card * wt ρ A| := by
      rw [abs_sub_comm _ (vol ρ P), ← hsigned, ← sum_sdiff_eq_sub (cut_sub P u)]
    _ ≤ ∑ A ∈ F, |wt ρ A| := signed_bound F (wt ρ)
    _ = ∑ A ∈ F, wt ρ A := sum_congr rfl fun A hA => abs_of_nonneg <|
      wt_nonneg fun p hp => hρ p (mem_powerset.mp (mem_sdiff.mp hA).1 hp)
    _ ≤ _ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact weighted_bound hρ (F := F) sdiff_subset hsize

/-- Each retained joint row costs one absolute error, regardless of the number of observations. -/
theorem eval_cut {ρ : ℕ → ℝ} {P : Finset ℕ} (hρ : ∀ p ∈ P, 0 ≤ ρ p)
    {b δ F : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (u : ℕ) (f : Finset ℕ → ℝ)
    (hf : ∀ A ∈ cut P u, |f A - b * wt ρ A| ≤ b * δ * wt ρ A + F) :
    |(∑ A ∈ cut P u, (-1 : ℝ)^A.card * f A) - b * vol ρ P| ≤
      b * boost ρ P * (δ + ((2 : ℝ)^u)⁻¹) + F * (cut P u).card := by
  let W := ∑ A ∈ cut P u, (-1 : ℝ)^A.card * wt ρ A
  have hcut : ∑ A ∈ cut P u, wt ρ A ≤ boost ρ P := by
    simpa only [pow_zero, one_mul] using weighted_bound hρ (cut_sub P u)
      (fun A _ => Nat.zero_le A.card)
  have hrow : |(∑ A ∈ cut P u, (-1 : ℝ)^A.card * f A) - b * W| ≤
      b * δ * boost ρ P + F * (cut P u).card := calc
    _ = |∑ A ∈ cut P u, (-1 : ℝ)^A.card * (f A - b * wt ρ A)| := by
      simp only [W, mul_sum, mul_sub, sum_sub_distrib, mul_left_comm]
    _ ≤ ∑ A ∈ cut P u, (b * δ * wt ρ A + F) := (signed_bound _ _).trans (sum_le_sum hf)
    _ = b * δ * (∑ A ∈ cut P u, wt ρ A) + F * (cut P u).card := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul']
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hcut (mul_nonneg hb hδ)) _
  have htail : |b * W - b * vol ρ P| ≤ b * (boost ρ P * ((2 : ℝ)^u)⁻¹) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (tail hρ u) hb
  calc
    _ ≤ |(∑ A ∈ cut P u, (-1 : ℝ)^A.card * f A) - b * W| + |b * W - b * vol ρ P| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hrow htail
    _ = _ := by ring

private theorem oneAddProd_le {P : Finset ℕ} {ρ : ℕ → ℝ} (hρ : ∀ p ∈ P, 0 ≤ ρ p)
    (c : ℝ) (hc : 0 ≤ c) : ∏ p ∈ P, (1 + c * ρ p) ≤ Real.exp (c * ∑ p ∈ P, ρ p) := by
  rw [mul_sum, Real.exp_sum]
  refine prod_le_prod (fun p hp => by have := hρ p hp; positivity) fun p _ => ?_
  exact (add_comm 1 _).le.trans <| Real.add_one_le_exp (c * ρ p)

/-- On a single band the reciprocal mass is ≤ 32, hence the density mass is ≤ 96.
The factor `1+9*x` pays for `(1-x)⁻¹` even at the endpoint `x = 8/9`. -/
theorem block_boost {S : Finset ℕ} {ρ : ℕ → ℝ} (hS : ∀ p ∈ S, p.Prime)
    (hρ : ∀ p ∈ S, 0 ≤ ρ p ∧ ρ p ≤ 3 / (p : ℝ) ∧ ρ p ≤ 8/9) (j : ℕ) :
    boost ρ (block S j) ≤ (2 : ℝ)^2112 * vol ρ (block S j) := by
  let P := block S j
  have hp (p : ℕ) (h : p ∈ P) := hρ p (mem_filter.mp h).1
  have h₀ (p : ℕ) (h : p ∈ P) := (hp p h).1
  have h₁ (p : ℕ) (h : p ∈ P) : 0 < 1 - ρ p := by linarith only [(hp p h).2.2]
  have hmass : ∑ p ∈ P, ρ p ≤ 96 := calc
    _ ≤ ∑ p ∈ P, 3 * (p : ℝ)⁻¹ := sum_le_sum fun p h => by simpa only [div_eq_mul_inv] using (hp p h).2.1
    _ ≤ _ := by rw [← mul_sum]; linarith only [Brun.block_sum_inv_le hS j]
  have hv : 0 < vol ρ P := prod_pos h₁
  have hinv : (vol ρ P)⁻¹ ≤ ∏ p ∈ P, (1 + 9 * ρ p) := by
    unfold vol
    rw [← prod_inv_distrib]
    refine prod_le_prod (fun p h => (inv_pos.mpr (h₁ p h)).le) fun p h => ?_
    apply (inv_le_iff_one_le_mul₀ (h₁ p h)).mpr
    nlinarith only [mul_nonneg (h₀ p h) (show 0 ≤ 8 - 9 * ρ p by linarith only [(hp p h).2.2])]
  apply (div_le_iff₀ hv).mp
  calc
    boost ρ P / vol ρ P = boost ρ P * (vol ρ P)⁻¹ := div_eq_mul_inv ..
    _ ≤ Real.exp (2 * ∑ p ∈ P, ρ p) * Real.exp (9 * ∑ p ∈ P, ρ p) :=
      mul_le_mul (oneAddProd_le h₀ 2 (by norm_num)) (hinv.trans (oneAddProd_le h₀ 9 (by norm_num)))
        (inv_nonneg.mpr hv.le) (Real.exp_pos _).le
    _ ≤ Real.exp ((2112 : ℕ) * Real.log 2) := by
      rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_ofNat]
      linarith only [hmass, Real.log_two_gt_d9]
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

end
end Erdos970.Research.Gate60.SieveAux
