import Submission.RandomFinite

/-! # Size-stratified union bounds and logarithmic budgets -/

namespace EG.Random
noncomputable section
open Finset
open scoped BigOperators
variable {V Ω : Type*} [Fintype Ω]

/-- Size-stratified union bound over nonempty fingerprints in `S`. At size `r`, there
are at most `n^r` fingerprints. One application can already include several tests per
fingerprint in its event `B R`. -/
theorem prob_by_size (S : Finset V) (B : Finset V → Ω → Prop) {n : ℕ} (hn : S.card ≤ n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ R ⊆ S, R.Nonempty → prob (B R) ≤ a * b^R.card) :
    prob (fun ω => ∃ R ⊆ S, R.Nonempty ∧ B R ω) ≤
      a * ∑ j ∈ range S.card, ((n:ℝ)*b)^(j+1) := by
  classical
  let L (j : ℕ) (ω : Ω) := ∃ R ∈ S.powersetCard (j+1), B R ω
  have hj (j : ℕ) : prob (L j) ≤ a*((n:ℝ)*b)^(j+1) := by
    have hc : (S.powersetCard (j+1)).card ≤ n^(j+1) := by
      rw [card_powersetCard]; exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hn _)
    calc _ ≤ ∑ R ∈ S.powersetCard (j+1), prob (B R) := prob_exists_le_sum _ _
         _ ≤ ∑ _R ∈ S.powersetCard (j+1), a*b^(j+1) := by
              apply sum_le_sum; intro R hR; obtain ⟨hS,hr⟩ := mem_powersetCard.mp hR
              simpa only [hr] using h R hS (card_pos.mp (by omega))
         _ = ((S.powersetCard (j+1)).card : ℝ) * (a*b^(j+1)) := by simp
         _ ≤ (n:ℝ)^(j+1) * (a*b^(j+1)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
         _ = a*((n:ℝ)*b)^(j+1) := by rw [mul_pow]; ring
  calc _ ≤ prob (fun ω => ∃ j ∈ range S.card, L j ω) := by
            apply prob_mono; rintro ω ⟨R,hR,hne,hB⟩
            have hpos := card_pos.mpr hne
            have hle := card_le_card hR
            exact ⟨R.card-1,mem_range.mpr (by omega),R,mem_powersetCard.mpr ⟨hR,by omega⟩,hB⟩
       _ ≤ _ := prob_exists_le_sum _ _
       _ ≤ _ := sum_le_sum fun j _ => hj j
       _ = _ := (mul_sum ..).symm

/-- Sum of the geometric tail starting at exponent one, uniformly in the number of strata. -/
theorem sum_geom_succ_le {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2) (k : ℕ) :
    ∑ j ∈ range k, q^(j+1) ≤ 2*q := by
  simp_rw [pow_succ]; rw [← sum_mul]; gcongr
  calc _ ≤ ∑ j ∈ range k, (1/(2:ℝ))^j := sum_le_sum fun j _ => pow_le_pow_left₀ hq hq' j
       _ ≤ _ := sum_geometric_two_le k

/-- The logarithm used in all scaling inequalities. -/
def logOrder (n : ℕ) : ℝ := Real.log (2*(n:ℝ))

/-- Polynomial failure budget for a single cluster/color or a single slice/color. -/
def failBound (n : ℕ) : ℝ := ((2*(n:ℝ))^20)⁻¹

theorem logOrder_half_le {n : ℕ} (hn : 2 ≤ n) : 1/2 ≤ logOrder n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ 2*(n:ℝ))
  unfold logOrder; linarith only [Real.log_two_gt_d9,h]

theorem exp_neg_logOrder {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Real.exp (-(k:ℝ)*logOrder n) = ((2*(n:ℝ))^k)⁻¹ := by
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, logOrder, Real.exp_log (by positivity)]

theorem failBound_le_one {n : ℕ} (hn : 1 ≤ n) : failBound n ≤ 1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply inv_le_one_of_one_le₀; apply one_le_pow₀; linarith

/-- Numerical slack: six tests/tails per fingerprint, geometric ratio `n exp(-40L)`,
and one extra size tail `exp(-25L)` fit inside a single `(2n)^(-20)` budget. -/
theorem log_budget {n : ℕ} (hn : 2 ≤ n) :
    (n:ℝ)*Real.exp (-40*logOrder n) ≤ 1/2 ∧
    12*((n:ℝ)*Real.exp (-40*logOrder n)) + Real.exp (-25*logOrder n) ≤ failBound n := by
  let x := 2*(n:ℝ)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx4 : 4 ≤ x := by dsimp [x]; linarith
  have hx : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h20 : 24*(n:ℝ) ≤ x^20 := calc
    _ = 12*x := by dsimp [x]; ring
    _ ≤ x^2*x := mul_le_mul_of_nonneg_right (by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hx4 2]) hx0.le
    _ = x^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx (by decide : 3 ≤ 20)
  have h5 : 2 ≤ x^5 := (by linarith : 2 ≤ x).trans (le_self_pow₀ hx (by decide))
  have hp : 0 < x^20 := pow_pos hx0 _
  have h20' : 12*(n:ℝ) / x^20 ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith only [h20])
  have h5' : (x^5)⁻¹ ≤ 1/2 := by rw [← one_div]; exact (div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)).2 h5
  have hw : 12*((n:ℝ)*(x^40)⁻¹) ≤ 1/2 * (x^20)⁻¹ := calc
    _ = (12*(n:ℝ) / x^20) * (x^20)⁻¹ := by rw [show x^40 = x^20*x^20 by ring, mul_inv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h20' (inv_nonneg.mpr hp.le)
  have ht : (x^25)⁻¹ ≤ 1/2 * (x^20)⁻¹ := calc
    _ = (x^5)⁻¹ * (x^20)⁻¹ := by rw [show x^25 = x^5*x^20 by ring, mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_right h5' (inv_nonneg.mpr hp.le)
  have e40 := exp_neg_logOrder (by omega : 0 < n) 40
  have e25 := exp_neg_logOrder (by omega : 0 < n) 25
  norm_num only [Nat.cast_ofNat] at e40 e25
  rw [e40,e25]; change (n:ℝ)*(x^40)⁻¹ ≤ 1/2 ∧ 12*((n:ℝ)*(x^40)⁻¹)+(x^25)⁻¹ ≤ (x^20)⁻¹
  have h1 : (x^20)⁻¹ ≤ 1 := failBound_le_one (by omega : 1 ≤ n)
  constructor <;> linarith only [hw,ht,h1]

end
end EG.Random
