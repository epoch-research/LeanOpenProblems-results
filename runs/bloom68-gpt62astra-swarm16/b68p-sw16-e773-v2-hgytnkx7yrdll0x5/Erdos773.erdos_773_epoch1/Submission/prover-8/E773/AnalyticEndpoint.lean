import Submission.E773.MatchedEndpoint
import Submission.E773.Atomic
import Submission.E773.RichEndpoint

/-! # A sufficient pair of chart estimates

The inverse estimate has a gain depending on the input chirp-flatness budget. The
Gram estimate is only for ordered pairs of possibly different real approximants.
The two estimates below are explicit hypotheses, not assumptions about the square
set. All choices of powers and all dependencies of their constants are local.
-/
noncomputable section
namespace E773.Matched
open Filter RateBudget
open RichEndpoint (richFilter)

/-- Mixed Gram estimate for one choice of the two atomic budgets, at one height.
Only a positive parity-pair mean needs to be preserved. -/
def MixedGram (Y : ℕ) (B₁ B₂ d E : ℝ) : Prop :=
  ∀ (g k : Wave), Supported Y g → Supported Y k →
    (∀ z, (g z).im = 0) → (∀ z, (k z).im = 0) →
    ChirpRep Y g B₁ → ChirpRep Y k B₂ →
    d * (max (parPair Y g k) 0)^2 - E ≤ (tradeForm Y g k g k).re

lemma mixedGram_of_square {Y : ℕ} {B₁ B₂ d E : ℝ} (hd : 0 ≤ d)
    (h : ∀ (g k : Wave), Supported Y g → Supported Y k →
      (∀ z, (g z).im = 0) → (∀ z, (k z).im = 0) →
      ChirpRep Y g B₁ → ChirpRep Y k B₂ →
      d * (parPair Y g k)^2 - E ≤ (tradeForm Y g k g k).re) : MixedGram Y B₁ B₂ d E := by
  intro g k sg sk hr sr hg hk
  apply le_trans _ (h g k sg sk hr sr hg hk)
  apply sub_le_sub_right _ E
  apply mul_le_mul_of_nonneg_left _ hd
  rcases le_total 0 (parPair Y g k) with hp | hp
  · rw [max_eq_left hp]
  · rw [max_eq_right hp, zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _

/-- Finite-scale indicator lower bound in terms of four entirely numerical errors.
In particular, there is no requirement that the projections stay pointwise nonnegative. -/
theorem transfer_gram {Y : ℕ} {B₁ B₂ τ₁ τ₂ E₁ E₂ d Eg : ℝ} {f : Wave}
    (hs : Supported Y f) (hu : UnitBound f) (hm : massSq Y f ≤ 2)
    (hreal : ∀ z ∈ rootBox Y, (f z).im = 0)
    (hr : ∀ z ∈ rootBox Y, 0 ≤ (f z).re ∧ (f z).re ≤ 1)
    (hb₁ : 0 < B₁) (hb₂ : 0 < B₂) (hτ₁ : 2 / B₁ ≤ τ₁) (hτ₂ : 2 / B₂ ≤ τ₂)
    (hd : 0 ≤ d) (h₁ : TwoHeavy Y τ₁ E₁) (h₂ : TwoHeavy Y τ₂ E₂)
    (hgram : MixedGram Y B₁ B₂ d Eg) :
    d * (max ((mean Y f).re^2 / 2 - 2*(τ₁+τ₂+τ₁*τ₂)) 0)^2 -
      (Eg + 2*E₁ + 2*B₁^2*E₂) ≤ (tradeForm Y f f f f).re := by
  obtain ⟨g, sg, rg, ag, mg, rg', fg⟩ := exists_chirp_approx hb₁ hreal
  obtain ⟨k, sk, rk, ak, mk, rk', fk⟩ := exists_chirp_approx hb₂ hreal
  have Fg : Flat Y (f-g) τ₁ := fun a b => (fg a b).trans ((div_le_div_of_nonneg_right hm hb₁.le).trans hτ₁)
  have Fk : Flat Y (f-k) τ₂ := fun a b => (fk a b).trans ((div_le_div_of_nonneg_right hm hb₂.le).trans hτ₂)
  have H := replace_matched hs sg sk hu hm (mg.trans hm) (mk.trans hm) (rg'.trans hm) (rk'.trans hm)
    Fg Fk hb₁ (ag.norm_le sg) h₁ h₂
  have H' := hgram g k sg sk rg rk ag ak
  have p := max_le_max_right 0 (parPair_lower hr Fg Fk)
  have p' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) p 2) hd
  linarith only [H, H', p']

/-- The power gain may depend arbitrarily on the desired flatness power. -/
def HeavyPower : Prop :=
  ∀ b : ℝ, 0 < b → ∃ e : ℝ, 0 < e ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ Y : ℕ in richFilter, TwoHeavy Y (2*(Y:ℝ)^(-b)) (C*(Y:ℝ)^(-e))

/-- The Gram rate and the positive coefficient are independent of the budgets.
Its multiplicative error constant is allowed to depend on both budgets. -/
def GramPower : Prop :=
  ∃ κg d : ℝ, 0 < κg ∧ 0 < d ∧ ∀ b₁ b₂ : ℝ, 0 < b₁ → 0 < b₂ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ Y : ℕ in richFilter, MixedGram Y ((Y:ℝ)^b₁) ((Y:ℝ)^b₂) d
      (C*((Y:ℝ)^b₁ * (Y:ℝ)^b₂)^2*(Y:ℝ)^(-κg))

private lemma gather {C G I J a b c : ℝ} (hG : G ≤ C) (hI : 2*I ≤ C) (hJ : 2*J ≤ C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    G*a + 2*J*c + 2*I*b ≤ C*(a+b+c) := by
  linarith only [mul_le_mul_of_nonneg_right hG ha, mul_le_mul_of_nonneg_right hI hb,
    mul_le_mul_of_nonneg_right hJ hc]

/-- Uniform in **all** admissible `f` at every sufficiently large prime-rich height. -/
theorem threshold_of_estimates (hh : HeavyPower) (gg : GramPower) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ Y : ℕ in richFilter, ∀ f : Wave,
      Supported Y f → UnitBound f → massSq Y f ≤ 2 → (∀ z ∈ rootBox Y, (f z).im = 0) →
      (∀ z ∈ rootBox Y, 0 ≤ (f z).re ∧ (f z).re ≤ 1) →
      (Y:ℝ)^(-e) ≤ (mean Y f).re → 0 < (tradeForm Y f f f f).re := by
  classical
  obtain ⟨κg,d,hκ,hd,hgram⟩ := gg
  have allg (b : ℝ) : ∃ e : ℝ, 0 < e ∧ (0 < b → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ Y : ℕ in richFilter, TwoHeavy Y (2*(Y:ℝ)^(-b)) (C*(Y:ℝ)^(-e))) := by
    by_cases hb : 0 < b
    · obtain ⟨e,he,h⟩ := hh b hb
      exact ⟨e,he,fun _ => h⟩
    · exact ⟨1,one_pos,fun h => (hb h).elim⟩
  choose gain hgain using allg
  have hpos : ∀ b > 0, 0 < gain b := fun b _ => (hgain b).1
  obtain ⟨b₁,b₂,ν,B,hcap⟩ := choose_two_heavy hκ gain gain hpos hpos
  obtain ⟨C₁,hC₁,h₁⟩ := (hgain b₁).2 B.b₁_pos
  obtain ⟨C₂,hC₂,h₂⟩ := (hgain b₂).2 B.b₂_pos
  obtain ⟨Cg,hCg,hg⟩ := hgram b₁ b₂ B.b₁_pos B.b₂_pos
  let C := Cg+2*C₁+2*C₂
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hY : Tendsto (fun Y : ℕ => (Y:ℝ)) richFilter atTop :=
    tendsto_natCast_atTop_atTop.comp RichEndpoint.tendsto_id_atTop
  have score := B.heavy_score_uniform hY hcap hC hd 16
  refine ⟨ν/8, div_pos B.gain_pos (by norm_num), ?_⟩
  filter_upwards [hY.eventually_ge_atTop 1, h₁,h₂,hg,score] with Y hY h₁ h₂ hg score f hs hu hm hi hr hf
  have hx : (1:ℝ) ≤ Y := hY
  have hx' := zero_lt_one.trans_le hx
  have invb (b : ℝ) : 2/(Y:ℝ)^b ≤ 2*(Y:ℝ)^(-b) := by rw [Real.rpow_neg hx'.le,div_eq_mul_inv]
  have H := transfer_gram hs hu hm hi hr (Real.rpow_pos_of_pos hx' b₁) (Real.rpow_pos_of_pos hx' b₂)
    (invb b₁) (invb b₂) hd.le h₁ h₂ hg
  have Hp := B.parity_loss_le hx (by norm_num : (0:ℝ) ≤ 2)
  have Hp' : 2*(2*(Y:ℝ)^(-b₁)+2*(Y:ℝ)^(-b₂)+(2*(Y:ℝ)^(-b₁))*(2*(Y:ℝ)^(-b₂))) ≤
      16*(Y:ℝ)^(-b₁) := by linarith only [Hp]
  have hmax := max_le_max_right 0 (sub_le_sub_left Hp' ((mean Y f).re^2/2))
  have Hmain := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) hmax 2) hd.le
  let a := ((Y:ℝ)^b₁*(Y:ℝ)^b₂)^2*(Y:ℝ)^(-κg)
  let b := ((Y:ℝ)^b₁)^2 * (Y:ℝ)^(-gain b₂)
  let c := (Y:ℝ)^(-gain b₁)
  have Herr := gather (C:=C) (G:=Cg) (I:=C₂) (J:=C₁) (a:=a) (b:=b) (c:=c)
    (by dsimp [C]; linarith) (by dsimp [C]; linarith) (by dsimp [C]; linarith)
    (by dsimp [a]; positivity) (by dsimp [b]; positivity) (by dsimp [c]; positivity)
  specialize score _ hf
  dsimp only [heavyLoss] at score
  dsimp [a,b,c] at Herr
  linarith only [H, Hmain, Herr, score]

/-- Reduction of the negated *original* assertion to precisely the two chart estimates. -/
theorem not_target_of_estimates (hh : HeavyPower) (gg : GramPower) : ¬ Terminal.Target := by
  obtain ⟨e,he,h⟩ := threshold_of_estimates hh gg
  apply RichEndpoint.not_target_of_nonzero he
  filter_upwards [h] with Y ht hden
  obtain ⟨hs,hu,hm,hi,hr⟩ := RichEndpoint.optWave_bounds Y
  have pop := ht (Terminal.optWave Y) hs hu hm hi hr hden
  intro hz
  rw [hz, Complex.zero_re] at pop
  exact lt_irrefl _ pop

end E773.Matched
