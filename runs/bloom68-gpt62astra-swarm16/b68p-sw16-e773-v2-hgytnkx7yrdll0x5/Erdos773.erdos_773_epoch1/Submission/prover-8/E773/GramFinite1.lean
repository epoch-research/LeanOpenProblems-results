import Submission.E773.AnalyticEndpoint
import Submission.E773.InverseBudget13

/-! # From a finite pair-packet estimate to the cofinal Gram estimate

Use a natural inverse precision `D`, chosen as the ceiling of a small power
of the height. This automatically pays the prime sparsity, a discarded axis
diagonal and any fixed `D^p/Y` quadrature error. There is no use of either
Erdős theorem, nor is a finite pair-packet estimate asserted here.
-/
noncomputable section
namespace E773.Matched
open Filter InverseBudget
open RichEndpoint (richFilter)

/-- Pointwise absolute-error monotonicity for a fixed ordered Gram lower bound. -/
lemma MixedGram.weaken {Y : ℕ} {B₁ B₂ d E E' : ℝ} (h : MixedGram Y B₁ B₂ d E) (hE : E ≤ E') :
    MixedGram Y B₁ B₂ d E' := fun g k sg sk rg rk ag ak =>
  (sub_le_sub_left hE _).trans (h g k sg sk rg rk ag ak)

/-- An inverse-precision Gram bound with a uniform absolute coefficient. Only
positive-budget approximations are needed; neither approximation is assumed bounded by 1. -/
def GramAtPrecision (Y D : ℕ) (d C : ℝ) : Prop := ∀ B₁ B₂ : ℝ, 0 < B₁ → 0 < B₂ →
  MixedGram Y B₁ B₂ d (C*(B₁*B₂)^2/(D:ℝ))

/-- Degree-free version: the required chart height can be any polynomially bounded
natural cost and the side conditions can be any admissible subpower conditions. -/
theorem gramPower_of_poly {height : ℕ → ℕ} {Good : ℕ → ℕ → Prop} {d C : ℝ} (hd : 0 < d)
    (hC : 0 ≤ C) (hh : Poly height) (hg : Admissible richFilter Good)
    (hp : ∀ᶠ Y : ℕ in richFilter, ∀ D : ℕ, Good Y D → height D ≤ Y → GramAtPrecision Y D d C) :
    GramPower := by
  have hl : richFilter ≤ atTop := inf_le_left
  obtain ⟨s,hs,he⟩ := choose_scale hh Poly.id (by norm_num : (0:ℝ) < 1)
  refine ⟨s,d,hs,hd,?_⟩
  intro b₁ b₂ _ _
  refine ⟨C,hC,?_⟩
  filter_upwards [he.filter_mono hl,hg s hs,hp,(eventually_ge_atTop (1:ℕ)).filter_mono hl]
    with Y hscale hgood hfinite hY
  have hy : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
  apply (hfinite (atPower s Y) hgood hscale.1 _ _ (Real.rpow_pos_of_pos hy b₁)
    (Real.rpow_pos_of_pos hy b₂)).weaken
  rw [Real.rpow_neg hy.le, ← one_div]
  simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hy s) (le_atPower s Y))
    (mul_nonneg hC (sq_nonneg ((Y:ℝ)^b₁*(Y:ℝ)^b₂)))

/-- Basic interface for a finite analytic estimate with purely natural size hypotheses. -/
theorem gramPower_of_finite {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (D₀ Y₀ deg : ℕ)
    (hp : ∀ Y D : ℕ, Y₀ ≤ Y → D₀ ≤ D → Y ≤ D*(palette Y).card → D^deg ≤ Y →
      GramAtPrecision Y D d C) : GramPower := by
  have hl : richFilter ≤ atTop := inf_le_left
  apply gramPower_of_poly (Good:=fun Y D => D₀ ≤ D ∧ Y ≤ D*(palette Y).card)
    hd hC (Poly.id.pow deg) (admissible_and (admissible_ge hl D₀)
      (admissible_palette hl RichEndpoint.eventually_rich))
  filter_upwards [(eventually_ge_atTop Y₀).filter_mono hl] with Y hY D hgood hsize
  exact hp Y D hY hgood.1 hgood.2 hsize

/-- Three errors typical in the finite proof (minor terms, missing diagonal,
major quadrature). Only one and the same natural precision `D` is used. -/
lemma gram_price_le {Y D p : ℕ} (hD : 0 < D) (hY : 0 < Y) (hr : Y ≤ D*(palette Y).card)
    (h₂ : D^2 ≤ Y) (hp : D^(p+1) ≤ Y) :
    1/(D:ℝ) + 1/((palette Y).card:ℝ) + (D:ℝ)^p/(Y:ℝ) ≤ 3/(D:ℝ) := by
  have hc : D ≤ (palette Y).card := Nat.le_of_mul_le_mul_left (by simpa [sq] using h₂.trans hr) hD
  have hDr : 0 < (D:ℝ) := by exact_mod_cast hD
  have hYr : 0 < (Y:ℝ) := by exact_mod_cast hY
  have hdiag := one_div_le_one_div_of_le hDr (show (D:ℝ) ≤ (palette Y).card by exact_mod_cast hc)
  have hquad : (D:ℝ)^p/Y ≤ 1/D := by
    apply (div_le_div_iff₀ hYr hDr).mpr
    rw [one_mul, ← pow_succ]
    exact_mod_cast hp
  simp only [div_eq_mul_inv, one_mul] at hdiag hquad ⊢
  linarith only [hdiag,hquad]

/-- Concrete caller with a signed (untruncated) squared parity dot and all three
finite error sources. The size, density and lower thresholds may be chosen for
the finite estimates themselves; no fixed positive saving in advance is needed. -/
theorem gramPower_of_finite_errors {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (D₀ Y₀ deg p : ℕ)
    (h : ∀ Y D : ℕ, Y₀ ≤ Y → D₀ ≤ D → Y ≤ D*(palette Y).card → D^deg ≤ Y →
      ∀ B₁ B₂ : ℝ, 0 < B₁ → 0 < B₂ → ∀ (g k : Wave), Supported Y g → Supported Y k →
        (∀ z, (g z).im = 0) → (∀ z, (k z).im = 0) → ChirpRep Y g B₁ → ChirpRep Y k B₂ →
        d*(parPair Y g k)^2 - C*(B₁*B₂)^2 *
          (1/(D:ℝ) + 1/((palette Y).card:ℝ) + (D:ℝ)^p/(Y:ℝ)) ≤ (tradeForm Y g k g k).re) :
    GramPower := by
  apply gramPower_of_finite hd (mul_nonneg (by norm_num : (0:ℝ)≤3) hC) (max D₀ 1) (max Y₀ 1)
    (max deg (max 2 (p+1)))
  intro Y D hY hD hr hsize B₁ B₂ h₁ h₂
  have hD0 : 0<D := (le_max_right _ _).trans hD
  have hY0 : 0<Y := (le_max_right _ _).trans hY
  have ledeg : D^deg ≤ Y := (Nat.pow_le_pow_right hD0 (le_max_left _ _)).trans hsize
  have lo := Nat.pow_le_pow_right hD0 (le_max_right deg (max 2 (p+1))) |>.trans hsize
  have Hp := gram_price_le hD0 hY0 hr ((Nat.pow_le_pow_right hD0 (le_max_left _ _)).trans lo)
    ((Nat.pow_le_pow_right hD0 (le_max_right _ _)).trans lo)
  apply (mixedGram_of_square hd.le (h Y D ((le_max_left _ _).trans hY) ((le_max_left _ _).trans hD)
    hr ledeg B₁ B₂ h₁ h₂)).weaken
  have H := mul_le_mul_of_nonneg_left Hp (mul_nonneg hC (sq_nonneg (B₁*B₂)))
  simp only [div_eq_mul_inv] at H ⊢
  linarith only [H]

end E773.Matched
