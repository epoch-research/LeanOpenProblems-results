import Submission.E773.Telescope
import Submission.E773.Parity
import Submission.E773.RateBudget

/-! # Passing a two-heavy inverse and a matched Gram estimate to the original indicator

The functions in positions 1 and 3 use the cheaper approximation, those in
positions 2 and 4 the more accurate approximation. Only the cheaper budget is
charged for the last two replacements. No four-`L²` inverse is required.
-/
noncomputable section
namespace E773.Matched
open Finset Complex Filter

/-- Slots `i,j` may have only a normalized squared mass bound and no supremum bound.
The flatness test is on `i`. The bound 2 (as opposed to 1) is convenient for signed inputs. -/
def TwoHeavy (Y : ℕ) (τ E : ℝ) : Prop :=
  ∀ (w : Fin 4 → Wave) (i j : Fin 4), i ≠ j → (∀ s, Supported Y (w s)) →
    massSq Y (w i) ≤ 2 → massSq Y (w j) ≤ 2 → (∀ s, s ≠ i → s ≠ j → UnitBound (w s)) →
    Flat Y (w i) τ → ‖tradeForm Y (w 0) (w 1) (w 2) (w 3)‖ ≤ E

private lemma supp_sub {Y : ℕ} {f g : Wave} (hf : Supported Y f) (hg : Supported Y g) :
    Supported Y (f-g) := fun z hz => by simp [hf z hz, hg z hz]

private lemma supp_smul {Y : ℕ} {f : Wave} (hf : Supported Y f) (c : ℂ) :
    Supported Y (c • f) := fun z hz => by simp [hf z hz]

/-- This only expands the absolute constants in the inverse theorem. -/
lemma twoHeavy_of_unitMass {Y : ℕ} {τ E : ℝ}
    (h : ∀ (w : Fin 4 → Wave) (i j : Fin 4), i ≠ j → (∀ s, Supported Y (w s)) →
      massSq Y (w i) ≤ 1 → massSq Y (w j) ≤ 1 → (∀ s, s ≠ i → s ≠ j → UnitBound (w s)) →
      Flat Y (w i) τ → ‖tradeForm Y (w 0) (w 1) (w 2) (w 3)‖ ≤ E) :
    TwoHeavy Y (2*τ) (16*E) := by
  intro w i j hij hs hi hj hu ht
  let c : ℂ := 1/2
  have hc : ‖c‖ = 1/2 := by norm_num [c]
  have mass (z : Wave) : massSq Y (c • z) = 1/4 * massSq Y z := by
    simp only [massSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hc, ← Finset.mul_sum]
    ring
  have fl : Flat Y (c • w i) τ := by
    intro a b
    have eq : corr Y (c • w i) a b = c * corr Y (w i) a b := by
      simp only [corr, mean, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring
    rw [eq,norm_mul,hc]; linarith [ht a b]
  have H := h (fun s => c • w s) i j hij (fun s => supp_smul (hs s) c)
    (by rw [mass]; linarith) (by rw [mass]; linarith) (by
      intro s his hjs z
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hc]; linarith [hu s his hjs z]) fl
  rw [tradeForm_smul_all, norm_mul, norm_mul, norm_mul, norm_mul, hc] at H
  linarith

private lemma undo_13 {Y : ℕ} {B E : ℝ} (hB : 0 < B) (g h k : Wave)
    (hp : ‖tradeForm Y (((B : ℂ)⁻¹) • g) h (((B : ℂ)⁻¹) • g) k‖ ≤ E) :
    ‖tradeForm Y g h g k‖ ≤ B^2*E := by
  rw [tradeForm_smul_13, norm_mul, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hB, inv_pow, ← div_eq_inv_mul] at hp
  have HH := (div_le_iff₀ (sq_pos_of_pos hB)).mp hp
  linarith only [HH]

/-- End-to-end finite replacement bound. `g` is the cheap (first-budget) approximation;
`k` is the accurate (second-budget) approximation. -/
theorem replace_matched {Y : ℕ} {f g k : Wave} {τ₁ τ₂ E₁ E₂ B : ℝ}
    (hf : Supported Y f) (hg : Supported Y g) (hk : Supported Y k) (uf : UnitBound f)
    (mf : massSq Y f ≤ 2) (mg : massSq Y g ≤ 2) (mk : massSq Y k ≤ 2)
    (mg' : massSq Y (f-g) ≤ 2) (mk' : massSq Y (f-k) ≤ 2)
    (fg : Flat Y (f-g) τ₁) (fk : Flat Y (f-k) τ₂) (hB : 0 < B)
    (ug : ∀ z, ‖g z‖ ≤ B) (inv₁ : TwoHeavy Y τ₁ E₁) (inv₂ : TwoHeavy Y τ₂ E₂) :
    (tradeForm Y g k g k).re - (2*E₁ + 2*B^2*E₂) ≤ (tradeForm Y f f f f).re := by
  let u : Wave := (B:ℂ)⁻¹ • g
  have su : Supported Y u := supp_smul hg _
  have uu : UnitBound u := by
    intro z
    simp only [u, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hB]
    exact (div_le_one hB).mpr (ug z)
  have s₁ := supp_sub hf hg
  have s₂ := supp_sub hf hk
  have h₁ := inv₁ ![f-g,f,f,f] 0 1 (by decide)
    (by intro s; fin_cases s <;> first | exact s₁ | exact hf) mg' mf
    (by intro s h0 h1; fin_cases s <;> simp_all) fg
  have h₃ := inv₁ ![g,f,f-g,f] 2 0 (by decide)
    (by intro s; fin_cases s <;> first | exact s₁ | exact hg | exact hf) mg' mg
    (by intro s h2 h0; fin_cases s <;> simp_all) fg
  have h₂ := inv₂ ![u,f-k,u,f] 1 3 (by decide)
    (by intro s; fin_cases s <;> first | exact s₂ | exact su | exact hf) mk' mf
    (by intro s h1 h3; fin_cases s <;> simp_all) fk
  have h₄ := inv₂ ![u,k,u,f-k] 3 1 (by decide)
    (by intro s; fin_cases s <;> first | exact s₂ | exact su | exact hk) mk' mk
    (by intro s h3 h1; fin_cases s <;> simp_all) fk
  have := tradeForm_matched_error h₁ h₃ (undo_13 hB g (f-k) f h₂) (undo_13 hB g k (f-k) h₄)
  linarith only [this]

end E773.Matched
