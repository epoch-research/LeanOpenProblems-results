import Submission.E66DeckClock
import Submission.E66DeckPrice

/-! Subexponential profile budget for the installed physical host. -/
set_option autoImplicit false
noncomputable section
namespace E66DeckFit
open E66Cohort E66Layout E66ProfilePhysical E66Certificate Filter Finset
open scoped Topology Classical

variable (F : Factory ({} : Requests)) (z : Policy) (mon : ℕ → Finset Link) (span : ℕ → ℕ)
variable (hm : ∀ t, (mon t).card ≤ 32) (hs : ∀ t, span t ≤ 128*F.width (F.schedule.roundOf t))

include hm hs
theorem fit (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, (budget F (installed F z mon span) k : ℝ) ≤ Real.exp (δ*k) := by
  let z' := installed F z mon span
  let P := F.physical z'
  have h : 0 < δ/8 := by positivity
  filter_upwards [E66DeckClock.installed_macro_raw F z mon span hm hs (δ/8) h,
    E66DeckPrice.chart_cost F (δ/8) h,pairs_card F z'] with k hraw hcost hcard
  have hE : 0 ≤ δ/4*k := by positivity
  let I := pairs P k
  have piece (st : ℕ × ℕ) (hst : st ∈ I) : ((chart F z' st.1 st.2).cost F (2^(k+1)) : ℝ) ≤ Real.exp (δ/4*k) := calc
    _ ≤ _ := hcost z' st hst
    _ ≤ Real.exp (δ/8*k) * Real.exp (δ/8*k) := mul_le_mul_of_nonneg_right (hraw st hst) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  change ((∏ st ∈ I, (chart F z' st.1 st.2).cost F (2^(k+1)) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _st ∈ I, Real.exp (δ/4*k) := prod_le_prod (fun _ _ => Nat.cast_nonneg _) piece
    _ = (Real.exp (δ/4*k))^I.card := prod_const ..
    _ ≤ (Real.exp (δ/4*k))^4 := pow_le_pow_right₀ ((Real.one_le_exp_iff).mpr hE) hcard
    _ = _ := by rw [← Real.exp_nat_mul]; apply congrArg Real.exp; push_cast; ring

theorem numeric_profile (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ τ : Shift, let P := F.physical (installed F z mon span)
    (((band k).image (fun n => (((near P n k ∩ (P.host τ).pool n).filter (Predicate.smooth P (Predicate.collision P) n)).image ((P.host τ).edge n)))).card : ℝ) ≤ Real.exp (δ*k) := by
  filter_upwards [physical_bound F (installed F z mon span),fit F z mon span hm hs δ hδ] with k hh h τ
  exact (Nat.cast_le.mpr (hh τ)).trans h

end E66DeckFit
