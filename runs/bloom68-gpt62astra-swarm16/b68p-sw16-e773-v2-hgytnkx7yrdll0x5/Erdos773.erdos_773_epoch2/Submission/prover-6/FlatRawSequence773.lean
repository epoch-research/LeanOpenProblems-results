import Submission.PrimeCutCanonical773
import Submission.FrameTraceSlow
import Submission.PrimeCutRawPoint773

/-! # Ordinary peaks on every subsequence of the actual prime-frame law

The reciprocal hit threshold is supplied *after* passage to the subsequence. The first
budget is the geometry envelope of the separated prime cut, not the crossed-pair budget.
The branch threshold and bad-row cutoff are then chosen together at the external height.
-/
namespace Erdos773.FlatRawSequence
open Filter FlatScale PrimeCut InverseTubeLaw
set_option exponentiation.threshold 2048

/-- The finite scalar inputs; neither a tail estimate nor a count is part of the fit. -/
structure Fit (m : ℕ) (K C r d : ℝ) (B : ℕ) : Prop where
  d_one : 1 ≤ d
  window_one : 1 ≤ FlatBudgetFit.W (m^1000)
  lag_room : 25*FlatBudgetFit.invRho (m^1000) d ≤ (m:ℝ)^998
  branch_cost : (27*K^4)^3 ≤ C
  branch_room : 10*C ≤ r*(1/FlatBudgetFit.invRho (m^1000) d)
  cost_one : 1 ≤ C
  threshold_one : 1 ≤ r
  cutoff_pos : 0 < B
  fourth_room : B^4 ≤ m
  square_room : B^2 ≤ m
  good_fit : FrameTraceFit.Cg m K ≤ C^4
  bad_fit : FrameTraceFit.Cb m K*(20*K^2)^4*r^1200 ≤ B

/-- Choose budgets once for the subsequence and input loss. The same eventual set and budgets
work for all four-word tests: they do not depend on a selected frequency, row or even word. -/
theorem fitted {s : ℕ → ℕ} (hs : StrictMono s) {D : ℕ → ℝ} (hD : Slow (N ∘ s) D) :
    let K := canonicalGeom s D
    ∃ (C r : ℕ → ℝ) (B : ℕ → ℕ), Slow (N ∘ s) K ∧ Slow (N ∘ s) C ∧
      Slow (N ∘ s) r ∧ MatchBudgetLaw.CheapNat (N ∘ s) B ∧ ∀ᶠ k in atTop,
        Ready (M (s k)) (P (s k)) (D k) ∧ K k ≤ M (s k) ∧
        Fit (M (s k)) (K k) (C k) (r k) (2*D k) (B k) := by
  obtain ⟨hK,hd,ready⟩ := ready_canonical hs hD
  have hm := tendsto_M.comp hs.tendsto_atTop
  obtain ⟨hg,hb⟩ := FrameTraceFit.slow_coefficients hm hK
  obtain ⟨_,hC,hr,hB,hfit⟩ := FlatBudgetFit.scales hm hK hg hb hd
  refine ⟨_,_,_,hK,hC,hr,hB,?_⟩
  filter_upwards [ready, hd.one_le, hfit] with k ready' hd' fit
  obtain ⟨hW,_,hCr,hrr,hH,hbranch,hC',hg',hB',h4,h2,hbad⟩ := fit
  exact ⟨ready'.1,ready'.2,⟨hd',hW,hH,hC',hbranch,hCr,hrr,hB',h4,h2,hg',hbad⟩⟩

/-- RawRule specialized to the true form and the physical (zero-based) slot `2`. Keeping
its quantifiers here avoids importing the downstream host, ray and symmetry reductions. -/
abbrev Raw : Prop :=
  ∀ (s : ℕ → ℕ), StrictMono s → ∀ (w : (k : ℕ) → Words (N (s k))),
    (∀ k, Bounded (w k)) → ∀ (D : ℕ → ℝ), Slow (N ∘ s) D →
    (∀ k, 1/D k ≤ |Terminal.physical (FrameForm.form (N (s k))
      (FlatLaw.support (P (s k)) (S (s k)) (V (s k)))
      (FlatLaw.weight (P (s k)) (S (s k)) (V (s k))) FlatLaw.z) (w k)|) →
    ∃ C₀ r : ℕ → ℝ, Slow (N ∘ s) C₀ ∧ Slow (N ∘ s) r ∧ ∀ᶠ k in atTop,
      MatchBudgetLaw.RawAt (M (s k)) (M (s k)^998) (N (s k)) (C₀ k) (r k) (w k 2)

/-- Every physical hit yields genuine matched-row witnesses for the original word in slot two.
All estimated losses (including the normalized trace costs) were already paid for in `fitted`. -/
theorem raw : Raw := by
  intro s hs w hw D hD hit
  obtain ⟨C,r,B,hK,_,hr,_,hfit⟩ := fitted hs hD
  refine ⟨canonicalGeom s D,r,hK,hr,?_⟩
  filter_upwards [hfit] with k ⟨ready,hk,fit⟩
  have hrow := ready.hit_pow (P_pos_bounds _) (w k) (hw k) (hit k)
  exact ready.rawAt (two_le_M _) hk (w k) (hw k) fit.window_one fit.lag_room fit.branch_cost
    fit.branch_room fit.cost_one fit.threshold_one fit.cutoff_pos fit.fourth_room fit.square_room
    fit.good_fit fit.bad_fit hrow

end Erdos773.FlatRawSequence
