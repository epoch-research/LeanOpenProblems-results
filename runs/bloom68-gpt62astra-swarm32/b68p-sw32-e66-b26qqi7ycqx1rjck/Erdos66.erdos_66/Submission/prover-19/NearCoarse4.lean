import Submission.NearStage
import Submission.NearRowMatrix
import Submission.ChartNearCover
import Submission.CoarseBudget

/-! # Coarse controls for the physical near matrix

The graph and the orientation are fixed by the chart.  The schedule need only bound
palette cost, context/vertex counts, adjacent-stage marginals, and the tilted scalar
product.  In particular the schedule does not supply a graph or a probability estimate.
-/

namespace Erdos66.NearCoarse
open Roll Filter
open scoped Topology

variable (c : Chart) (q : Key → unitInterval) (B : ℕ → Finset ℕ) (W w : ℕ → ℝ)

/-- Assemble the coarse certificate for arbitrary degree and marginal upper envelopes.
All numerical estimates may discard a finite prefix. -/
noncomputable def of_bounds (d p : ℕ → ℝ) (hB : c.Covers B) (hsuper : StageBudget.Superlog w)
    (hdeg : ∀ᶠ k in atTop, ((4 * NearGate.cost c k B : ℕ) : ℝ) ≤ d k)
    (hcap : ∀ᶠ k in atTop, ∀ u : Key, u.i = k - 1 ∨ u.i = k → (q u : ℝ) ≤ p k)
    (hprev : ∃ C : ℝ, ∀ᶠ k in atTop, (Fintype.card (NearGate.Ctx c k) : ℝ) *
      (NearRows.V c k).card ≤ Real.exp (C * w k))
    {g : ℝ} (hg : 0 < g) (hprod : ∀ᶠ k in atTop, d k * p k ≤ Real.exp (-g * w k))
    (hsparse : ∀ A > (0 : ℝ), Tendsto (fun k ↦ (d k * p k) * Real.exp (A * W k)) atTop (𝓝 0)) :
    NearStage.Coarse c q (NearRows.V c) (NearRows.matrix c) W (NearGate.Ctx c) where
  D := NearGate.data c
  degree := d
  pmax := p
  step := w
  super := hsuper
  nonneg := by
    filter_upwards [hdeg, hcap] with k hd hp
    exact ⟨(Nat.cast_nonneg _).trans hd, (q (c.keyAt k 0)).property.1.trans (hp _ (Or.inr rfl))⟩
  controls := NearGate.eventually_controls (NearRows.matrix c) (NearRows.matrix_support c)
    (fun u ↦ (q u : ℝ)) hB hdeg hcap
  rate := by
    obtain ⟨C, hC⟩ := hprev
    exact ⟨C, g, hg, by simpa only [NearGate.data_codes_card] using hC.and hprod⟩
  sparse := hsparse

/-- If the degree grows at most as `exp(D*w)` and the key probabilities are at most
`exp(-P*w)` with `D < P`, their upper envelopes have the exact exponential gap `P-D`.
Only this gap (not the individual envelopes) needs an exponentially tilted limit. -/
noncomputable def of_exp_bounds {D P C : ℝ} (hB : c.Covers B) (hsuper : StageBudget.Superlog w)
    (hgap : D < P)
    (hcounts : ∀ᶠ k in atTop, ((4 * NearGate.cost c k B : ℕ) : ℝ) ≤ Real.exp (D * w k) ∧
      (Fintype.card (NearGate.Ctx c k) : ℝ) * (NearRows.V c k).card ≤ Real.exp (C * w k))
    (hcap : ∀ᶠ k in atTop, ∀ u : Key, u.i = k - 1 ∨ u.i = k → (q u : ℝ) ≤ Real.exp (-P * w k))
    (hsparse : ∀ A > (0 : ℝ), Tendsto (fun k ↦ Real.exp (-(P - D) * w k) * Real.exp (A * W k))
      atTop (𝓝 0)) : NearStage.Coarse c q (NearRows.V c) (NearRows.matrix c) W (NearGate.Ctx c) := by
  have heq (k : ℕ) : Real.exp (D * w k) * Real.exp (-P * w k) = Real.exp (-(P - D) * w k) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine of_bounds c q B W w (fun k ↦ Real.exp (D * w k)) (fun k ↦ Real.exp (-P * w k)) hB hsuper
    (hcounts.mono fun _ h ↦ h.1) hcap ⟨C, hcounts.mono fun _ h ↦ h.2⟩ (sub_pos.mpr hgap)
    (.of_forall fun k ↦ (heq k).le) ?_
  intro A hA
  simpa only [heq] using hsparse A hA

/-- Numerical endpoint used at reserve 4096.  The chart, mask, palette and both scales
are arbitrary; the only fixed choices are the exponents in the two count bounds and cap. -/
noncomputable def of_counts4096 (hB : c.Covers B) (hsuper : StageBudget.Superlog w)
    (hcounts : ∀ᶠ k in atTop, ((4 * NearGate.cost c k B : ℕ) : ℝ) ≤ Real.exp (27 * w k) ∧
      (Fintype.card (NearGate.Ctx c k) : ℝ) * (NearRows.V c k).card ≤ Real.exp (200000 * w k))
    (hcap : ∀ᶠ k in atTop, ∀ u : Key, u.i = k - 1 ∨ u.i = k → (q u : ℝ) ≤ Real.exp (-256 * w k))
    (hsparse : ∀ A > (0 : ℝ), Tendsto (fun k ↦ Real.exp (-229 * w k) * Real.exp (A * W k))
      atTop (𝓝 0)) : NearStage.Coarse c q (NearRows.V c) (NearRows.matrix c) W (NearGate.Ctx c) :=
  of_exp_bounds c q B W w hB hsuper (by norm_num : (27 : ℝ) < 256) hcounts hcap
    (by simpa only [show -((256 : ℝ) - 27) = -229 by norm_num] using hsparse)

/-- Directly consume the structural cut budget.  The context estimate pays for both the
coarse codes and the vertices; the degree envelope uses only `gap + 5`, not the roof. -/
noncomputable def of_cutBudget {roof gap P : ℝ} (hB : c.Covers B) (hsuper : StageBudget.Superlog w)
    (hcut : ∀ᶠ k in atTop, c.CutBudget B k (w k) roof gap) (hgap : gap + 5 < P)
    (hcap : ∀ᶠ k in atTop, ∀ u : Key, u.i = k - 1 ∨ u.i = k → (q u : ℝ) ≤ Real.exp (-P * w k))
    (hsparse : ∀ A > (0 : ℝ), Tendsto
      (fun k ↦ Real.exp (-(P - (gap + 5)) * w k) * Real.exp (A * W k)) atTop (𝓝 0)) :
    NearStage.Coarse c q (NearRows.V c) (NearRows.matrix c) W (NearGate.Ctx c) := by
  apply of_exp_bounds c q B W w (C := 2 * roof + gap + 7) hB hsuper hgap ?_ hcap hsparse
  filter_upwards [hcut] with k hk
  obtain ⟨_, hd, hv⟩ := hk.exp_bounds c hB
  constructor
  · exact_mod_cast hd
  · rw [NearGate.V_eq_keysIn]
    exact hv

end Erdos66.NearCoarse
