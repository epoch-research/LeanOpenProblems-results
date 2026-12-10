import Submission.Proof66.Work66.StageConcentration
import Submission.Proof66.Work66.ProfileLimit
import Submission.Proof66.Work66.IndexFacts
import Submission.Proof66.Research.Profile
/-! Combining the categorical sampling estimates with the stagewise limit criterion. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Filter Finset MeasureTheory Erdos66Profile Asymptotics AdditiveCombinatorics
open scoped E66 Topology
namespace E66.Layout
variable (L : Layout)
/-- Scalar growth estimates needed for the sampling law. -/
structure RatesOK : Prop where
  targets : ∀ᶠ j in atTop, ((L.targets j).card:ℝ) ≤ Real.exp (2*L.t j)
  noclip : ∀ᶠ i in atTop,L.StageNoClip w i
  ell : Tendsto L.ltail atTop atTop
  smallK : (fun j ↦ (2:ℝ)^(j-L.bot j)) =o[atTop] L.ltail
  upper : ∀ᶠ j in atTop,L.ltail j ≤ (L.t j)^(3/5:ℝ)
  mid : (fun j ↦ (2:ℝ)^(j-L.bot j)*L.qtail j) =o[atTop] (fun j ↦ (L.t j)^(3/5:ℝ))

/-- Estimates for nominal masses, before sampling the cell labels. -/
structure MeansOK : Prop where
  average : Tendsto (fun n => L.nearby (L.goodMass w) n / Real.log n) atTop (𝓝 (1/2:ℝ))
  bounded : L.TailNear (fun i j n => L.goodMass w i j n ≤ 2*L.t j)
  rare : L.TailNear (fun i j n => L.badMass w i j n ≤ Real.exp (-2*L.ltail j)*L.t j)

/-- The per-cell deterministic multiplicity and conditional-mass bounds. -/
structure CapsOK : Prop where
  regular : ∀ᶠ j in atTop, ∀ i ∈ nearIdx j,∀ n h g u v,L.pairKernel i j (L.goodPairs i j n) h g u v ≤ 1
  kernel : ∀ᶠ j in atTop, ∀ i ∈ L.farIdx j,∀ n,∀ T⊆L.truePairs i j n,∀ h g u v,
      L.pairKernel i j T h g u v ≤ L.ktail j
  column : L.TailFar (fun i j n => ∀ T⊆L.truePairs i j n,L.ColCap w i j T (L.ctail j))

private theorem subfamilies (i j n : ℕ) : L.goodPairs i j n ⊆ L.truePairs i j n ∧
    L.badPairs i j n ⊆ L.truePairs i j n ∧ L.midPairs i j n ⊆ L.truePairs i j n := by
  classical
  exact ⟨(filter_subset ..).trans (filter_subset ..), sdiff_subset.trans (filter_subset ..), filter_subset ..⟩

theorem estimates_of_cells (hr : L.RatesOK) (hm : L.MeansOK) (hb : L.CapsOK) :
    L.StageEstimates (L.law (L.enable w)) id w := by
  have c1 (j) : L.ctail j ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast L.M_pos j)) _))
  refine ⟨hr.targets,L.eventually_good_mean w w_nonneg hr.noclip, ?_,?_,?_⟩
  · intro ε he
    apply L.eventually_good_tail w w_nonneg hr.noclip hm.bounded _ _ he
    · filter_upwards [hb.regular] with j hj i hi n _; exact hj i hi n
    · filter_upwards [hb.column] with j hj i hi n hn
      exact L.colCap_mono w (hj i (L.nearIdx_sub_farIdx j hi) n hn _ (L.subfamilies i j n).1) (c1 j)
  · intro ε he
    apply L.eventually_bad_tail w w_nonneg hr.ell hr.smallK hr.upper hm.rare _ _ he
    · filter_upwards [hb.kernel] with j hj i hi n _; exact hj i (L.nearIdx_sub_farIdx j hi) n _ (L.subfamilies i j n).2.1
    · filter_upwards [hb.column] with j hj i hi n hn; exact hj i (L.nearIdx_sub_farIdx j hi) n hn _ (L.subfamilies i j n).2.1
  · intro ε he
    apply L.eventually_mid_tail w w_nonneg hr.mid _ _ he
    · filter_upwards [hb.kernel] with j hj i hi n _ _; exact hj i hi n _ (L.subfamilies i j n).2.2
    · filter_upwards [hb.column] with j hj i hi n hn _; exact hj i hi n hn _ (L.subfamilies i j n).2.2

/-- A deterministic criterion for obtaining a genuine subset of the natural numbers. -/
theorem exists_set_of_layout (hr : L.RatesOK) (hm : L.MeansOK) (hb : L.CapsOK) (hp : L.SmallProfiles)
    (hc : ∀ ω:L.Sample,Tendsto (fun n => ((sumRep (L.realization ω) n:ℝ) -
      2*(L.nearby (L.goodObs ω) n + L.nearby (L.badObs ω) n + L.distant (L.midObs ω) n)) / Real.log n) atTop (𝓝 0)) :
    ∃ A:Set ℕ,Tendsto (fun n => (sumRep A n:ℝ)/Real.log n) atTop (𝓝 1) :=
  L.exists_set_of_estimates id (L.estimates_of_cells hr hm hb) hp hm.average hc
end E66.Layout
