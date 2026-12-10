import Submission.Proof66.Work66.StagePeriod

/-! Uniform finite-period requirements for the analytic transfer.  These only concern
complete integer words and (apart from the shift parameter) are independent of stage windows. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Filter Finset
open scoped Topology
namespace E66.Layout
variable (L : Layout)

def rareRate (j : ℕ) : ℝ := Real.exp (-2*(8:ℝ)^(L.width j+1))
lemma rareRate_pos (j : ℕ) : 0 < L.rareRate j := Real.exp_pos _
lemma rareRate_tendsto (h : Tendsto L.width atTop atTop) : Tendsto L.rareRate atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<8)).comp ((tendsto_add_atTop_nat 1).comp h)).const_mul_atTop_of_neg (by norm_num)

/-- The three inputs concerning the complete mixed-radix periods. -/
structure ChartControl : Prop where
  tags : ∀ᶠ j in atTop, ∀ i ∈ nearIdx j, L.J i ∣ L.J j ∧ L.J j ∣ L.M (L.pairBase i j)
  full : ∀ ε> (0:ℝ), ∀ᶠ j in atTop, ∀ i ∈ nearIdx j, ∀ n ∈ L.targets j,
    |(L.query i j n (L.J j) univ).value L - 1| ≤ ε
  rare : ∀ᶠ j in atTop, ∀ i ∈ nearIdx j, ∀ n ∈ L.targets j,
    (L.query i j n (L.J j) (BadMass.badTags L i j n (L.J j))).value L ≤ L.rareRate j / 1000

end E66.Layout
