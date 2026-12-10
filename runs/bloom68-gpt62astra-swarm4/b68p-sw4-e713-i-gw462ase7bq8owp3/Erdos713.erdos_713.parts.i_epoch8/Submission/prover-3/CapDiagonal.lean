import Submission.CapMidpoint
import Submission.CapPrepare
import Submission.CapCoarseUpper
import Submission.CapFertileInputs

/-! # Diagonal selection at the midpoint orders

The preparation constants may deteriorate when the allowed loss is decreased. For each
error tolerance we first fix the degree bounds, then go far enough along the midpoints
for the three estimates to hold uniformly at those bounds. -/

namespace Cap713
open SimpleGraph Filter Stats
open scoped Topology

private theorem choose_midpoint_graph
    (hnear : ∀ c : ℝ, c < Real.sqrt t / 2 → ∀ᶠ k : ℕ in atTop,
      c ≤ (extremalNumber (Mid k) H : ℝ) / (Mid k : ℝ) ^ (3 / 2 : ℝ))
    (ε : ℝ) (hε : 0 < ε) (i : ℕ) :
    ∃ k : ℕ, ∃ G : Graph (Mid k), i ≤ k ∧ H.Free G ∧
      Real.sqrt t - 4 * ε ≤ edgeRatio G ∧ high t G ≤ 16 * low G + ε ∧
      openMass t G ≤ ε ∧ ∀ u v, helperMass t G u v ≤ ε := by
  classical
  obtain ⟨C, hC, hbound⟩ := coarse_upper
  obtain ⟨a, b, ha, hb, hprep⟩ := general_preparation hC hbound hε
  have hstats := Sample.eventually_stability_inputs a b ε ha hb hε
  have hbase := hnear (Real.sqrt t / 2 - ε) (sub_lt_self _ hε)
  have hh := (((((eventually_ge_atTop i).and hbase).and (tendsto_mid.eventually hprep)).and
    (tendsto_mid.eventually hstats)).and (tendsto_mid.eventually_gt_atTop 0)).exists
  obtain ⟨k, ⟨⟨⟨⟨hik, hden⟩, hp⟩, hs⟩, hpos⟩⟩ := hh
  obtain ⟨G, hG, he, hupper, hlower⟩ := hp (midExtremizer k) (midExtremizer_free k)
  have hf : H.Free G := fun hc ↦ midExtremizer_free k (hc.trans (IsContained.of_le hG))
  obtain ⟨hhi, ho, hh⟩ := hs G hf hlower hupper
  refine ⟨k, G, hik, hf, ?_, hhi, ho, hh⟩
  have hpow := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hpos : (0 : ℝ) < Mid k) (3 / 2 : ℝ)
  have hsize := (le_div_iff₀ hpow).mp hden
  rw [midExtremizer_edge_count] at he
  apply (le_div_iff₀ hpow).mpr
  linarith only [hsize, he]

/-- The midpoint normalized extremal numbers do not have eventual lower bounds
arbitrarily close to the coefficient of the binary peak construction. -/
theorem midpoint_gap : ¬ (∀ c : ℝ, c < Real.sqrt t / 2 → ∀ᶠ k : ℕ in atTop,
    c ≤ (extremalNumber (Mid k) H : ℝ) / (Mid k : ℝ) ^ (3 / 2 : ℝ)) := by
  intro hnear
  let ε (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hε (i : ℕ) : 0 < ε i := by dsimp [ε]; positivity
  have hzero : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose k G hik hfree hden hhi ho hh using fun i ↦ choose_midpoint_graph hnear (ε i) (hε i) i
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono hik tendsto_id
  apply preparedMidpoint k G (tendsto_mid.comp hk) hfree
  · intro c hc
    have hfour : (0 : ℝ) < 4 := by norm_num
    filter_upwards [hzero.eventually_lt_const (div_pos (sub_pos.mpr hc) hfour)] with i hi
    apply le_trans _ (hden i)
    rw [le_sub_comm, mul_comm]
    exact ((lt_div_iff₀ hfour).mp hi).le
  · intro η hη
    exact (hzero.eventually_lt_const hη).mono fun i hi ↦ (hhi i).trans (by linarith only [hi])
  · apply squeeze_zero _ ho hzero
    intro i
    rw [Sample.stats_openMass_eq]
    exact div_nonneg (Sample.openWeight_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  · intro u v
    apply squeeze_zero _ (fun i ↦ hh i (u i) (v i)) hzero
    intro i
    rw [Sample.stats_helper_eq]
    exact div_nonneg (Sample.size_nonneg _) (sq_nonneg _)

end Cap713
