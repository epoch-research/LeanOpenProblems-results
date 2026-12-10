import FormalConjecturesUtil

/-! # Sparse graph tails for far representations in dyadic slabs

In slab `j`, each active pair counted by `Z j n` can contribute at most `W j` to
`F j n`. We turn a tail bound for a single `Z j n` into one summable bound for
failure anywhere in the slab, then apply the first Borel–Cantelli lemma. The
argument needs neither independence across targets nor measurability of `F` or `Z`.
-/

namespace Erdos66.FarSlab

open Filter MeasureTheory
open scoped BigOperators ENNReal

variable {Ω : Type*}

/-- The far mass exceeds its budget for at least one target in the dyadic slab. -/
def badSlab (F : ℕ → ℕ → Ω → ℕ) (ε : ℝ) (j : ℕ) : Set Ω :=
  {ω | ∃ n : ℕ, 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) ∧ ε * j < (F j n ω : ℝ)}

section Measure

variable [MeasurableSpace Ω] {μ : Measure Ω} {F Z : ℕ → ℕ → Ω → ℕ}

/-- A single integer rank suffices on a fixed slab. The two units of slack in
`δ * r ≥ C + 2` pay for the `2^j` targets and leave the summable bound `exp (-j)`. -/
theorem measure_badSlab_le {j r W : ℕ} {ε M δ C : ℝ}
    (hF : ∀ n, 2 ^ j ≤ n → n < 2 ^ (j + 1) → ∀ ω, F j n ω ≤ W * Z j n ω)
    (htail : ∀ n, 2 ^ j ≤ n → n < 2 ^ (j + 1) →
      μ {ω | 2 * r * r ≤ Z j n ω} ≤ ENNReal.ofReal ((1 + M) * Real.exp (-δ * j * r)))
    (hcost : (W : ℝ) * (2 * (r : ℝ) * r) ≤ ε * j)
    (hM : 1 + M ≤ Real.exp (C * j)) (hr : C + 2 ≤ δ * r) :
    μ (badSlab F ε j) ≤ ENNReal.ofReal (Real.exp (-(j : ℝ))) := by
  let I := Finset.Ico (2 ^ j) (2 ^ (j + 1))
  let T (n : ℕ) : Set Ω := {ω | 2 * r * r ≤ Z j n ω}
  have hsub : badSlab F ε j ⊆ ⋃ n ∈ I, T n := by
    rintro ω ⟨n, hl, hu, hw⟩
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨hl, hu⟩, ?_⟩⟩
    change 2 * r * r ≤ Z j n ω
    by_contra! hn
    have hnat := (hF n hl hu ω).trans (Nat.mul_le_mul_left W hn.le)
    have hreal : (F j n ω : ℝ) ≤ W * (2 * (r : ℝ) * r) := by exact_mod_cast hnat
    exact hw.not_ge (hreal.trans hcost)
  have hsingle (n : ℕ) (hn : n ∈ I) : μ (T n) ≤ ENNReal.ofReal (Real.exp (-2 * j)) := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hn
    refine (htail n hl hu).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ Real.exp (C * j) * Real.exp (-δ * j * r) :=
        mul_le_mul_of_nonneg_right hM (Real.exp_nonneg _)
      _ ≤ Real.exp (-2 * j) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hcard : I.card = 2 ^ j := by simp [I, pow_succ, Nat.mul_two]
  have hcount : (2 : ℝ) ^ j ≤ Real.exp j := calc
    _ ≤ Real.exp 1 ^ j := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]
  calc
    μ (badSlab F ε j) ≤ μ (⋃ n ∈ I, T n) := measure_mono hsub
    _ ≤ ∑ n ∈ I, μ (T n) := measure_biUnion_finset_le I T
    _ ≤ ∑ _n ∈ I, ENNReal.ofReal (Real.exp (-2 * j)) := Finset.sum_le_sum hsingle
    _ = ENNReal.ofReal ((2 : ℝ) ^ j * Real.exp (-2 * j)) := by
      rw [Finset.sum_const, hcard, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
    _ ≤ ENNReal.ofReal (Real.exp (-(j : ℝ))) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ Real.exp j * Real.exp (-2 * j) := mul_le_mul_of_nonneg_right hcount (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Only the tail of the sequence of slab measures has to satisfy the bound.
We truncate the exceptional prefix before applying Borel–Cantelli, so `μ` need
not even be a finite measure. -/
theorem ae_eventually_far_le_of_measure {ε : ℝ}
    (hbound : ∀ᶠ j in atTop, μ (badSlab F ε j) ≤ ENNReal.ofReal (Real.exp (-(j : ℝ)))) :
    ∀ᵐ ω ∂μ, ∀ᶠ j : ℕ in atTop, ∀ n, 2 ^ j ≤ n → n < 2 ^ (j + 1) →
      (F j n ω : ℝ) ≤ ε * j := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hbound
  let B (j : ℕ) : Set Ω := if J ≤ j then badSlab F ε j else ∅
  have hdom (j : ℕ) : μ (B j) ≤ ENNReal.ofReal (Real.exp (-(j : ℝ))) := by
    by_cases hj : J ≤ j
    · simpa only [B, if_pos hj] using hJ j hj
    · simp [B, hj]
  have hs : (∑' j, μ (B j)) < ∞ :=
    (ENNReal.tsum_le_tsum hdom).trans_lt Real.summable_exp_neg_nat.tsum_ofReal_lt_top
  filter_upwards [ae_eventually_notMem hs.ne] with ω hω
  filter_upwards [hω, eventually_ge_atTop J] with j hnot hj n hl hu
  apply le_of_not_gt
  intro hf
  apply hnot
  simpa only [B, if_pos hj] using (show ω ∈ badSlab F ε j from ⟨n, hl, hu, hf⟩)

end Measure

/-- The integer tail rank chosen for tolerance `ε` and per-pair cap `W j`. -/
noncomputable def slabRank (ε : ℝ) (W : ℕ → ℕ) (j : ℕ) : ℕ :=
  ⌊Real.sqrt (ε * j / (2 * (W j : ℝ)))⌋₊

/-- Rounding down makes the rank affordable. Even a zero per-pair cap is harmless. -/
lemma slabRank_cost {ε : ℝ} (hε : 0 ≤ ε) (W : ℕ → ℕ) (j : ℕ) :
    (W j : ℝ) * (2 * (slabRank ε W j : ℝ) * slabRank ε W j) ≤ ε * j := by
  by_cases hw : W j = 0
  · simp only [hw, Nat.cast_zero, zero_mul]
    exact mul_nonneg hε (Nat.cast_nonneg j)
  have hw' : (0 : ℝ) < W j := by exact_mod_cast Nat.pos_of_ne_zero hw
  have hl : (slabRank ε W j : ℝ) ≤ Real.sqrt (ε * j / (2 * (W j : ℝ))) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  nlinarith only [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * W j)).mp hsq]

/-- Rounding down loses at most `δ j` in the exponent per unit of `j`. Since
`δ j ≤ 1` eventually, the scaled ranks still tend to infinity. -/
lemma tendsto_mul_slabRank {ε : ℝ} {W : ℕ → ℕ} {δ : ℕ → ℝ} (hε : 0 < ε)
    (hδ : ∀ᶠ j in atTop, 0 ≤ δ j ∧ δ j ≤ 1)
    (hgrow : Tendsto (fun j : ℕ ↦ δ j * Real.sqrt ((j : ℝ) / W j)) atTop atTop) :
    Tendsto (fun j ↦ δ j * (slabRank ε W j : ℝ)) atTop atTop := by
  have hscaled := hgrow.const_mul_atTop (Real.sqrt_pos.mpr (by positivity : 0 < ε / 2))
  refine tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [hscaled.eventually_ge_atTop (b + 1), hδ] with j hj hδj
  change b + 1 ≤ Real.sqrt (ε / 2) * (δ j * Real.sqrt ((j : ℝ) / W j)) at hj
  have hf : Real.sqrt (ε * j / (2 * (W j : ℝ))) ≤ (slabRank ε W j : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  rw [← div_mul_div_comm, Real.sqrt_mul (by positivity : 0 ≤ ε / 2)] at hf
  nlinarith only [mul_le_mul_of_nonneg_left hf hδj.1, hδj.2, hj]

section Asymptotic

variable [MeasurableSpace Ω] {μ : Measure Ω} {F Z : ℕ → ℕ → Ω → ℕ}
variable {W : ℕ → ℕ} {M δ : ℕ → ℝ} {C : ℝ}
variable (hF : ∀ᶠ j : ℕ in atTop, ∀ n, 2 ^ j ≤ n → n < 2 ^ (j + 1) →
    ∀ ω, F j n ω ≤ W j * Z j n ω)
variable (htail : ∀ᶠ j : ℕ in atTop, ∀ n, 2 ^ j ≤ n → n < 2 ^ (j + 1) → ∀ r : ℕ, 0 < r →
    μ {ω | 2 * r * r ≤ Z j n ω} ≤ ENNReal.ofReal ((1 + M j) * Real.exp (-δ j * j * r)))
variable (hM : ∀ᶠ j : ℕ in atTop, 1 + M j ≤ Real.exp (C * j))

include hF htail hM

/-- Quantitative version for an arbitrary sequence of affordable integer ranks. -/
theorem eventually_measure_badSlab_le_of_rank {ε : ℝ} {r : ℕ → ℕ}
    (hcost : ∀ᶠ j in atTop, (W j : ℝ) * (2 * (r j : ℝ) * r j) ≤ ε * j)
    (hlim : Tendsto (fun j ↦ δ j * (r j : ℝ)) atTop atTop) :
    ∀ᶠ j in atTop, μ (badSlab F ε j) ≤ ENNReal.ofReal (Real.exp (-(j : ℝ))) := by
  filter_upwards [hF, htail, hM, hcost, hlim.eventually_ge_atTop (C + 2),
    hlim.eventually_gt_atTop 0] with j hFj htj hMj hcj hlarge hpos
  have hr : 0 < r j := Nat.pos_of_ne_zero fun he ↦ by simp [he] at hpos
  exact measure_badSlab_le hFj (fun n hl hu ↦ htj n hl hu (r j) hr) hcj hMj hlarge

variable (hδ : ∀ᶠ j in atTop, 0 ≤ δ j ∧ δ j ≤ 1)
variable (hgrow : Tendsto (fun j : ℕ ↦ δ j * Real.sqrt ((j : ℝ) / W j)) atTop atTop)

include hδ hgrow

/-- Under the square-root growth condition, failures of a fixed tolerance have
exponentially small measure after the union over *all* targets in the slab. -/
theorem eventually_measure_badSlab_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, μ (badSlab F ε j) ≤ ENNReal.ofReal (Real.exp (-(j : ℝ))) :=
  eventually_measure_badSlab_le_of_rank hF htail hM (.of_forall (slabRank_cost hε.le W))
    (tendsto_mul_slabRank hε hδ hgrow)

/-- For every positive tolerance the far representation mass is almost surely
within budget eventually, uniformly over the dyadic slab. -/
theorem ae_eventually_far_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ j : ℕ in atTop, ∀ n, 2 ^ j ≤ n → n < 2 ^ (j + 1) →
      (F j n ω : ℝ) ≤ ε * j :=
  ae_eventually_far_le_of_measure (eventually_measure_badSlab_le hF htail hM hδ hgrow ε hε)

/-- One full-measure set works for every positive tolerance simultaneously. -/
theorem ae_forall_eventually_far_le :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ n,
      2 ^ j ≤ n → n < 2 ^ (j + 1) → (F j n ω : ℝ) ≤ ε * j := by
  have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ j : ℕ in atTop, ∀ n,
      2 ^ j ≤ n → n < 2 ^ (j + 1) → (F j n ω : ℝ) ≤ (1 / ((k : ℝ) + 1)) * j :=
    ae_all_iff.mpr fun k ↦ ae_eventually_far_le hF htail hM hδ hgrow _ (by positivity)
  filter_upwards [hall] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with j hj n hl hu
  exact (hj n hl hu).trans (mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg j))

end Asymptotic

end Erdos66.FarSlab
