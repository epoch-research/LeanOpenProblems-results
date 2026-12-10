import FormalConjecturesUtil

/-! # Turning finite key-mask tail bounds into a single infinite set -/

open Finset MeasureTheory ProbabilityTheory Filter AdditiveCombinatorics
open scoped Topology

namespace Erdos66.KeyedAssembly

variable {K : Type*} {X : K → Type*}

/-- A cylinder event is given by finitely many relevant keys and a finite list of bad assignments
on those keys. No common key set is required across events, even in the same stage. -/
structure Pattern (X : K → Type*) where
  support : Finset K
  bad : Finset (∀ i : support, X i)

def Pattern.event (P : Pattern X) : Set (∀ i, X i) := cylinder P.support (P.bad : Set _)

@[simp] theorem Pattern.mem_event (P : Pattern X) (ω : ∀ i, X i) :
    ω ∈ P.event ↔ P.support.restrict ω ∈ P.bad := Iff.rfl

noncomputable def Pattern.mass (P : Pattern X) (m : ∀ i, X i → ℝ) : ℝ :=
  ∑ w ∈ P.bad, ∏ i : P.support, m i (w i)

section Assembly

variable [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
variable (p : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (p i)]
variable (m : ∀ i, X i → ℝ) (hm : ∀ i x, (p i).real {x} = m i x)
include hm

/-- A finite combinatorial sum against product weights gives the true cylinder probability. -/
theorem Pattern.measureReal_event (P : Pattern X) :
    (Measure.infinitePi p).real P.event = P.mass m := by
  classical
  rw [measureReal_def, Pattern.event, Measure.infinitePi_cylinder _ P.bad.finite_toSet.measurableSet,
    ← measureReal_def, ← sum_measureReal_singleton, Pattern.mass]
  refine sum_congr rfl fun w _ => ?_
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  exact prod_congr rfl (fun i _ => hm _ _)

/-- Signature union bound at one stage. The index set can combine a small set of near-stage
signatures and the ordinary one-event-per-integer far tails. -/
theorem union_mass_le {D : Type*} (s : Finset D) (P : D → Pattern X) :
    (Measure.infinitePi p).real (⋃ j ∈ s, (P j).event) ≤ ∑ j ∈ s, (P j).mass m := by
  classical
  exact (measureReal_biUnion_finset_le s (fun j => (P j).event)).trans_eq
    (sum_congr rfl fun j _ => (P j).measureReal_event p m hm)

/-- Summable total pattern mass per stage implies a common eventual good mask. -/
theorem ae_avoid {D : ℕ → Type*} (s : ∀ k, Finset (D k)) (P : ∀ k, D k → Pattern X)
    {r : ℕ → ℝ} (hr : Summable r)
    (h : ∀ᶠ k in atTop, ∑ j ∈ s k, (P k j).mass m ≤ r k) :
    ∀ᵐ ω ∂Measure.infinitePi p, ∀ᶠ k in atTop, ∀ j ∈ s k, ω ∉ (P k j).event := by
  let E (k) := ⋃ j ∈ s k, (P k j).event
  have hs : Summable (fun k => (Measure.infinitePi p).real (E k)) := by
    apply hr.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h] with k hk
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (union_mass_le p m hm (s k) (P k)).trans hk
  have hsum : ∑' k, (Measure.infinitePi p) (E k) ≠ ⊤ := by
    simpa [measureReal_def] using hs.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  exact hω.mono fun k hk j hj hj' => hk (Set.mem_iUnion₂.2 ⟨j, hj, hj'⟩)

/-- A mask constructor, approximation profile, and compressed finite estimates suffice.
`hRep` is purely deterministic: avoiding every bad event of the stage gives an acceptable row.
`hbd` involves ordinary finite sums, not infinite-product measures. -/
theorem exists_limit {D : ℕ → Type*} (s : ∀ k, Finset (D k)) (P : ∀ k, D k → Pattern X)
    (A : (∀ i, X i) → Set ℕ) (st : ℕ → ℕ) (hst : Tendsto st atTop atTop)
    {c : ℝ} {z ε r : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hz : Tendsto (fun n : ℕ => z n / Real.log n) atTop (𝓝 c))
    (hr : Summable r) (hbd : ∀ᶠ k in atTop, ∑ j ∈ s k, (P k j).mass m ≤ r k)
    (hRep : ∀ᶠ n in atTop, ∀ ω : ∀ i, X i, (∀ j ∈ s (st n), ω ∉ (P (st n) j).event) →
      |(sumRep (A ω) n : ℝ) - z n| ≤ ε n * Real.log n) :
    ∃ B : Set ℕ, Tendsto (fun n : ℕ => (sumRep B n : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨ω, hω⟩ := (ae_avoid p m hm s P hr hbd).exists
  refine ⟨A ω, ?_⟩
  have hlo := hz.sub hε
  have hhi := hz.add hε
  simp only [sub_zero, add_zero] at hlo hhi
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh : ∀ᶠ n in atTop,
      |(sumRep (A ω) n : ℝ) / Real.log n - z n / Real.log n| ≤ ε n := by
    filter_upwards [hst.eventually hω, hRep, hl.eventually_gt_atTop 0] with n h hn hn'
    rw [← sub_div, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    exact hn ω h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hh] with n hn
    linarith [(abs_le.mp hn).1]
  · filter_upwards [hh] with n hn
    linarith [(abs_le.mp hn).2]

/-- Instead of specifying a decaying tolerance for all stages, one can estimate a new family
of bad cylinders at each fixed precision. The same mask then attains all precisions eventually. -/
theorem exists_limit_at_each_precision {D : ℕ → ℕ → Type*}
    (s : ∀ j k, Finset (D j k)) (P : ∀ j k, D j k → Pattern X)
    (A : (∀ i, X i) → Set ℕ) (st : ℕ → ℕ) (hst : Tendsto st atTop atTop)
    {c : ℝ} {z : ℕ → ℝ} (hz : Tendsto (fun n : ℕ => z n / Real.log n) atTop (𝓝 c))
    (hbd : ∀ j, ∃ r : ℕ → ℝ, Summable r ∧
      ∀ᶠ k in atTop, ∑ b ∈ s j k, (P j k b).mass m ≤ r k)
    (hRep : ∀ j, ∀ᶠ n in atTop, ∀ ω : ∀ i, X i,
      (∀ b ∈ s j (st n), ω ∉ (P j (st n) b).event) →
      |(sumRep (A ω) n : ℝ) - z n| ≤ (1 / ((j : ℝ) + 1)) * Real.log n) :
    ∃ B : Set ℕ, Tendsto (fun n : ℕ => (sumRep B n : ℝ) / Real.log n) atTop (𝓝 c) := by
  have hg (j) : ∀ᵐ ω ∂Measure.infinitePi p, ∀ᶠ k in atTop, ∀ b ∈ s j k,
      ω ∉ (P j k b).event := by
    obtain ⟨r, hr, h⟩ := hbd j
    exact ae_avoid p m hm (s j) (P j) hr h
  obtain ⟨ω, hω⟩ := (ae_all_iff.mpr hg).exists
  refine ⟨A ω, Metric.tendsto_nhds.mpr fun η hη => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < η/2 by linarith)
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hst.eventually (hω j), hRep j, hl.eventually_gt_atTop 0,
    Metric.tendsto_nhds.mp hz _ (show 0 < η/2 by linarith)] with n hn hRow hLog hModel
  have hsub : dist ((sumRep (A ω) n : ℝ) / Real.log n) (z n / Real.log n) ≤ 1 / ((j : ℝ)+1) := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hLog, div_le_iff₀ hLog]
    exact hRow ω hn
  exact (dist_triangle _ (z n / Real.log n) c).trans_lt (by linarith)

end Assembly

/-- Entropy versus tail cost: an exponential gap suffices for a summable union bound. -/
theorem summable_stage_mass {D : ℕ → Type*} (s : ∀ k, Finset (D k)) (x : ∀ k, D k → ℝ)
    (hx : ∀ k j, 0 ≤ x k j) {H C : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcard : ∀ᶠ k in atTop, ((s k).card : ℝ) ≤ Real.exp (H k))
    (hcost : ∀ᶠ k in atTop, ∀ j ∈ s k, x k j ≤ Real.exp (-C k))
    (hgap : ∀ᶠ k in atTop, H k - C k ≤ -(k : ℝ)*δ) :
    Summable (fun k => ∑ j ∈ s k, x k j) := by
  have hb : Summable (fun k : ℕ => Real.exp ((k:ℝ) * (-δ))) :=
    Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hδ)
  apply hb.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hcard, hcost, hgap] with k hi hu hg
  rw [Real.norm_of_nonneg (sum_nonneg fun j _ => hx k j)]
  calc
    _ ≤ ∑ _j ∈ s k, Real.exp (-C k) := sum_le_sum fun j hj => hu j hj
    _ = (s k).card * Real.exp (-C k) := by simp
    _ ≤ Real.exp (H k) * Real.exp (-C k) := by gcongr
    _ = Real.exp (H k - C k) := by rw [← Real.exp_add]; rfl
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- Marginals for Boolean masks with arbitrary activation probabilities. -/
theorem bernoulli_mass (a : unitInterval) (x : Bool) :
    (bernoulliMeasure true false a).real {x} = if x then (a : ℝ) else 1 - a := by
  cases x <;> simp

end Erdos66.KeyedAssembly
