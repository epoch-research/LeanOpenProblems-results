import FormalConjecturesUtil

/-!
# Rate pruning for several Palm successors

We work on the occupied-point Palm space.  Each color has its own invariant
sigma algebra.  Simultaneously remove leaves with too few remaining marked
points.  The loss is charged to disjoint measurable leaf masks in each
color, not once per pruning round.  All rates are conditional expectations
on the *original* space, so no suspension or continuous flow is required.
-/
namespace Erdos101.PalmCore

open MeasureTheory Set Filter Topology

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} [Fintype ι]

noncomputable def density (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (H : Set Ω) : Ω → ℝ :=
  μ[H.indicator (1 : Ω → ℝ) | m]

lemma density_measurable (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (H : Set Ω) :
    Measurable[m] (density μ m H) := stronglyMeasurable_condExp.measurable

lemma density_integral (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {H S : Set Ω} (hH : MeasurableSet[m₀] H) (hS : MeasurableSet[m] S) :
    ∫ x in S, density μ m H x ∂μ = μ.real (H ∩ S) := by
  unfold density
  rw [setIntegral_condExp (μ:=μ) (f:=H.indicator (1 : Ω → ℝ)) hm ((integrable_const (1 : ℝ)).indicator hH) hS,
    integral_indicator_one hH, measureReal_restrict_apply hH]

lemma density_upper (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {H S : Set Ω} (hH : MeasurableSet[m₀] H) (hS : MeasurableSet[m] S) (a : ℝ)
    (h : ∀ x ∈ S, density μ m H x ≤ a) : μ.real (H ∩ S) ≤ a * μ.real S := by
  have hh := setIntegral_mono_on (f := density μ m H) (g := fun _ => a)
    integrable_condExp.integrableOn (integrable_const _).integrableOn (hm S hS) h
  rwa [density_integral μ hm hH hS, setIntegral_const, smul_eq_mul, mul_comm] at hh

lemma density_lower (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {H S : Set Ω} (hH : MeasurableSet[m₀] H) (hS : MeasurableSet[m] S) (a : ℝ)
    (h : ∀ x ∈ S, a ≤ density μ m H x) : a * μ.real S ≤ μ.real (H ∩ S) := by
  have hh := setIntegral_mono_on (f := fun _ => a) (g := density μ m H)
    (integrable_const _).integrableOn integrable_condExp.integrableOn (hm S hS) h
  rwa [setIntegral_const, smul_eq_mul, mul_comm, density_integral μ hm hH hS] at hh

noncomputable def masks (μ : Measure[m₀] Ω) (m : ι → MeasurableSpace Ω) (H : Set Ω) (a : ℝ) :
    ℕ → ι → Set Ω
  | 0, _ => ∅
  | n+1, i => masks μ m H a n i ∪ {x | density μ (m i) (H \ ⋃ j, masks μ m H a n j) x < a}

omit [Fintype ι] in
private lemma masks_meas (μ : Measure[m₀] Ω) (m : ι → MeasurableSpace Ω) (H : Set Ω) (a : ℝ)
    (n : ℕ) (i : ι) : MeasurableSet[m i] (masks μ m H a n i) := by
  induction n with
  | zero => exact @MeasurableSet.empty Ω (m i)
  | succ n ih => exact ih.union (measurableSet_lt (density_measurable ..) measurable_const)

private lemma tendsto_measureReal_inter (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {S : ℕ → Set Ω}
    (hS : ∀ n, MeasurableSet (S n)) (anti : Antitone S) :
    Tendsto (fun n => μ.real (S n)) atTop (𝓝 (μ.real (⋂ n, S n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (hS n).nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩)

/-- Simultaneous rich-core lemma. Starting from any measurable node family
`H`, at total probability cost at most `a * (#directions)` there is a
common subfamily with conditional density at least `a/2` on its supporting
leaves in *every* direction. The masks `G i` are genuinely measurable in the
respective leaf sigma algebras. -/
theorem exists_dense_core (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ] (m : ι → MeasurableSpace Ω)
    (hm : ∀ i, m i ≤ m₀) (H : Set Ω) (hH : MeasurableSet[m₀] H) (a : ℝ) (ha : 0 < a) :
    ∃ G : ι → Set Ω, (∀ i, MeasurableSet[m i] (G i)) ∧
      let K := H ∩ ⋂ i, G i
      MeasurableSet K ∧ μ.real H ≤ μ.real K + a * Fintype.card ι ∧
      (∀ i, ∀ᵐ x ∂μ, x ∈ G i → a/2 ≤ density μ (m i) K x) := by
  classical
  let C := masks μ m H a
  let S : ℕ → Set Ω := fun n => H \ ⋃ i, C n i
  have Cmeas (n i) : MeasurableSet[m i] (C n i) := masks_meas μ m H a n i
  have Smeas (n) : MeasurableSet (S n) := hH.diff (MeasurableSet.iUnion (fun i => hm i _ (Cmeas n i)))
  have small (n i) : C n i ⊆ C (n+1) i := subset_union_left
  have anti : Antitone S := antitone_nat_of_succ_le (fun n x hx => ⟨hx.1, fun hx' => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
    exact hx.2 (mem_iUnion.mpr ⟨i,small n i hi⟩)⟩)
  have step (n) : μ.real (S n) - μ.real (S (n+1)) ≤ a *
      ((∑ i, μ.real (C (n+1) i)) - ∑ i, μ.real (C n i)) := by
    let D := fun i => C (n+1) i \ C n i
    have hD (i) : MeasurableSet[m i] (D i) := (Cmeas (n+1) i).diff (Cmeas n i)
    have low (i) : μ.real (S n ∩ D i) ≤ a * μ.real (D i) := by
      apply density_upper μ (hm i) (Smeas n) (hD i)
      exact fun x hx => (hx.1.resolve_left hx.2).le
    have hsub : S n \ S (n+1) ⊆ ⋃ i, S n ∩ D i := by
      intro x hx
      have hx' : x ∈ ⋃ i, C (n+1) i := by
        by_contra h; exact hx.2 ⟨hx.1.1,h⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
      exact mem_iUnion.mpr ⟨i,hx.1,hi,fun h => hx.1.2 (mem_iUnion.mpr ⟨i,h⟩)⟩
    rw [← measureReal_sdiff (anti (Nat.le_succ n)) (Smeas (n+1))]
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    refine (Finset.sum_le_sum (fun i _ => low i)).trans_eq ?_
    have deq (i) : μ.real (D i) = μ.real (C (n+1) i) - μ.real (C n i) :=
      measureReal_sdiff (μ:=μ) (small n i) (hm _ _ (Cmeas _ _))
    simp only [deq, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have cumul (n) : μ.real H ≤ μ.real (S n) + a * ∑ i, μ.real (C n i) := by
    induction n with
    | zero => simp [S,C,masks]
    | succ n ih => linarith [step n]
  let G : ι → Set Ω := fun i => (⋃ n, C n i)ᶜ
  let K := H ∩ ⋂ i, G i
  have Gmeas (i) : MeasurableSet[m i] (G i) := (MeasurableSet.iUnion (fun n => Cmeas n i)).compl
  have hK : MeasurableSet K := hH.inter (MeasurableSet.iInter (fun i => hm i _ (Gmeas i)))
  have KI : K = ⋂ n, S n := by
    ext x; simp only [K, G, S, mem_inter_iff,Set.mem_sdiff,mem_iInter,mem_compl_iff,
      mem_iUnion,not_exists]
    exact ⟨fun h n => ⟨h.1,fun i => h.2 i n⟩, fun h => ⟨(h 0).1, fun i n => (h n).2 i⟩⟩
  have base (n) : μ.real H ≤ μ.real (S n) + a * Fintype.card ι := by
    refine (cumul n).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ ha.le) _)
    calc
      (∑ i, μ.real (C n i)) ≤ ∑ _ : ι, (1:ℝ) := Finset.sum_le_sum (fun i _ => by
        simpa using (measureReal_mono (μ:=μ) (subset_univ (C n i))))
      _ = _ := by simp
  refine ⟨G,Gmeas,hK, ?_, ?_⟩
  · change μ.real H ≤ μ.real K + _
    rw [KI]
    exact ge_of_tendsto ((tendsto_measureReal_inter μ Smeas anti).add_const _) (Eventually.of_forall base)
  · intro i
    let B := G i ∩ {x | density μ (m i) K x < a/2}
    have mB : MeasurableSet[m i] B := (Gmeas i).inter (measurableSet_lt (density_measurable ..) measurable_const)
    have hi (n) : a * μ.real B ≤ μ.real (S n ∩ B) := by
      apply density_lower μ (hm i) (Smeas n) mB
      intro x hx; by_contra! hh
      exact hx.1 (mem_iUnion.mpr ⟨n+1,Or.inr hh⟩)
    have hlo := ge_of_tendsto (tendsto_measureReal_inter μ (S:=fun n => S n ∩ B)
      (fun n => (Smeas n).inter (hm i _ mB)) (fun _ _ h => inter_subset_inter_left B (anti h)))
      (Eventually.of_forall hi)
    rw [← iInter_inter B S, ← KI] at hlo
    have hup := density_upper μ (hm i) hK mB (a/2) (fun _ hx => hx.2.le)
    have hnull : μ B = 0 := (measureReal_eq_zero_iff (μ:=μ) (s:=B)).mp (by
      have := measureReal_nonneg (μ:=μ) (s:=B)
      nlinarith)
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hnull
    push Not at hx
    exact hx

section Anchor
variable {X G : Type*} [MeasurableSpace X] [Countable G]

/-- The full-group rerooting lemma. A countably piecewise stationary
translation with reciprocal predecessor/successor tags preserves the law.
No action, ergodicity, invertibility on null fibers, or independence
hypothesis on the tags is used. Write `out x` for the chosen displacement
and `back y` for the negative return displacement at the new root. -/
theorem reanchor (μ : Measure X) (A : G → X → X) (hA : ∀ g, MeasurePreserving (A g) μ μ)
    (out back : X → G) (hm : ∀ g, MeasurableSet {x | back x = g})
    (recip : ∀ g x, back (A g x) = g ↔ out x = g) :
    MeasurePreserving (fun x => A (out x) x) μ μ := by
  classical
  let T := fun x => A (out x) x
  let Y := fun (s : Set X) (g : G) => s ∩ {x | back x = g}
  have pre (s : Set X) : T ⁻¹' s = ⋃ g, A g ⁻¹' Y s g := by
    ext x
    constructor
    · intro h; exact mem_iUnion.mpr ⟨out x,h,(recip _ x).2 rfl⟩
    · intro h; obtain ⟨g,hs,hg⟩ := mem_iUnion.mp h
      change A (out x) x ∈ s; rwa [(recip _ _).1 hg]
  have YM {s : Set X} (hs : MeasurableSet s) (i) : MeasurableSet (Y s i) := hs.inter (hm i)
  have hT : Measurable T := by
    intro s hs; rw [pre]; exact MeasurableSet.iUnion fun i => (hA i).measurable (YM hs i)
  refine ⟨hT, Measure.ext (fun s hs => ?_)⟩
  change (Measure.map T μ) s = _
  rw [Measure.map_apply hT hs, pre]
  have disj₁ : Pairwise (Function.onFun Disjoint (fun g => A g ⁻¹' Y s g)) := by
    intro i j ij; refine Set.disjoint_left.mpr fun {x} hi hj => ij ?_
    exact ((recip _ _).mp hi.2).symm.trans ((recip _ _).mp hj.2)
  have disj₂ : Pairwise (Function.onFun Disjoint (Y s)) := by
    intro i j ij; exact Set.disjoint_left.mpr fun {x} hi hj => ij (hi.2.symm.trans hj.2)
  have cover : (⋃ g, Y s g) = s := by
    ext x; exact ⟨fun h => (mem_iUnion.mp h).elim (fun _ h => h.1),
      fun h => mem_iUnion.mpr ⟨back x,h,rfl⟩⟩
  rw [measure_iUnion disj₁ (fun i => (hA i).measurable (YM hs i))]
  calc
    (∑' i, μ (A i ⁻¹' Y s i)) = ∑' i, μ (Y s i) := tsum_congr
      (fun i => (hA i).measure_preimage (YM hs i).nullMeasurableSet)
    _ = μ s := (measure_iUnion disj₂ (YM hs)).symm.trans (congrArg μ cover)

/-- On the occupied-site Palm distribution, rerooting at a color successor
is still measure-preserving. Empty input roots may be assigned zero step. -/
theorem reanchor_palm (μ : Measure X) (A : G → X → X) (hA : ∀ g, MeasurePreserving (A g) μ μ)
    (out back : X → G) (hm : ∀ g, MeasurableSet {x | back x = g})
    (recip : ∀ g x, back (A g x) = g ↔ out x = g) (O : Set X) (hO : MeasurableSet O)
    (hkeep : (fun x => A (out x) x) ⁻¹' O = O) :
    MeasurePreserving (fun x => A (out x) x) ((μ O)⁻¹ • μ.restrict O) ((μ O)⁻¹ • μ.restrict O) := by
  have h := (reanchor μ A hA out back hm recip).restrict_preimage hO
  rw [hkeep] at h
  exact h.smul_measure _

/-- Mass transport for clock-point allocations: the expected total emitted
at the old root agrees with the expected total received from all reanchored
roots. Works with arbitrary multiplicities, even for arcs sharing cells. -/
theorem transport (μ : Measure X) (A : G → X → X) (hA : ∀ g, MeasurePreserving (A g) μ μ)
    (w : G → X → ENNReal) (hw : ∀ g, Measurable (w g)) :
    (∫⁻ x, ∑' g, w g (A g x) ∂μ) = ∫⁻ x, ∑' g, w g x ∂μ := by
  rw [lintegral_tsum (μ:=μ) (f:=fun i x => w i (A i x)) (fun i => ((hw i).comp (hA i).measurable).aemeasurable),
    lintegral_tsum (μ:=μ) (f:=w) (fun i => (hw i).aemeasurable)]
  exact tsum_congr fun i => (hA i).lintegral_comp (hw i)

end Anchor

end Erdos101.PalmCore
#print axioms Erdos101.PalmCore.exists_dense_core

#print axioms Erdos101.PalmCore.reanchor_palm
#print axioms Erdos101.PalmCore.transport
