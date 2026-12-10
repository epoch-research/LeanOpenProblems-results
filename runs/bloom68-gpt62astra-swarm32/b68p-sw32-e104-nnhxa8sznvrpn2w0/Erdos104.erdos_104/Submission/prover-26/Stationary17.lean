import FormalConjecturesUtil

/-! # Stationary empirical limits of finite rank grids

Periodic repetition lets us use *exactly* stationary finite laws rather than
carry Følner boundary errors in the compactness argument. Arbitrary local
integer-valued data, including paths by their displacement graphs, can be
coded by a countable collection of bits at each site. -/

open MeasureTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal

namespace Erdos104.Stationary

abbrev Grid := ℤ × ℤ
abbrev Conf (J : Type*) := Grid → J → Bool

def shift {J : Type*} (t : Grid) (x : Conf J) : Conf J := fun s j => x (s + t) j

lemma continuous_shift {J : Type*} (t : Grid) : Continuous (@shift J t) :=
  continuous_pi fun s => continuous_apply (s + t)

@[simp] lemma shift_zero {J : Type*} (x : Conf J) : shift 0 x = x := by
  ext s j
  simp [shift]

lemma shift_add {J : Type*} (t u : Grid) (x : Conf J) : shift (t+u) x = shift u (shift t x) := by
  ext s j
  simp [shift, add_assoc, add_comm t u]

/-- Law of the code at a uniform root of a finite sample. No measurable
structure is needed on the root type. -/
noncomputable def empirical {ι X : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (f : ι → X) : ProbabilityMeasure X :=
  ⟨((PMF.uniformOfFintype ι).map f).toMeasure, inferInstance⟩

theorem empirical_apply {ι X : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (f : ι → X) {s : Set X} (hs : MeasurableSet s) :
    (empirical f : Measure X) s = (Nat.card {a // f a ∈ s} : ℝ≥0∞) / Fintype.card ι := by
  classical
  let : MeasurableSpace ι := ⊤
  have hf : Measurable f := fun _ _ => trivial
  change ((PMF.uniformOfFintype ι).map f).toMeasure s = _
  rw [PMF.toMeasure_map_apply f _ s hf hs, PMF.toMeasure_uniformOfFintype_apply _ (hf hs)]
  rw [Nat.card_eq_fintype_card]
  rfl

lemma measurePreserving_empirical {ι X : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (f : ι → X) {T : X → X} (hT : Measurable T) (e : Equiv.Perm ι)
    (h : ∀ i, T (f i) = f (e i)) : MeasurePreserving T (empirical f : Measure X) (empirical f) := by
  classical
  refine ⟨hT, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hT hs, empirical_apply f (hT hs), empirical_apply f hs]
  congr 2
  exact Nat.card_congr
    { toFun := fun a => ⟨e a.val, (h a.val) ▸ a.property⟩
      invFun := fun b => ⟨e.symm b.val, by simpa [h] using b.property⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.val)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.val) }

/-- A rank grid rooted in a finite quotient, for instance `(ZMod m)²`. -/
def periodic {ι J : Type*} [AddCommGroup ι] (π : Grid →+ ι) (a : ι → J → Bool) (r : ι) : Conf J :=
  fun s j => a (r + π s) j

lemma periodic_shift {ι J : Type*} [AddCommGroup ι] (π : Grid →+ ι) (a : ι → J → Bool)
    (t : Grid) (r : ι) : shift t (periodic π a r) = periodic π a (r + π t) := by
  ext s j
  simp only [shift, periodic, map_add]
  abel_nf

lemma periodic_invariant {ι J : Type*} [Countable J] [AddCommGroup ι] [Fintype ι] (π : Grid →+ ι)
    (a : ι → J → Bool) (t : Grid) :
    MeasurePreserving (shift t) (empirical (periodic π a) : Measure (Conf J))
      (empirical (periodic π a)) :=
  measurePreserving_empirical (periodic π a) (continuous_shift t).measurable
    (Equiv.addRight (π t)) (periodic_shift π a t)

lemma measurePreserving_limit {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetrizableSpace X] {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {T : X → X} (hT : Continuous T)
    (h : ∀ n, MeasurePreserving T (μs n : Measure X) (μs n)) :
    MeasurePreserving T (μ : Measure X) μ := by
  have he (n) : (μs n).map hT.measurable.aemeasurable = μs n :=
    ProbabilityMeasure.toMeasure_injective (h n).map_eq
  have H := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ hμ hT
  simp only [he] at H
  exact ⟨hT.measurable, congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique H hμ)⟩

/-- One weak limit handles *all* finite windows and all shifts at once. -/
theorem exists_limit {ι : ℕ → Type*} {J : Type*} [Countable J]
    [∀ n, AddCommGroup (ι n)] [∀ n, Fintype (ι n)]
    (π : ∀ n, Grid →+ ι n) (a : ∀ n, ι n → J → Bool) :
    ∃ (μ : ProbabilityMeasure (Conf J)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => empirical (periodic (π (φ k)) (a (φ k)))) atTop (𝓝 μ) ∧
      ∀ t : Grid, MeasurePreserving (shift t) (μ : Measure (Conf J)) μ := by
  obtain ⟨μ,φ,hφ,hμ⟩ := CompactSpace.tendsto_subseq (fun n => empirical (periodic (π n) (a n)))
  exact ⟨μ,φ,hφ,hμ,fun t => measurePreserving_limit hμ (continuous_shift t)
    (fun k => periodic_invariant (π (φ k)) (a (φ k)) t)⟩

end Erdos104.Stationary
