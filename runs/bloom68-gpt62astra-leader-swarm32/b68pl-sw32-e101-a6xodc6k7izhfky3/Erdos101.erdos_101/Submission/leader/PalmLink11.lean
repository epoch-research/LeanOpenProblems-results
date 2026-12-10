import FormalConjecturesUtil

/-! # Discrete Palm reanchoring for almost-surely reciprocal pointers

Null configurations need not be removed from the world type, and pointers
at unoccupied roots can be defined arbitrarily. -/
open Set Filter MeasureTheory
namespace Erdos101.PalmCore
variable {X G : Type*} [MeasurableSpace X] [Countable G]

/-- Full-group element with measurable pieces and a.e. reciprocal incoming tag,
restricted to an occupied-root event. No nonsingularity assumptions on null fibers. -/
theorem reanchor_on_ae (μ : Measure X) (A : G → X → X) (hA : ∀ g, MeasurePreserving (A g) μ μ)
    (out back : X → G) (mout : ∀ g, MeasurableSet {x | out x = g})
    (mback : ∀ g, MeasurableSet {x | back x = g}) (O : Set X) (hO : MeasurableSet O)
    (recip : ∀ g, ∀ᵐ x ∂μ, x ∈ O ∧ out x = g ↔ A g x ∈ O ∧ back (A g x) = g) :
    MeasurePreserving (fun x => A (out x) x) ((μ O)⁻¹ • μ.restrict O) ((μ O)⁻¹ • μ.restrict O) := by
  classical
  let T := fun x => A (out x) x
  have pre (s : Set X) : T ⁻¹' s = ⋃ g, (A g ⁻¹' s ∩ {x | out x = g}) := by
    ext x; constructor
    · intro h; exact mem_iUnion.mpr ⟨out x,h,rfl⟩
    · intro h; obtain ⟨g,hs,hg⟩ := mem_iUnion.mp h
      change A (out x) x ∈ s; change out x = g at hg; rwa [hg]
  have hT : Measurable T := by
    intro s hs; rw [pre]; exact MeasurableSet.iUnion fun i => ((hA i).measurable hs).inter (mout i)
  apply MeasurePreserving.smul_measure
  refine ⟨hT, Measure.ext (fun s hs => ?_)⟩
  let Y := fun g => s ∩ O ∩ {x | back x = g}
  let B := fun g => (A g ⁻¹' s ∩ {x | out x = g}) ∩ O
  have hB : ∀ i, MeasurableSet (B i) := fun i => (((hA i).measurable hs).inter (mout i)).inter hO
  have hY : ∀ i, MeasurableSet (Y i) := fun i => (hs.inter hO).inter (mback i)
  have dB : Pairwise (Function.onFun Disjoint B) := by
    intro i j ij; exact Set.disjoint_left.mpr fun {x} hi hj => ij (hi.1.2.symm.trans hj.1.2)
  have dY : Pairwise (Function.onFun Disjoint Y) := by
    intro i j ij; exact Set.disjoint_left.mpr fun {x} hi hj => ij (hi.2.symm.trans hj.2)
  have cover : (⋃ g, Y g) = s ∩ O := by
    ext x; exact ⟨fun h => (mem_iUnion.mp h).elim (fun _ h => h.1),
      fun h => mem_iUnion.mpr ⟨back x,h,rfl⟩⟩
  have piece (g) : B g =ᵐ[μ] A g ⁻¹' Y g := by
    filter_upwards [recip g] with x hx
    apply propext
    constructor
    · rintro ⟨⟨hs',ho⟩,hx'⟩; have hy := hx.mp ⟨hx',ho⟩; exact ⟨⟨hs',hy.1⟩,hy.2⟩
    · rintro ⟨⟨hs',hy'⟩,hb⟩; have ho := hx.mpr ⟨hy',hb⟩; exact ⟨⟨hs',ho.2⟩,ho.1⟩
  change Measure.map T (μ.restrict O) s = μ.restrict O s
  rw [Measure.map_apply hT hs,Measure.restrict_apply (hT hs), Measure.restrict_apply hs,pre,iUnion_inter]
  calc
    μ (⋃ g, B g) = ∑' i, μ (B i) := measure_iUnion dB hB
    _ = ∑' i, μ (Y i) := tsum_congr fun i =>
      (measure_congr (piece i)).trans ((hA i).measure_preimage (hY i).nullMeasurableSet)
    _ = μ (s ∩ O) := (measure_iUnion dY hY).symm.trans (congrArg μ cover)

/-- Drop-in a.e. variant of `reanchor_palm`; requires both measurable
partitions, rather than inferring the forward one from an exactly reciprocal back tag. -/
theorem reanchor_palm_ae (μ : Measure X) (A : G → X → X) (hA : ∀ g, MeasurePreserving (A g) μ μ)
    (out back : X → G) (mout : ∀ g, MeasurableSet {x | out x = g})
    (mback : ∀ g, MeasurableSet {x | back x = g})
    (recip : ∀ g, ∀ᵐ x ∂μ, back (A g x) = g ↔ out x = g) (O : Set X) (hO : MeasurableSet O)
    (hkeep : (fun x => A (out x) x) ⁻¹' O =ᵐ[μ] O) :
    MeasurePreserving (fun x => A (out x) x) ((μ O)⁻¹ • μ.restrict O) ((μ O)⁻¹ • μ.restrict O) := by
  apply reanchor_on_ae μ A hA out back mout mback O hO
  intro g
  filter_upwards [recip g, hkeep] with x h hx
  change (A (out x) x ∈ O) = (x ∈ O) at hx
  constructor
  · rintro ⟨ho,hg⟩; exact ⟨hg ▸ hx.mpr ho,h.mpr hg⟩
  · rintro ⟨ho,hg⟩; have hc := h.mp hg; exact ⟨hx.mp (hc ▸ ho),hc⟩

/-- A directly usable tag interface: at a hot root in a stationary action,
forward and reverse pointers each know the other's displacement after moving. Only
the hot-root links need reciprocal tests a.s.; no test on a cold root. -/
theorem jump_palm [AddGroup G] (μ : Measure X) (A : G → X → X)
    (hA : ∀ g, MeasurePreserving (A g) μ μ) (hundo : ∀ g x, A (-g) (A g x) = x)
    (O : Set X) (hO : MeasurableSet O) (next prev : X → G)
    (mn : ∀ g, MeasurableSet {x | next x = g}) (mp : ∀ g, MeasurableSet {x | prev x = g})
    (hn : ∀ᵐ x ∂μ, x ∈ O → A (next x) x ∈ O ∧ prev (A (next x) x) = -next x)
    (hp : ∀ᵐ x ∂μ, x ∈ O → A (prev x) x ∈ O ∧ next (A (prev x) x) = -prev x) :
    MeasurePreserving (fun x => A (next x) x) ((μ O)⁻¹ • μ.restrict O) ((μ O)⁻¹ • μ.restrict O) := by
  classical
  apply reanchor_on_ae μ A hA next (fun y => -prev y) mn _ O hO
  · intro g
    have hy := (hA g).quasiMeasurePreserving.tendsto_ae.eventually hp
    filter_upwards [hn,hy] with x hf hb
    constructor
    · rintro ⟨hx,hg⟩
      specialize hf hx; rw [hg] at hf
      exact ⟨hf.1,by simp [hf.2]⟩
    · rintro ⟨hy,hg⟩
      have he : prev (A g x) = -g := by simpa using congrArg Neg.neg hg
      specialize hb hy
      rw [he,hundo] at hb
      simpa using hb
  · intro g; simpa only [neg_eq_iff_eq_neg] using mp (-g)

end Erdos101.PalmCore
#print axioms Erdos101.PalmCore.reanchor_palm_ae
#print axioms Erdos101.PalmCore.jump_palm
