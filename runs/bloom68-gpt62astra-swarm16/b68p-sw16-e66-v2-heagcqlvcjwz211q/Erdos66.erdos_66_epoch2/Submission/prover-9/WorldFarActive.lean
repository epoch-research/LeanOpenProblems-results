import Submission.E66WorldLaw
import Submission.FarActive

/-! # Raw activation of optional palettes

For far pairs it suffices that the coordinate is `some`, regardless of which
palette was sampled. The probability of this event is `q`, not the smaller
probability of observing one specified palette. A formula for the `none` atom
therefore suffices for both the one-coordinate and the joint activation law.
-/

namespace Erdos66.FarActive

open MeasureTheory

private theorem isSome_eq_compl_none (B : Type*) :
    {o : Option B | o.isSome} = ({none} : Set (Option B))ᶜ := by
  ext o; cases o <;> simp

section Option

variable {I : Type*} {B : I → Type*} [∀ i, MeasurableSpace (Option (B i))]
    [∀ i, MeasurableSingletonClass (Option (B i))]
    (P : (i : I) → Measure (Option (B i))) [∀ i, IsProbabilityMeasure (P i)]

/-- A product-space formula for the `none` atom gives the raw activation
probability in the coordinate measure itself. -/
theorem coord_isSome_of_atom_none {i : I} {q : ℝ}
    (h : (Measure.infinitePi P).real {ω | ω i = none} = 1 - q) :
    P i {o | o.isSome} = ENNReal.ofReal q := by
  have hm := (measurePreserving_eval_infinitePi P i).measure_preimage
    (measurableSet_singleton (none : Option (B i))).nullMeasurableSet
  have hn : (P i).real {none} = 1 - q := (congrArg ENNReal.toReal hm).symm.trans h
  rw [← ofReal_measureReal (measure_ne_top (P i) _), isSome_eq_compl_none,
    probReal_compl_eq_one_sub (measurableSet_singleton _), hn, sub_sub_cancel]

/-- Finite joint raw activation law from the sampler's one-coordinate `none` atom. -/
theorem product_isSome_of_atom_none (q : I → ℝ)
    (h : ∀ i, (Measure.infinitePi P).real {ω | ω i = none} = 1 - q i) (s : Finset I) :
    Measure.infinitePi P (⋂ i ∈ s, {ω | (ω i).isSome}) = ∏ i ∈ s, ENNReal.ofReal (q i) := by
  have hm (i : I) : MeasurableSet {o : Option (B i) | o.isSome} :=
    isSome_eq_compl_none _ ▸ (measurableSet_singleton _).compl
  exact (infinitePi_active_eq P _ hm s).trans
    (Finset.prod_congr rfl fun i _ ↦ coord_isSome_of_atom_none P (h i))

end Option

open scoped Erdos66.Sampler in
/-- The sampler's raw activation probability is the product of `q`, without
any division by the number of palettes and without any marginal hypotheses. -/
theorem sampler_active_eq {I : Type*} (B : I → Type*) [∀ i, Fintype (B i)]
    [∀ i, Nonempty (B i)] (q : I → ℝ) (hq : ∀ i, q i ∈ Set.Icc 0 1) (s : Finset I) :
    Sampler.law B q hq (⋂ i ∈ s, {ω | (ω i).isSome}) = ∏ i ∈ s, ENNReal.ofReal (q i) :=
  product_isSome_of_atom_none (fun i ↦ (Sampler.draw (α := B i) (q i) (hq i)).toMeasure)
    q (fun i ↦ Sampler.atom B q hq i none) s

/-- Event that a raw world vertex activates (no fixed palette required). -/
def activeAt (G : World) (v : Window.Raw) : Set G.Ω := {ω | (ω v).isSome}

/-- Membership in the represented set forces activation of its raw vertex. -/
theorem activeAt_of_mem_A {G : World} {ω : G.Ω} {x : ℕ} (hx : x ∈ G.A ω) :
    ω ∈ activeAt G (G.ctx x) := by
  change (ω (G.ctx x)).isSome = true
  rw [((G.mem_A ω x).mp hx).2.2]
  rfl

end Erdos66.FarActive

namespace Erdos66.World

open scoped Erdos66.Sampler

/-- Joint activation under the canonical WorldLaw; `G.q` is the capped raw probability. -/
theorem μ_active_eq (G : World) (s : Finset Window.Raw) :
    G.μ (⋂ v ∈ s, FarActive.activeAt G v) = ∏ v ∈ s, ENNReal.ofReal (G.q v) :=
  FarActive.sampler_active_eq G.Palette G.q G.q_mem s

/-- Independence input to the far-pair probability estimate on the actual world. -/
theorem μ_active_le (G : World) :
    ∀ s : Finset Window.Raw, G.μ (⋂ v ∈ s, FarActive.activeAt G v) ≤
      ∏ v ∈ s, ENNReal.ofReal (G.q v) := fun s ↦ (G.μ_active_eq s).le

end Erdos66.World
