import Submission.Scratch7Core.UniformField
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Uniform choice of a component of a countable labeled relation field

A partial equivalence relation represents both the active labels (its diagonal)
and connectivity. Components are encoded by the least natural label in each
class. Translating a component means translating a label and *then* taking the
new least label, not translating the old least label as a number.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace Erdos101.ComponentSelection

/-- A Borel partial equivalence relation: no reflexivity is required off the active diagonal. -/
structure RelField (Ω : Type*) [MeasurableSpace Ω] where
  rel : Ω → ℕ → ℕ → Prop
  measurable_rel : ∀ i j, MeasurableSet {w | rel w i j}
  symm : ∀ {w i j}, rel w i j → rel w j i
  trans : ∀ {w i j k}, rel w i j → rel w j k → rel w i k

namespace RelField

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] (R : RelField Ω)

def active (w : Ω) : Set ℕ := {i | R.rel w i i}

theorem active_left {w i j} (h : R.rel w i j) : i ∈ R.active w := R.trans h (R.symm h)

theorem active_right {w i j} (h : R.rel w i j) : j ∈ R.active w := R.active_left (R.symm h)

theorem measurable_rel_eval {Z : Type*} [MeasurableSpace Z] {p : Z → Ω} {i j : Z → ℕ}
    (hp : Measurable p) (hi : Measurable i) (hj : Measurable j) :
    Measurable (fun z => R.rel (p z) (i z) (j z)) :=
  (measurable_from_prod_countable_left (f := fun q : Ω × (ℕ × ℕ) => R.rel q.1 q.2.1 q.2.2)
    fun n => measurableSet_setOfPred.mp (R.measurable_rel n.1 n.2)).comp (hp.prodMk (hi.prodMk hj))

/-- A representative is active and has no smaller related label. -/
def reps : LabelField Ω ℕ where
  fiber w := {i | R.rel w i i ∧ ∀ j, R.rel w i j → i ≤ j}
  measurable_mem i := (R.measurable_rel i i).inter <| (Measurable.forall fun j =>
    (measurableSet_setOfPred.mp (R.measurable_rel i j)).imp measurable_const).setOf

/-- Total canonicalization, with `i` itself as fallback when `i` is inactive. -/
noncomputable def least (w : Ω) (i : ℕ) : ℕ := by
  classical
  exact Nat.find (p := fun j => R.rel w i j ∨ j = i) ⟨i, Or.inr rfl⟩

theorem measurable_least (i : ℕ) : Measurable (R.least · i) := by
  classical
  unfold least
  apply measurable_find
  intro j
  exact ((measurableSet_setOfPred.mp (R.measurable_rel i j)).or measurable_const).setOf

theorem measurable_least_pair : Measurable (fun z : Ω × ℕ => R.least z.1 z.2) :=
  measurable_from_prod_countable_left R.measurable_least

theorem rel_least {w i} (hi : i ∈ R.active w) : R.rel w i (R.least w i) := by
  classical
  have h : R.rel w i (R.least w i) ∨ R.least w i = i :=
    Nat.find_spec (p := fun j => R.rel w i j ∨ j = i) ⟨i, Or.inr rfl⟩
  exact h.elim id (fun e => e.symm ▸ hi)

theorem least_le {w i j} (h : R.rel w i j) : R.least w i ≤ j := by
  classical
  exact Nat.find_min' (p := fun k => R.rel w i k ∨ k = i) _ (Or.inl h)

theorem least_eq_of_rel {w i j} (h : R.rel w i j) : R.least w i = R.least w j :=
  le_antisymm (R.least_le (R.trans h (R.rel_least (R.active_right h))))
    (R.least_le (R.trans (R.symm h) (R.rel_least (R.active_left h))))

theorem rel_iff_least_eq {w i j} (hi : i ∈ R.active w) (hj : j ∈ R.active w) :
    R.rel w i j ↔ R.least w i = R.least w j :=
  ⟨R.least_eq_of_rel, fun h => R.trans (R.rel_least hi) (h.symm ▸ R.symm (R.rel_least hj))⟩

theorem least_mem {w i} (hi : i ∈ R.active w) : R.least w i ∈ R.reps.fiber w :=
  ⟨R.active_right (R.rel_least hi), fun _ h => R.least_le (R.trans (R.rel_least hi) h)⟩

theorem least_eq_self {w i} (hi : i ∈ R.reps.fiber w) : R.least w i = i :=
  le_antisymm (R.least_le hi.1) (hi.2 _ (R.rel_least hi.1))

theorem rel_iff_eq_rep {w i n} (hi : i ∈ R.active w) (hn : n ∈ R.reps.fiber w) :
    R.rel w i n ↔ R.least w i = n := by rw [R.rel_iff_least_eq hi hn.1, R.least_eq_self hn]

theorem reps_eq_image (w : Ω) : R.reps.fiber w = R.least w '' R.active w :=
  Subset.antisymm (fun i hi => ⟨i, hi.1, R.least_eq_self hi⟩) (image_subset_iff.mpr (fun _ => R.least_mem))

/-- Usual quotient of the *active* labels, not of all naturals with dummy singleton classes. -/
def activeSetoid (w : Ω) : Setoid (R.active w) where
  r i j := R.rel w i.val j.val
  iseqv := ⟨fun i => i.property, R.symm, R.trans⟩

/-- Canonical bijection allowing a component count proved using a quotient to feed the sampler. -/
noncomputable def componentEquiv (w : Ω) : Quotient (R.activeSetoid w) ≃ R.reps.fiber w where
  toFun := Quotient.lift (fun i : R.active w => ⟨R.least w i, R.least_mem i.property⟩)
    (fun _ _ h => Subtype.ext (R.least_eq_of_rel h))
  invFun n := Quotient.mk _ ⟨n.val, n.property.1⟩
  left_inv := fun q => Quotient.inductionOn q (fun i => Quotient.sound (R.symm (R.rel_least i.property)))
  right_inv := fun n => Subtype.ext (R.least_eq_self n.property)

theorem ncard_reps_eq_card_components (w : Ω) :
    (R.reps.fiber w).ncard = Nat.card (Quotient (R.activeSetoid w)) :=
  Nat.card_congr (R.componentEquiv w).symm

theorem good_iff_components (w : Ω) : R.reps.Good w ↔
    Finite (Quotient (R.activeSetoid w)) ∧ Nonempty (Quotient (R.activeSetoid w)) := by
  let e := R.componentEquiv w
  constructor
  · rintro ⟨h, hn⟩
    let := h.to_subtype
    exact ⟨Finite.of_equiv _ e.symm, e.nonempty_congr.mpr hn.to_subtype⟩
  · rintro ⟨h, hn⟩
    exact ⟨@Finite.of_equiv _ _ h e, nonempty_subtype.mp (e.nonempty_congr.mp hn)⟩

/-- Pointwise transport. Only the active fibers must be bijected; labels off them do not matter. -/
structure Transport (S : RelField Ξ) (w : Ω) (v : Ξ) (f : ℕ → ℕ) : Prop where
  bij : BijOn f (R.active w) (S.active v)
  rel_iff : ∀ {i j}, i ∈ R.active w → j ∈ R.active w → (S.rel v (f i) (f j) ↔ R.rel w i j)

namespace Transport

variable {R} {S : RelField Ξ} {w : Ω} {v : Ξ} {f : ℕ → ℕ}

/-- Convenient constructor for bona fide relabelings of all of `ℕ`. -/
theorem of_equiv (e : ℕ ≃ ℕ) (h : ∀ i j, S.rel v (e i) (e j) ↔ R.rel w i j) :
    R.Transport S w v e := by
  refine ⟨⟨fun i hi => (h i i).2 hi, e.injective.injOn, ?_⟩, fun _ _ => h _ _⟩
  intro j hj
  obtain ⟨i, rfl⟩ := e.surjective j
  exact ⟨i, (h i i).1 hj, rfl⟩

theorem bijOn_reps (h : R.Transport S w v f) :
    BijOn (fun i => S.least v (f i)) (R.reps.fiber w) (S.reps.fiber v) := by
  refine ⟨fun _ hi => S.least_mem (h.bij.mapsTo hi.1), ?_, ?_⟩
  · intro i hi j hj hij
    have hij' := (h.rel_iff hi.1 hj.1).1 <|
      (S.rel_iff_least_eq (h.bij.mapsTo hi.1) (h.bij.mapsTo hj.1)).2 hij
    simpa only [R.least_eq_self hi, R.least_eq_self hj] using R.least_eq_of_rel hij'
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := h.bij.surjOn hj.1
    refine ⟨R.least w i, R.least_mem hi, ?_⟩
    exact (S.least_eq_of_rel ((h.rel_iff (R.least_mem hi).1 hi).2 (R.symm (R.rel_least hi)))).trans
      (S.least_eq_self hj)

theorem good_iff (h : R.Transport S w v f) : R.reps.Good w ↔ S.reps.Good v := by
  have b := h.bijOn_reps
  exact and_congr b.finite_iff_finite (by rw [← b.image_eq, Set.image_nonempty])

/-- Equivariance of actual membership in the selected component. -/
theorem retained_iff (h : R.Transport S w v f) {i n : ℕ} (hi : i ∈ R.active w)
    (hn : n ∈ R.reps.fiber w) : S.rel v (f i) (S.least v (f n)) ↔ R.rel w i n := by
  have hr := S.rel_least (h.bij.mapsTo hn.1)
  exact ⟨fun hij => (h.rel_iff hi hn.1).1 (S.trans hij (S.symm hr)),
    fun hij => S.trans ((h.rel_iff hi hn.1).2 hij) hr⟩

end Transport

variable (S : RelField Ξ)

/-- Product-coordinate push: **recompute the minimum** in the target field. -/
noncomputable def push {X : Type*} (T : X → Ξ) (f : X → ℕ → ℕ) (z : X × ℕ) : Ξ × ℕ :=
  (T z.1, S.least (T z.1) (f z.1 z.2))

theorem measurable_push {T : Ω → Ξ} (hT : Measurable T) {f : Ω → ℕ → ℕ} (hf : ∀ i, Measurable (f · i)) :
    Measurable (S.push T f) :=
  (hT.comp measurable_fst).prodMk <| S.measurable_least_pair.comp <|
    (hT.comp measurable_fst).prodMk (measurable_from_prod_countable_left hf)

theorem measurePreserving_push {μ : Measure Ω} {ν : Measure Ξ} [SFinite μ] [SFinite ν]
    {T : Ω → Ξ} (hT : MeasurePreserving T μ ν) {f : Ω → ℕ → ℕ} (hf : ∀ i, Measurable (f · i))
    (hg : ∀ᵐ w ∂μ, R.reps.Good w) (ht : ∀ᵐ w ∂μ, R.Transport S w (T w) (f w)) :
    MeasurePreserving (S.push T f) (R.reps.law μ) (S.reps.law ν) :=
  R.reps.measurePreserving_lift S.reps hT (f := fun w i => S.least (T w) (f w i))
    (fun i => S.measurable_least_pair.comp (hT.measurable.prodMk (hf i))) hg
    (ht.mono fun _ h => h.bijOn_reps)

/-- Exact representative space; standard Borel whenever the base is. -/
abbrev Selected := R.reps.graph

instance [StandardBorelSpace Ω] : StandardBorelSpace R.Selected := R.reps.measurableSet_graph.standardBorel

/-- Read out the selected component as a measurable set-valued mark. -/
def component (p : R.Selected) : Set ℕ := {i | R.rel p.val.1 i p.val.2}

theorem measurable_component : Measurable R.component := measurable_set_iff.mpr fun _ =>
  R.measurable_rel_eval (measurable_fst.comp measurable_subtype_coe) measurable_const
    (measurable_snd.comp measurable_subtype_coe)

theorem rep_mem_component (p : R.Selected) : p.val.2 ∈ R.component p := p.property.1

theorem component_subset_active (p : R.Selected) : R.component p ⊆ R.active p.val.1 :=
  fun _ h => R.active_left h

theorem rel_of_mem_component {p : R.Selected} {i j : ℕ} (hi : i ∈ R.component p) (hj : j ∈ R.component p) :
    R.rel p.val.1 i j := R.trans hi (R.symm hj)

noncomputable def onSelected {T : Ω → Ξ} {f : Ω → ℕ → ℕ}
    (ht : ∀ w, R.Transport S w (T w) (f w)) (z : R.Selected) : S.Selected :=
  ⟨S.push T f z.val, (ht z.val.1).bijOn_reps.mapsTo z.property⟩

/-- The *whole selected class*, not just its encoded minimum, is transported exactly. -/
theorem image_component {T : Ω → Ξ} {f : Ω → ℕ → ℕ} (ht : ∀ w, R.Transport S w (T w) (f w))
    (p : R.Selected) : f p.val.1 '' R.component p = S.component (R.onSelected S ht p) := by
  let h := ht p.val.1
  apply Subset.antisymm
  · rintro _ ⟨i, hi, rfl⟩
    exact (h.retained_iff (R.component_subset_active p hi) p.property).2 hi
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := h.bij.surjOn (S.active_left hj)
    exact ⟨i, (h.retained_iff hi p.property).1 hj, rfl⟩

theorem measurable_onSelected {T : Ω → Ξ} (hT : Measurable T) {f : Ω → ℕ → ℕ}
    (hf : ∀ i, Measurable (f · i)) (ht : ∀ w, R.Transport S w (T w) (f w)) :
    Measurable (R.onSelected S ht) := ((S.measurable_push hT hf).comp measurable_subtype_coe).subtype_mk

theorem measurePreserving_onSelected {μ : Measure Ω} {ν : Measure Ξ} [SFinite μ] [SFinite ν]
    {T : Ω → Ξ} (hT : MeasurePreserving T μ ν) {f : Ω → ℕ → ℕ} (hf : ∀ i, Measurable (f · i))
    (hg : ∀ᵐ w ∂μ, R.reps.Good w) (ht : ∀ w, R.Transport S w (T w) (f w)) :
    MeasurePreserving (R.onSelected S ht) (R.reps.carrierLaw μ) (S.reps.carrierLaw ν) := by
  have hg' : ∀ᵐ w ∂ν, S.reps.Good w := by
    rw [← hT.map_eq, ae_map_iff hT.measurable.aemeasurable S.reps.measurableSet_good]
    exact hg.mono fun w hw => (ht w).good_iff.mp hw
  exact R.reps.measurePreserving_subtypeLift S.reps (R.measurePreserving_push S hT hf hg (ae_of_all μ ht))
    hg hg' (fun z hz => (ht z.1).bijOn_reps.mapsTo hz)

end RelField
end Erdos101.ComponentSelection
