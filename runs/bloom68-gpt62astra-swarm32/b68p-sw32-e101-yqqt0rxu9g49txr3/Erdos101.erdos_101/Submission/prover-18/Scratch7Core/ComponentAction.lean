import Submission.Scratch7Core.ConnectedSelection
import Mathlib.Algebra.Group.Action.TypeTags

/-!
# Genuine action on the representative graph

The ambient product push is enough for a.e. identities, but its identity shift
need not fix a nonrepresentative input. On `R.Selected`, `RelabelAction` gives
an exact action, with the cocycle and the identity proved pointwise. The base
and label cocycles need only be measurable for each fixed group element for
the individual pmp maps. Joint measurability can also be passed through. For
an additive base action of `Γ`, take `G := Multiplicative Γ`.
-/

open MeasureTheory Set

namespace Erdos101.ComponentSelection

variable {Ω G : Type*} [MeasurableSpace Ω] [Monoid G] [MulAction G Ω] {R : RelField Ω}

/-- A relabeling cocycle over a base action; its algebraic laws are needed only on active labels. -/
structure RelabelAction (R : RelField Ω) (G : Type*) [Monoid G] [MulAction G Ω] where
  label : G → Ω → ℕ → ℕ
  transport : ∀ g w, R.Transport R w (g • w) (label g w)
  label_one : ∀ w i, i ∈ R.active w → label 1 w i = i
  label_mul : ∀ g h w i, i ∈ R.active w → label (g * h) w i = label g (h • w) (label h w i)
  measurable_label : ∀ g i, Measurable (label g · i)

namespace RelabelAction

variable (A : RelabelAction R G)

noncomputable def act (g : G) : R.Selected → R.Selected := R.onSelected R (A.transport g)

@[simp] theorem act_base (g : G) (z : R.Selected) : (A.act g z).val.1 = g • z.val.1 := rfl

theorem act_rep (g : G) (z : R.Selected) :
    (A.act g z).val.2 = R.least (g • z.val.1) (A.label g z.val.1 z.val.2) := rfl

@[simp] theorem one_act (z : R.Selected) : A.act 1 z = z := by
  apply Subtype.ext
  apply Prod.ext
  · exact one_smul G _
  · rw [A.act_rep, one_smul, A.label_one _ _ z.property.1, R.least_eq_self z.property]

theorem mul_act (g h : G) (z : R.Selected) : A.act (g * h) z = A.act g (A.act h z) := by
  let w := z.val.1
  let i := z.val.2
  have hi : i ∈ R.active w := z.property.1
  have hj := (A.transport h w).bij.mapsTo hi
  apply Subtype.ext
  apply Prod.ext
  · exact mul_smul g h _
  · change R.least ((g * h) • w) (A.label (g * h) w i) =
      R.least (g • h • w) (A.label g (h • w) (R.least (h • w) (A.label h w i)))
    rw [mul_smul, A.label_mul _ _ _ _ hi]
    exact R.least_eq_of_rel (((A.transport g (h • w)).rel_iff hj (R.least_mem hj).1).2 (R.rel_least hj))

/-- Install locally with `letI := A.mulAction` when the `•` notation is wanted. -/
@[instance_reducible] noncomputable def mulAction : MulAction G R.Selected where
  smul := A.act
  one_smul := A.one_act
  mul_smul := A.mul_act

theorem measurable_act (g : G) (hg : Measurable (fun w : Ω => g • w)) : Measurable (A.act g) :=
  R.measurable_onSelected R hg (A.measurable_label g) (A.transport g)

theorem measurePreserving_act {μ : Measure Ω} [SFinite μ] (g : G)
    (hp : MeasurePreserving (fun w : Ω => g • w) μ μ) (hg : ∀ᵐ w ∂μ, R.reps.Good w) :
    MeasurePreserving (A.act g) (R.reps.carrierLaw μ) (R.reps.carrierLaw μ) :=
  R.measurePreserving_onSelected R hp (A.measurable_label g) hg (A.transport g)

/-- Joint Borel action when joint measurability of the input shifts and label maps is available. -/
theorem measurable_act_pair [MeasurableSpace G] (hb : Measurable (fun q : G × Ω => q.1 • q.2))
    (hl : ∀ i, Measurable (fun q : G × Ω => A.label q.1 q.2 i)) :
    Measurable (fun q : G × R.Selected => A.act q.1 q.2) := by
  have hq : Measurable (fun q : G × R.Selected => (q.1, q.2.val.1)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_subtype_coe).comp measurable_snd)
  have hi : Measurable (fun q : G × R.Selected => q.2.val.2) :=
    (measurable_snd.comp measurable_subtype_coe).comp measurable_snd
  have hl' := measurable_from_prod_countable_left (f := fun q : (G × Ω) × ℕ => A.label q.1.1 q.1.2 q.2) hl
  exact ((hb.comp hq).prodMk (R.measurable_least_pair.comp ((hb.comp hq).prodMk (hl'.comp (hq.prodMk hi))))).subtype_mk

end RelabelAction

section Group
variable {Γ : Type*} [Group Γ] [MulAction Γ Ω] (A : RelabelAction R Γ)

/-- Every group shift is a Borel equivalence of the actual selected sample space. -/
noncomputable def RelabelAction.equiv (h : ∀ g : Γ, Measurable (fun w : Ω => g • w)) (g : Γ) :
    R.Selected ≃ᵐ R.Selected where
  toFun := A.act g
  invFun := A.act g⁻¹
  left_inv := fun z => by rw [← A.mul_act, inv_mul_cancel, A.one_act]
  right_inv := fun z => by rw [← A.mul_act, mul_inv_cancel, A.one_act]
  measurable_toFun := A.measurable_act _ (h _)
  measurable_invFun := A.measurable_act _ (h _)

end Group
end Erdos101.ComponentSelection
