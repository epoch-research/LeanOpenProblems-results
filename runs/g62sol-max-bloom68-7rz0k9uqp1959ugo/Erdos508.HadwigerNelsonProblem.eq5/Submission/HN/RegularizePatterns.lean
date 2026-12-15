import Submission.HN.RegularizeLift

/-!
# Closed lists in the invariant pattern lift

The proper-pattern space has the product topology of discrete labels, regardless
of the topology (if any) on the sites. The closed list constraint on a pair
`(pattern, frame)` is therefore closed in the product. The orbit-closure lift
retains every list simultaneously.
-/

namespace HN.Regularize

open Set Function Topology MeasureTheory TopologicalSpace

variable {A I : Type*}

/-- The compact-pattern model uses just the properness constraints on the sites. -/
def ProperPattern (E : A → A → Prop) (I : Type*) : Type _ :=
  {c : A → I // ∀ x y, E x y → c x ≠ c y}

namespace ProperPattern

variable {E : A → A → Prop}

/-- Evaluate a pattern at one site. -/
def label (c : ProperPattern E I) (a : A) : I := c.1 a

/-- Every pattern satisfies all edges in its defining relation. -/
theorem proper (c : ProperPattern E I) {x y} (h : E x y) : c.label x ≠ c.label y := c.2 x y h

@[ext] theorem ext {c d : ProperPattern E I} (h : ∀ a, c.label a = d.label a) : c = d :=
  Subtype.ext (funext h)

variable [TopologicalSpace I]

instance : TopologicalSpace (ProperPattern E I) :=
  inferInstanceAs (TopologicalSpace {c : A → I // ∀ x y, E x y → c x ≠ c y})

instance : MeasurableSpace (ProperPattern E I) := borel _
instance : BorelSpace (ProperPattern E I) := ⟨rfl⟩

instance [T2Space I] : T2Space (ProperPattern E I) :=
  inferInstanceAs (T2Space {c : A → I // ∀ x y, E x y → c x ≠ c y})

@[fun_prop] theorem continuous_label (a : A) : Continuous (fun c : ProperPattern E I => c.label a) :=
  (continuous_apply a).comp continuous_subtype_val

/-- Properness is closed because each forbidden monochromatic edge is an open cylinder. -/
theorem isClosed_proper [DiscreteTopology I] : IsClosed {c : A → I | ∀ x y, E x y → c x ≠ c y} := by
  rw [show {c : A → I | ∀ x y, E x y → c x ≠ c y} =
      ⋂ x, ⋂ y, ⋂ (_ : E x y), {c : A → I | c x ≠ c y} from by ext; simp]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => ?_
  change IsClosed ((fun c : A → I => (c x, c y)) ⁻¹' {v : I × I | v.1 ≠ v.2})
  exact (isClosed_discrete {v : I × I | v.1 ≠ v.2}).preimage
      ((continuous_apply x).prodMk (continuous_apply y))

instance [DiscreteTopology I] [CompactSpace I] : CompactSpace (ProperPattern E I) :=
  isCompact_iff_compactSpace.mp (isClosed_proper (E := E) (I := I)).isCompact

section Action

variable {Γ : Type*} [Group Γ] [MulAction Γ A]
variable (hE : ∀ (g : Γ) x y, E x y → E (g • x) (g • y))

private def act (g : Γ) (c : ProperPattern E I) : ProperPattern E I :=
  ⟨fun a => c.label (g⁻¹ • a), fun x y h => c.proper (hE g⁻¹ x y h)⟩

omit [TopologicalSpace I] in
@[simp] private theorem label_act (g : Γ) (c : ProperPattern E I) (a : A) :
    (act hE g c).label a = c.label (g⁻¹ • a) := rfl

@[fun_prop] private theorem continuous_act (g : Γ) : Continuous (act hE g :
    ProperPattern E I → ProperPattern E I) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun a => continuous_label (g⁻¹ • a)

/-- Left action by precomposing with the inverse. The resulting diagonal right
frame shift precomposes with the actual site motion. -/
def action : Γ →* (ProperPattern E I ≃ₜ ProperPattern E I) where
  toFun g :=
    { toFun := act hE g
      invFun := act hE g⁻¹
      left_inv c := by ext a; simp [← mul_smul]
      right_inv c := by ext a; simp [← mul_smul]
      continuous_toFun := continuous_act hE g
      continuous_invFun := continuous_act hE g⁻¹ }
  map_one' := by ext c a; simp
  map_mul' g h := by ext c a; simp [mul_inv_rev, mul_smul, Homeomorph.mul_apply]

@[simp] theorem label_action (g : Γ) (c : ProperPattern E I) (a : A) :
    (action hE g c).label a = c.label (g⁻¹ • a) := rfl

end Action

end ProperPattern

section Lists

variable {E : A → A → Prop} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
variable [TopologicalSpace I] [DiscreteTopology I]

/-- A variable frame must take each pattern site to the closed list of its label. -/
def Allowed (loc : Y → A → Z) (F : I → Set Z) : Set (ProperPattern E I × Y) :=
  {z | ∀ a, loc z.2 a ∈ F (z.1.label a)}

theorem isClosed_allowed (loc : Y → A → Z) (hcont : ∀ a, Continuous (fun g => loc g a))
    (F : I → Set Z) (hF : ∀ i, IsClosed (F i)) : IsClosed (Allowed (E := E) loc F) := by
  have h : Allowed (E := E) loc F = ⋂ a, ⋂ i : I,
      ((fun z : ProperPattern E I × Y => z.1.label a) ⁻¹' ({i} : Set I)ᶜ ∪
       (fun z : ProperPattern E I × Y => loc z.2 a) ⁻¹' F i) := by
    ext z
    simp only [Allowed, mem_ofPred_eq, mem_iInter, mem_preimage, mem_union, mem_compl_iff,
      mem_singleton_iff, or_iff_not_imp_left, not_not]
    exact ⟨fun hz a i hi => hi ▸ hz a, fun hz a => hz a _ rfl⟩
  rw [h]
  exact isClosed_iInter fun a => isClosed_iInter fun i =>
    ((isClosed_discrete ({i} : Set I)ᶜ).preimage ((ProperPattern.continuous_label a).comp continuous_fst)).union
      ((hF i).preimage ((hcont a).comp continuous_snd))

variable {Γ : Type*} [Group Γ] [MulAction Γ A] [CompactSpace I]
variable [Group Y] [IsTopologicalGroup Y] [T2Space Y] [LocallyCompactSpace Y]
variable [SecondCountableTopology Y] [PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Closed-list specialization of the invariant lift. The original palette `c`
need not be measurable in any topology on the sites. -/
theorem exists_closedListLift (ι : Γ →* Y) (hd : DenseRange ι)
    (hE : ∀ (g : Γ) x y, E x y → E (g • x) (g • y))
    (m : Measure Y) [m.Regular] [m.IsMulRightInvariant] (M : RightMean Γ)
    (loc : Y → A → Z) (hcont : ∀ a, Continuous (fun g => loc g a)) (base : A → Z)
    (hbase : ∀ g a, loc (ι g) a = base (g • a))
    (F : I → Set Z) (hF : ∀ i, IsClosed (F i)) (c : ProperPattern E I)
    (hc : ∀ a, base a ∈ F (c.label a)) :
    ∃ L : InvariantLift (ProperPattern.action hE) ι c m,
      ∀ᵐ z ∂L.measure, z ∈ Allowed loc F := by
  obtain ⟨L⟩ := exists_invariantLift (ProperPattern.action hE) ι hd c m M
  refine ⟨L, L.ae_closed (isClosed_allowed loc hcont F hF) fun g a => ?_⟩
  change loc (orbitGraph (ProperPattern.action hE) ι c g).2 a ∈
    F ((orbitGraph (ProperPattern.action hE) ι c g).1.label a)
  simpa only [orbitGraph, frameShift_apply, ProperPattern.label_action, inv_inv, one_mul, hbase]
    using hc (g • a)

end Lists

end HN.Regularize
