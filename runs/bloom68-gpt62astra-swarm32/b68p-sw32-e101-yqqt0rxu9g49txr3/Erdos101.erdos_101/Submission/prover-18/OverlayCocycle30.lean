import Submission.FixedCocycle27
import Submission.RayGeometry30

/-! # From real columns of an ordinary roster to the fixed-field overlay fields
-/

namespace Erdos101.OverlayCocycle30

open Function Set Submodule MeasureTheory Ordinary29
open E101RayGeometry30
open scoped MatrixGroups
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Site Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] (O : OrdinaryModel (Ω := Ω) lattice P)
variable {d : ℕ}

abbrev IncidentConnected {I J : Type*} (D : Sample I J) : Prop := ∃ e₀ : J, ∀ i,
  Relation.ReflTransGen (fun a b => ∃ e, a ∈ range (D.edge e) ∧ b ∈ range (D.edge e)) (D.edge e₀ 0) i

abbrev realCol (Q : Ω → Matrix (Fin d) ℕ ℝ) (x : Ω) (i : O.layout.line x) := (Q x).col i

structure RealGeometry (Q : Ω → Matrix (Fin d) ℕ ℝ) (x : Ω) : Prop where
  off : ∀ i, i ∉ O.layout.line x → (Q x).col i = 0
  spans : span ℝ (range (realCol O Q x)) = ⊤
  unit_row : ∃ ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ i, ℓ (realCol O Q x i) = 1
  inj : Injective (realCol O Q x)
  noFive : ∀ e : Fin 5 ↪ O.layout.line x, ¬ Collinear ℝ (range (realCol O Q x ∘ e))
  pencils : OnPencils (k := ℝ) (O.layout.sample x).edge (realCol O Q x)

structure FieldFinish {Q : Ω → Matrix (Fin d) ℕ ℝ} {K : IntermediateField ℚ ℝ}
    (D : FixedChart.Realization K P Q) (J : FixedCocycle.Cocycle O D) : Prop where
  hcol : ∀ i w, MeasurableSet {x | D.point x i = w}
  hmove : ∀ z g, MeasurableSet {x | J.pgl z x = g}
  mul : ∀ z h : Site, ∀ᵐ x ∂P, J.pgl (z+h) x = J.pgl z (h +ᵥ x) * J.pgl h x
  carries : ∀ z : Site, ∀ᵐ x ∂P, ∃ M : GL (Fin d) K, Matrix.ProjGenLinGroup.mk M = J.pgl z x ∧
    ∀ i ∈ O.layout.line x, ∃ s : Kˣ, D.point (z +ᵥ x) (O.lineMove.perm z x i) = (s:K) • (M • D.point x i)
  nz : ∀ᵐ x ∂P, ∀ i ∈ O.layout.line x, D.point x i ≠ 0
  distinct : ∀ᵐ x ∂P, InjOn (fun i => span K {D.point x i}) (O.layout.line x)
  spans : ∀ᵐ x ∂P, span K (D.point x '' O.layout.line x) = ⊤
  pencils : ∀ᵐ x ∂P, ∀ e ∈ O.layout.event x, ∀ j,
    D.point x (O.layout.edge x e j) ∈ span K {D.point x (O.layout.edge x e 0), D.point x (O.layout.edge x e 1)}
  cap : ∀ᵐ x ∂P, ∀ (F : Finset ℕ), ↑F ⊆ O.layout.line x → ∀ a b : Fin d → K,
    (∀ i ∈ F, D.point x i ∈ span K {a,b}) → F.card ≤ 4

theorem edge_injective (x : Ω) (e : O.layout.event x) : Injective ((O.layout.sample x).edge e) := by
  intro s t he
  exact (O.types x e e.2 s).symm.trans
    ((congrArg (O.layout.slot x) (congrArg Subtype.val he)).trans (O.types x e e.2 t))

variable {O} {Q : Ω → Matrix (Fin d) ℕ ℝ} {x : Ω}

theorem RealGeometry.toGeometry (g : RealGeometry O Q x) (conn : IncidentConnected (O.layout.sample x)) :
    FixedCocycle.Geometry O Q x := by
  obtain ⟨ℓ, hℓ⟩ := g.unit_row
  refine ⟨fun i => ⟨?_, g.off i⟩, g.spans, ?_⟩
  · intro hz hi
    have hu := hℓ ⟨i,hi⟩
    change ℓ ((Q x).col i) = 1 at hu
    rw [hz, map_zero] at hu
    exact zero_ne_one hu
  · obtain ⟨e₀,h⟩ := conn
    refine ⟨(O.layout.sample x).edge e₀ 0, fun i => ?_⟩
    apply Relation.reflTransGen_closed ?_ _ _ (h i)
    rintro _ _ ⟨e, ⟨s,rfl⟩, t,rfl⟩
    by_cases hst : s = t
    · subst t; rfl
    · exact .single (g.pencils.joined (edge_injective O x)
        (fun a b hab => unit_pair ℓ (hℓ a) (hℓ b) (g.inj.ne hab)) _ _ ⟨e,s,t,hst,rfl,rfl⟩)

variable {K : IntermediateField ℚ ℝ} (D : FixedChart.Realization K P Q)

def RealGeometry.chart (g : RealGeometry O Q x)
    (cmp : ∀ j i, (D.point x i j : ℝ) = D.scale x i * (D.frame x * Q x) j i) :
    Chart (L := ℝ) (realCol O Q x) (fun i : O.layout.line x => D.point x i) where
  ℓ := g.unit_row.choose
  unit := g.unit_row.choose_spec
  A := E101ChartCocycle30.lin (D.frame_unit x).unit
  c i := D.scale x i
  nz i := D.scale_ne x i
  eqn i := by
    funext j
    change (D.point x i j : ℝ) = D.scale x i * (((D.frame_unit x).unit.val * Q x) j i)
    rw [IsUnit.unit_spec, cmp]

theorem finish (J : FixedCocycle.Cocycle O D) (hrealgeom : ∀ᵐ x ∂P, RealGeometry O Q x) :
    FieldFinish O D J := by
  classical
  have charts : ∀ᵐ x ∂P, RealGeometry O Q x ∧
      Nonempty (Chart (L := ℝ) (realCol O Q x) (fun i : O.layout.line x => D.point x i)) := by
    filter_upwards [hrealgeom, D.compare] with x g cmp using ⟨g, ⟨g.chart D cmp⟩⟩
  constructor
  · intro i w
    rw [show {x | D.point x i = w} = ⋂ j, {x | D.point x i j = w j} by ext; simp [funext_iff]]
    exact MeasurableSet.iInter fun j => D.measurable_fiber i j (w j)
  · intro z g
    exact (measurable_const.prodMk measurable_id) (J.measurable_pgl (t := {g}) trivial)
  · intro z h
    exact Filter.Eventually.of_forall (J.add z h)
  · intro z
    filter_upwards [J.ae_pullback] with x hx
    refine ⟨J.lift z x, rfl, fun i _ => ?_⟩
    obtain ⟨b,hb,he⟩ := hx z (O.lineMove.perm z x i)
    refine ⟨Units.mk0 b hb, ?_⟩
    simpa only [Units.val_mk0, Equiv.symm_apply_apply, E101ChartCocycle30.lin_apply] using he
  · filter_upwards [charts] with x ⟨_,⟨v⟩⟩ i hi using v.nonzero ⟨i,hi⟩
  · filter_upwards [charts] with x ⟨g,⟨v⟩⟩ i hi j hj hij
    have he : (⟨i,hi⟩ : O.layout.line x) = ⟨j,hj⟩ :=
      v.distinct_rays g.inj (Projectivization.submodule_injective hij)
    exact congrArg Subtype.val he
  · filter_upwards [charts] with x ⟨g,⟨v⟩⟩
    rw [Set.image_eq_range]
    exact v.spans g.spans
  · filter_upwards [charts] with x ⟨g,⟨v⟩⟩ e he s
    have H := v.onPencils (edge_injective O x) g.inj g.pencils
    exact H.all_mem (edge_injective O x) (fun _ _ => v.independent g.inj) ⟨e,he⟩ (show (0:Fin 4) ≠ 1 by decide) s
  · filter_upwards [charts] with x ⟨g,⟨v⟩⟩ F hF a b hit
    by_contra! hbig
    obtain ⟨S,hSF,hs⟩ := F.exists_subset_card_eq (n := 5) hbig
    let u := (S.equivFinOfCardEq hs).symm
    let name : S ↪ O.layout.line x := ⟨fun i => ⟨i,hF (hSF i.property)⟩,
      fun _ _ h => Subtype.ext (congrArg (fun k : O.layout.line x => k.val) h)⟩
    exact v.no_five g.noFive a b (u.toEmbedding.trans name) (fun t => hit _ (hSF (u t).property))

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
/-- The ordinary group-ergodicity binder gives the countable-selector zero/one law
for precisely the same lattice action and the same measure. -/
theorem jointErgodic_of_ergodicVAdd (he : ErgodicVAdd Site Ω P) :
    FixedChart.JointErgodic P FixedCocycle.shift := fun _ hs hpre =>
  Filter.eventuallyConst_set.mp (he.aeconst_of_forall_preimage_vadd_ae_eq hs hpre)

theorem fixed_field (O : OrdinaryModel (Ω := Ω) lattice P) (Q : Ω → Matrix (Fin d) ℕ ℝ)
    (hκ : FixedChart.JointErgodic P FixedCocycle.shift)
    (hQ : ∀ j i, Measurable fun x => Q x j i)
    (hAEchartable : ∀ᵐ x ∂P, ∃ K : IntermediateField ℚ ℝ, NumberField K ∧ MeasChart.Chartable K (Q x))
    (hRayChange : FixedCocycle.RealChanges O Q)
    (hrealgeom : ∀ᵐ x ∂P, RealGeometry O Q x)
    (hconnected : ∀ᵐ x ∂P, IncidentConnected (O.layout.sample x)) :
    ∃ K : IntermediateField ℚ ℝ, NumberField K ∧ ∃ D : FixedChart.Realization K P Q,
      ∃ J : FixedCocycle.Cocycle O D, FieldFinish O D J := by
  have hg : ∀ᵐ x ∂P, FixedCocycle.Geometry O Q x := by
    filter_upwards [hrealgeom, hconnected] with x g hc using g.toGeometry hc
  obtain ⟨K,hK,D,⟨J⟩⟩ := FixedCocycle.exists_fixed_cocycle O hκ hQ hAEchartable hg hRayChange
  exact ⟨K,hK,D,J,finish D J hrealgeom⟩

end
end Erdos101.OverlayCocycle30
