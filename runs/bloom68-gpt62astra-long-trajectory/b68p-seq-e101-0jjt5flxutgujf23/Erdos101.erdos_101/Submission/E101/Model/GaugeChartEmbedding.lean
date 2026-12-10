import Submission.E101.Model.Probe
import Submission.E101.Topology.RadialSubspace

/-! # A Borel field of injective linear maps on the radial compacta

Use the induced norm on the varying range for the algebra, but express the
map by an ambient formula for measurability. The inverse is extended only
as a Borel function, not as a continuous map on arbitrary ambient rays.
-/
namespace E101.Model
open E101.Radial MeasureTheory Function Set
noncomputable section
variable {Ω V W : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]

structure LinearChart (Ω V W : Type*) [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] where
  map : Ω → V →ₗ[ℝ] W
  inj : ∀ z, Injective (map z)
  meas : ∀ v, Measurable fun z => map z v

/-- Merely Borel outside the image; a genuine left inverse on each fiber. -/
def inverseField {I O : Type*} (f : Ω → I → O) (d : I) (z : Ω) (y : O) : I :=
  extend (fun p : Ω × I => (p.1,f p.1 p.2)) Prod.snd (fun _ => d) (z,y)

omit [MeasurableSpace Ω] in
private theorem injective_graph {I O : Type*} {f : Ω → I → O} (hf : ∀ z, Injective (f z)) :
    Injective (fun p : Ω × I => (p.1,f p.1 p.2)) := by
  rintro ⟨z,x⟩ ⟨z',x'⟩ h; obtain rfl : z = z' := congrArg Prod.fst h
  exact Prod.ext rfl (hf _ (congrArg Prod.snd h))

omit [MeasurableSpace Ω] in
theorem inverseField_left {I O : Type*} (f : Ω → I → O) (hf : ∀ z, Injective (f z)) (d : I) (z : Ω) :
    LeftInverse (inverseField f d z) (f z) := fun x => (injective_graph hf).extend_apply _ _ (z,x)

theorem measurable_inverseField [StandardBorelSpace Ω] {I O : Type*} [MeasurableSpace I] [StandardBorelSpace I]
    [MeasurableSpace O] [StandardBorelSpace O] {f : Ω → I → O} (hm : Measurable (uncurry f))
    (hf : ∀ z, Injective (f z)) (d : I) : Measurable (uncurry (inverseField f d)) :=
  ((measurable_fst.prodMk hm).measurableEmbedding (injective_graph hf)).measurable_extend measurable_snd measurable_const

namespace LinearChart
variable (J : LinearChart Ω V W) [FiniteDimensional ℝ V]

/-- Compactify by changing coordinates onto the range, then including that range isometrically. -/
def radial (z : Ω) : C(Fiber V,Fiber W) :=
  (subFiber (LinearMap.range (J.map z))).comp (transport (.ofInjective (J.map z) (J.inj z)))

theorem radial_injective (z : Ω) : Injective (J.radial z) := by
  let e := LinearEquiv.ofInjective (J.map z) (J.inj z)
  change Injective ((subFiber (LinearMap.range (J.map z))) ∘ (transportEquiv e))
  exact (isometry_subFiber _).injective.comp (transportEquiv e).injective

@[simp] theorem radial_val (z : Ω) (x : Fiber V) :
    (J.radial z x).val = (height x + ‖J.map z x.val‖)⁻¹ • J.map z x.val := rfl

omit [FiniteDimensional ℝ V] in
theorem pos (z : Ω) (x : Fiber V) : 0 < height x + ‖J.map z x.val‖ :=
  denom_pos (.ofInjective (J.map z) (J.inj z)) x

@[simp] theorem radial_finite (z : Ω) (v : V) : J.radial z (finite v) = finite (J.map z v) := by
  simp [radial,subFiber_finite]

theorem radial_range (z : Ω) : range (J.radial z) = {x : Fiber W | x.val ∈ LinearMap.range (J.map z)} := by
  change range ((subFiber _) ∘ (transportEquiv (.ofInjective (J.map z) (J.inj z)))) = _
  rw [(transportEquiv (.ofInjective (J.map z) (J.inj z))).surjective.range_comp,range_subFiber]

theorem radial_closed [FiniteDimensional ℝ W] (z : Ω) :
    closure (finite '' (LinearMap.range (J.map z) : Set W)) = range (J.radial z) := by
  rw [closure_finite_subspace,range_subFiber,radial_range]

theorem radial_height (z : Ω) (x : Fiber V) :
    height (J.radial z x) = (height x + ‖J.map z x.val‖)⁻¹ * height x := by
  let d := height x + ‖J.map z x.val‖
  have hp : 0 < d := J.pos z x
  change 1 - ‖d⁻¹ • J.map z x.val‖ = d⁻¹ * height x
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
  field_simp [hp.ne']; dsimp [d]; ring

theorem radial_reads (z : Ω) (x : Fiber V) (L : W →ₗ[ℝ] ℝ) (y : Fiber ℝ) :
    Reads L (J.radial z x) y ↔ Reads (L.comp (J.map z)) x y := by
  simp only [Reads,radial_val,radial_height,map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr (J.pos z x)),
    LinearMap.comp_apply,← mul_add,mul_assoc,mul_right_inj' (inv_pos.mpr (J.pos z x)).ne']

variable [BorelSpace W] [FiniteDimensional ℝ W]

theorem measurable_radial (c : Fiber V) : Measurable fun z => J.radial z c :=
  ((measurable_const.add (J.meas c.val).norm).inv.smul (J.meas c.val)).subtype_mk

variable [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ W] in
theorem measurable_map : Measurable (uncurry (fun z v => J.map z v)) :=
  (measurable_uncurry_of_continuous_of_measurable (fun z => (J.map z).continuous_of_finiteDimensional) J.meas).comp measurable_swap

theorem measurable_put : Measurable (uncurry (fun z x => J.radial z x)) :=
  (E101.Stationary.measurable_skewMap (b := id (α := Ω)) measurable_id J.measurable_radial).snd

/-- Total Borel inverse for uncompactified coefficients. -/
def take := inverseField (fun z v => J.map z v) 0

omit [FiniteDimensional ℝ V] [BorelSpace W] [FiniteDimensional ℝ W] [MeasurableSpace V] [BorelSpace V] in
theorem take_left (z : Ω) : LeftInverse (J.take z) (J.map z) := inverseField_left _ J.inj 0 z

theorem measurable_take [StandardBorelSpace Ω] : Measurable (uncurry J.take) :=
  measurable_inverseField J.measurable_map J.inj _

/-- The same construction on the compactified chart. -/
def radialTake := inverseField (fun z x => J.radial z x) (finite 0)

omit [BorelSpace W] [FiniteDimensional ℝ W] [MeasurableSpace V] [BorelSpace V] in
theorem radialTake_left (z : Ω) : LeftInverse (J.radialTake z) (J.radial z) := inverseField_left _ J.radial_injective _ z

theorem measurable_radialTake [StandardBorelSpace Ω] : Measurable (uncurry J.radialTake) :=
  measurable_inverseField J.measurable_put J.radial_injective _

/-- Borel graph of the closed fiber locus, including on totalized exceptional base points. -/
theorem measurableSet_radialGraph [StandardBorelSpace Ω] :
    MeasurableSet {p : Ω × Fiber W | p.2 ∈ range (J.radial p.1)} := by
  have emb := (measurable_fst.prodMk J.measurable_put).measurableEmbedding (injective_graph J.radial_injective)
  have H : range (fun p : Ω × Fiber V => (p.1,J.radial p.1 p.2)) = {p : Ω × Fiber W | p.2 ∈ range (J.radial p.1)} := by
    ext ⟨z,w⟩; constructor
    · rintro ⟨⟨u,v⟩,h⟩; obtain rfl : u = z := congrArg Prod.fst h; exact ⟨v,congrArg Prod.snd h⟩
    · rintro ⟨v,hv⟩; exact ⟨(z,v),Prod.ext rfl hv⟩
  exact H ▸ emb.measurableSet_range

end LinearChart
end
end E101.Model
