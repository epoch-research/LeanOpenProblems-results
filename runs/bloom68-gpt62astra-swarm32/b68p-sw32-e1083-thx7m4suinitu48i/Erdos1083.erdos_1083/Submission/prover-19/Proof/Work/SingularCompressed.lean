import Submission.Proof.Work.ConeAxes
import Submission.Proof.Work.RadicalWitness

/-! # An optimal-dimensional chart for the arbitrary-signature radical case

A red covector is `(φ,s,-t)`, tested on the null vectors `(a,u,v)` with `‖u‖=‖v‖`.
The ambient positive and negative spaces have a common-dimensional part `C`, and arbitrary
nonzero residual spaces `P` and `N`. Compressing the two residual directions to unit axes
makes both definite spaces the same `(dim C+1)`-space. A single rank-one chart works there.
Every parameter names a true totally-null subspace in the *original* quadratic space;
its projective null points and annihilators are the possible blue and red labels.
-/
noncomputable section
namespace Erdos1083.SingularCompressed
open Submodule ConeAxes

structure Red (K U V : Type*) [AddCommGroup K] [Module ℝ K] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] where
  φ : Module.Dual ℝ K
  s : Module.Dual ℝ U
  t : Module.Dual ℝ V

structure Blue (K U V : Type*) where
  a : K
  u : U
  v : V

section RedBlue
variable {K U V : Type*} [AddCommGroup K] [Module ℝ K] [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V]

def Red.toDual (x : Red K U V) : Module.Dual ℝ (K × U × V) :=
  x.φ.comp (.fst ..) + x.s.comp ((LinearMap.fst ℝ U V).comp (.snd ..)) -
    x.t.comp ((LinearMap.snd ℝ U V).comp (.snd ..))

def Incident (x : Red K U V) (y : Blue K U V) : Prop := x.φ y.a + x.s y.u - x.t y.v = 0

@[simp] theorem Red.toDual_apply (x : Red K U V) (k : K) (u : U) (v : V) :
    x.toDual (k,u,v) = x.φ k + x.s u - x.t v := rfl

end RedBlue

variable {K C P N : Type*} [AddCommGroup K] [Module ℝ K]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup N] [NormedSpace ℝ N]

abbrev UnitAxis (P : Type*) [Norm P] := {v : P // ‖v‖ = 1}

structure Chart (K C P N : Type*) [AddCommGroup K] [Module ℝ K]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [Norm P] [Norm N] where
  pos : UnitAxis P
  neg : UnitAxis N
  z : RadicalWitness.Witness K (SmallSpace C)

def narrow (x : Red K (BigSpace C P) (BigSpace C N)) (s : UnitAxis P) (t : UnitAxis N) :
    RadicalWitness.Red K (SmallSpace C) :=
  ⟨x.φ, x.s.comp (axis C s.val s.property).toLinearMap, x.t.comp (axis C t.val t.property).toLinearMap⟩

def project (y : Blue K (BigSpace C P) (BigSpace C N)) : RadicalWitness.Blue K (SmallSpace C) :=
  ⟨y.a, compress y.u, compress y.v⟩

variable (T : SmallSpace C ≃ₗᵢ[ℝ] SmallSpace C) (L : SmallSpace C →ₗ[ℝ] K)
  (ν : Module.Dual ℝ (SmallSpace C)) (lam : Module.Dual ℝ K)

def redSet (x : Red K (BigSpace C P) (BigSpace C N)) : Set (Chart K C P N) :=
  {w | w.z ∈ RadicalWitness.redSet ν lam (RadicalWitness.transportRed T L (narrow x w.pos w.neg))}

def blueSet (y : Blue K (BigSpace C P) (BigSpace C N)) : Set (Chart K C P N) :=
  {w | axis C w.pos.val w.pos.property (compress y.u) = y.u ∧
       axis C w.neg.val w.neg.property (compress y.v) = y.v ∧
       w.z ∈ RadicalWitness.blueSet ν lam (RadicalWitness.transportBlue T L (project y))}

theorem narrow_incident_iff (x : Red K (BigSpace C P) (BigSpace C N))
    (y : Blue K (BigSpace C P) (BigSpace C N)) (s : UnitAxis P) (t : UnitAxis N)
    (hu : axis C s.val s.property (compress y.u) = y.u) (hv : axis C t.val t.property (compress y.v) = y.v) :
    RadicalWitness.Incident (narrow x s t) (project y) ↔ Incident x y := by
  change _ + x.s (axis C s.val s.property (compress y.u)) - x.t (axis C t.val t.property (compress y.v)) = 0 ↔ _
  rw [hu,hv]; rfl

/-- The flag equation for any stipulated chart point. -/
theorem mem_inter_iff (x : Red K (BigSpace C P) (BigSpace C N)) (y : Blue K (BigSpace C P) (BigSpace C N))
    (huv : ‖y.u‖ = ‖y.v‖) (hν : ν (T (compress y.u) - compress y.v) ≠ 0)
    (hlam : lam (y.a + L (compress y.u)) ≠ 0) (hφ : x.φ (y.a + L (compress y.u)) ≠ 0)
    (w : Chart K C P N) :
    w ∈ redSet T L ν lam x ∩ blueSet T L ν lam y ↔
      axis C w.pos.val w.pos.property (compress y.u) = y.u ∧
      axis C w.neg.val w.neg.property (compress y.v) = y.v ∧
      w.z = RadicalWitness.canonical ν lam (RadicalWitness.transportRed T L (narrow x w.pos w.neg))
        (RadicalWitness.transportBlue T L (project y)) ∧ Incident x y := by
  let X := RadicalWitness.transportRed T L (narrow x w.pos w.neg)
  let Y := RadicalWitness.transportBlue T L (project y)
  have hn : ‖Y.u‖ = ‖Y.v‖ := by simpa [Y, RadicalWitness.transportBlue, project] using huv
  have hh := RadicalWitness.mem_inter_iff ν lam X Y hn hν hlam hφ w.z
  constructor
  · rintro ⟨hr,hu,hv,hb⟩
    obtain ⟨he,hi⟩ := hh.mp ⟨hr,hb⟩
    exact ⟨hu,hv,he,(narrow_incident_iff x y _ _ hu hv).mp ((RadicalWitness.incident_transport_iff ..).mp hi)⟩
  · rintro ⟨hu,hv,he,hi⟩
    obtain ⟨hr,hb⟩ := hh.mpr ⟨he,(RadicalWitness.incident_transport_iff ..).mpr
      ((narrow_incident_iff x y _ _ hu hv).mpr hi)⟩
    exact ⟨hr,hu,hv,hb⟩

/-- The simultaneous choice of chart constants. Note the positive/negative axes are themselves
parameters of the witness, not separate per-blue red labels. -/
theorem exists_finite_chart [Nontrivial P] [Nontrivial N] {I J : Type*} [Finite I] [Finite J] [Nonempty I]
    (hd : 2 ≤ Module.finrank ℝ (SmallSpace C)) (X : I → Red K (BigSpace C P) (BigSpace C N))
    (Y : J → Blue K (BigSpace C P) (BigSpace C N)) (hφ : ∀ i, (X i).φ ≠ 0)
    (hU : ∀ j, (Y j).u ≠ 0) (hUV : ∀ j, ‖(Y j).u‖ = ‖(Y j).v‖) :
    ∃ (T : SmallSpace C ≃ₗᵢ[ℝ] SmallSpace C) (L : SmallSpace C →ₗ[ℝ] K)
      (ν : Module.Dual ℝ (SmallSpace C)) (lam : Module.Dual ℝ K),
      (∀ j, ν (T (compress (Y j).u) - compress (Y j).v) ≠ 0) ∧
      (∀ j, lam ((Y j).a + L (compress (Y j).u)) ≠ 0) ∧
      ∀ i j, Incident (X i) (Y j) ↔
        (redSet T L ν lam (X i) ∩ blueSet T L ν lam (Y j)).Nonempty := by
  let u j := compress (Y j).u
  let v j := compress (Y j).v
  have hu j : u j ≠ 0 := fun he ↦ hU j ((compress_eq_zero_iff _).mp he)
  obtain ⟨T,hT⟩ := ConePreprocess.exists_isometry_forall_ne hd u v hu
  obtain ⟨L,hL,ha⟩ := ConePreprocess.exists_shear_and_shift_ne_zero (fun i ↦ (X i).φ)
    (fun j ↦ (Y j).a) u hφ hu
  obtain ⟨ν,hν⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (fun j ↦ T (u j) - v j)
    (fun j ↦ sub_ne_zero.mpr (hT j))
  obtain ⟨lam,hlam⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (fun j ↦ (Y j).a + L (u j)) ha
  refine ⟨T,L,ν,lam,hν,hlam,fun i j ↦ ?_⟩
  have h := mem_inter_iff T L ν lam (X i) (Y j) (hUV j) (hν j) (hlam j) (hL i j)
  constructor
  · intro hi
    let s := direction (Y j).u.snd
    let t := direction (Y j).v.snd
    let z := RadicalWitness.canonical ν lam (RadicalWitness.transportRed T L (narrow (X i) s t))
      (RadicalWitness.transportBlue T L (project (Y j)))
    let w : Chart K C P N := ⟨s,t,z⟩
    exact ⟨w,(h w).mpr ⟨axisAt_compress _, axisAt_compress _, rfl, hi⟩⟩
  · rintro ⟨w,hw⟩
    exact ((h w).mp hw).2.2.2

/-- Map out of the small space, undoing the shear into the radical. -/
def graphMap (w : Chart K C P N) : SmallSpace C →ₗ[ℝ] (K × BigSpace C P × BigSpace C N) :=
  let back := T.symm.toLinearEquiv.toLinearMap
  let r := (ℝ ∙ w.z.n)ᗮ.reflection.toLinearEquiv.toLinearMap
  (RadicalWitness.operator w.z - L.comp back).prod
    (((axis C w.pos.val w.pos.property).toLinearMap.comp back).prod
     ((axis C w.neg.val w.neg.property).toLinearMap.comp r))

theorem graphMap_apply (w : Chart K C P N) (e : SmallSpace C) :
    graphMap T L w e =
      (RadicalWitness.operator w.z e - L (T.symm e),
       axis C w.pos.val w.pos.property (T.symm e),
       axis C w.neg.val w.neg.property ((ℝ ∙ w.z.n)ᗮ.reflection e)) := rfl

def space (w : Chart K C P N) : Submodule ℝ (K × BigSpace C P × BigSpace C N) :=
  LinearMap.range (graphMap T L w)

/-- Complete isotropicity, independent of the labels or regularity of a section. -/
theorem null_of_mem_space {w : Chart K C P N} {v} (hv : v ∈ space T L w) :
    ‖v.2.1‖ = ‖v.2.2‖ := by
  obtain ⟨e,rfl⟩ := hv
  simp [graphMap_apply]

theorem graphMap_injective (w : Chart K C P N) : Function.Injective (graphMap T L w) := by
  intro e f he
  have hh := congrArg (fun u : K × BigSpace C P × BigSpace C N ↦ u.2.1) he
  exact T.symm.injective ((axis C w.pos.val w.pos.property).injective hh)

theorem finrank_space [FiniteDimensional ℝ C] (w : Chart K C P N) :
    Module.finrank ℝ (space T L w) = Module.finrank ℝ C + 1 :=
  (LinearMap.finrank_range_of_inj (graphMap_injective T L w)).trans (finrank_small C)

theorem finrank_space_ann [FiniteDimensional ℝ C] [FiniteDimensional ℝ K] [FiniteDimensional ℝ P]
    [FiniteDimensional ℝ N] (w : Chart K C P N) :
    Module.finrank ℝ (space T L w).dualAnnihilator + 1 =
      Module.finrank ℝ K + Module.finrank ℝ C + Module.finrank ℝ P + Module.finrank ℝ N := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (space T L w)
  rw [finrank_space,Module.finrank_prod,Module.finrank_prod,finrank_big,finrank_big] at h
  omega

/-- The whole original covector annihilates the named plane. -/
theorem red_mem_ann (x : Red K (BigSpace C P) (BigSpace C N)) {w : Chart K C P N}
    (hw : w ∈ redSet T L ν lam x) : x.toDual ∈ (space T L w).dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨e,rfl⟩
  have h := RadicalWitness.comp_operator_on_red ν lam _ hw
  have he := LinearMap.congr_fun h e
  change x.φ (RadicalWitness.operator w.z e) =
    x.t (axis C w.neg.val w.neg.property ((ℝ ∙ w.z.n)ᗮ.reflection e)) -
    (x.s (axis C w.pos.val w.pos.property (T.symm e)) - x.φ (L (T.symm e))) at he
  rw [graphMap_apply, Red.toDual_apply, map_sub]
  linarith

/-- Every original blue null label incident with the witness belongs to the named plane. -/
theorem blue_mem_space (y : Blue K (BigSpace C P) (BigSpace C N)) (huv : ‖y.u‖ = ‖y.v‖)
    (hν : ν (T (compress y.u) - compress y.v) ≠ 0) (hlam : lam (y.a + L (compress y.u)) ≠ 0)
    {w : Chart K C P N} (hw : w ∈ blueSet T L ν lam y) :
    (y.a,y.u,y.v) ∈ space T L w := by
  obtain ⟨hup,hvp,hw'⟩ := hw
  let b := RadicalWitness.transportBlue T L (project y)
  have hn : ‖b.u‖ = ‖b.v‖ := by simpa [b, RadicalWitness.transportBlue, project] using huv
  have hr := RadicalWitness.reflection_on_blue ν lam b hn hν hw'
  have ho := (RadicalWitness.rank_one_on_blue ν lam b hlam hw').1
  change (ℝ ∙ w.z.n)ᗮ.reflection (T (compress y.u)) = compress y.v at hr
  change RadicalWitness.operator w.z (T (compress y.u)) = y.a + L (compress y.u) at ho
  exact ⟨T (compress y.u),by simp only [graphMap_apply,hr,ho,LinearIsometryEquiv.symm_apply_apply,
    add_sub_cancel_right,hup,hvp]⟩

/-- Dimension accounting: each axis consumes one less parameter than the dimension of its
ambient tail (the free part of its unit-sphere coordinates). -/
theorem layout_dimension [FiniteDimensional ℝ K] [FiniteDimensional ℝ C]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ N]
    [Nontrivial P] [Nontrivial N] (hn : ν ≠ 0) (hl : lam ≠ 0) :
    (Module.finrank ℝ P - 1) + (Module.finrank ℝ N - 1) + Module.finrank ℝ (RadicalWitness.Layout ν lam) + 2 =
      Module.finrank ℝ (K × BigSpace C P × BigSpace C N) := by
  have h := RadicalWitness.layout_finrank ν lam hn hl
  rw [ConeAxes.finrank_small] at h
  have hp : 0 < Module.finrank ℝ P := Module.finrank_pos
  have hN : 0 < Module.finrank ℝ N := Module.finrank_pos
  have hw : Module.finrank ℝ (K × BigSpace C P × BigSpace C N) =
      Module.finrank ℝ K + ((Module.finrank ℝ C + Module.finrank ℝ P) +
        (Module.finrank ℝ C + Module.finrank ℝ N)) := by
    simp only [Module.finrank_prod,finrank_big]
  rw [hw]
  omega

/-- A common chart of actual null subspaces in the original ambient space. -/
theorem exists_finite_subspaces [Nontrivial P] [Nontrivial N] {I J : Type*}
    [Finite I] [Finite J] [Nonempty I] [Nonempty J] (hd : 2 ≤ Module.finrank ℝ (SmallSpace C))
    (X : I → Red K (BigSpace C P) (BigSpace C N)) (Y : J → Blue K (BigSpace C P) (BigSpace C N))
    (hφ : ∀ i, (X i).φ ≠ 0) (hU : ∀ j, (Y j).u ≠ 0) (hUV : ∀ j, ‖(Y j).u‖ = ‖(Y j).v‖) :
    ∃ (T : SmallSpace C ≃ₗᵢ[ℝ] SmallSpace C) (L : SmallSpace C →ₗ[ℝ] K)
      (ν : Module.Dual ℝ (SmallSpace C)) (lam : Module.Dual ℝ K), ν ≠ 0 ∧ lam ≠ 0 ∧
      ∀ i j, Incident (X i) (Y j) ↔ ∃ w : Chart K C P N, (w.z.n,w.z.β) ∈ RadicalWitness.Base ν lam ∧
        (X i).toDual ∈ (space T L w).dualAnnihilator ∧ ((Y j).a,(Y j).u,(Y j).v) ∈ space T L w := by
  obtain ⟨T,L,ν,lam,hn,hl,hs⟩ := exists_finite_chart hd X Y hφ hU hUV
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine ⟨T,L,ν,lam,fun h ↦ hn j₀ (by simp [h]),fun h ↦ hl j₀ (by simp [h]),fun i j ↦ ?_⟩
  constructor
  · intro hi
    obtain ⟨w,hr,hb⟩ := (hs i j).mp hi
    exact ⟨w,hr.1,red_mem_ann T L ν lam _ hr,blue_mem_space T L ν lam _ (hUV j) (hn j) (hl j) hb⟩
  · rintro ⟨w,_,hr,hb⟩
    exact (Submodule.mem_dualAnnihilator _).mp hr _ hb

/-- Basis tests on the rank-a generator matrix express the whole red witness condition. -/
theorem ann_iff_basis {ι : Type*} (b : Module.Basis ι ℝ (SmallSpace C)) (w : Chart K C P N)
    (q : Module.Dual ℝ (K × BigSpace C P × BigSpace C N)) :
    q ∈ (space T L w).dualAnnihilator ↔ ∀ i, q (graphMap T L w (b i)) = 0 := by
  constructor
  · exact fun h i ↦ (Submodule.mem_dualAnnihilator _).mp h _ ⟨_,rfl⟩
  · intro h
    apply (Submodule.mem_dualAnnihilator _).mpr
    have he : q.comp (graphMap T L w) = 0 := b.ext fun i ↦ h i
    rintro _ ⟨e,rfl⟩
    exact LinearMap.congr_fun he e

open scoped RealInnerProductSpace in
/-- Pole-free coordinate expression for each normalized test-axis reflection. -/
theorem reflect_formula (n e : SmallSpace C) :
    (ℝ ∙ n)ᗮ.reflection e = e - (2 * ⟪n,e⟫ / ‖n‖^2) • n := by
  rw [reflection_orthogonal_apply, reflection_singleton_apply, neg_sub]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [two_nsmul, ← add_smul]
  congr 2
  ring

end Erdos1083.SingularCompressed
