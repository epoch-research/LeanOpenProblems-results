import Submission.Proof.PacketPlaneClassification
import Submission.Proof.PacketPlaneMarginals
import Submission.Proof.ThreeCarriersFields

/-! # Ordinary Cartesian input, algebraically closed complex constants
Only the two coordinates of an input point are measured. The basis indices
can be chosen independently for each role and may be empty. Countability of
the real coefficient field is not needed for this pointwise implication. -/
namespace Audit104.PacketPlane
noncomputable section
open IntermediateField RectangleIncidence ThreeCarriers Set
open scoped ComplexConjugate

abbrev atRole (x y : Fin 7 → ℂ) (c : ℂ) (a : Fin 3) (j : Fin 7) : ℂ := ![x j,y j,c] a
abbrev cart (z : ℂ) : Fin 2 → ℝ := ![z.re,z.im]
abbrev CartesianPlane (K : Type) [Field K] [Algebra K ℝ] (z : ℂ) := AlgebraicIndependent K (cart z)
abbrev CartesianConstant (K : Type) [Field K] [Algebra K ℝ] (z : ℂ) := ∀ q, IsAlgebraic K (cart z q)

structure CartesianBases (K : Type) [Field K] [Algebra K ℝ] (x y : Fin 7 → ℂ) (c : ℂ) where
  Index : Fin 3 → Type
  clocks : (a : Fin 3) → Index a → ℝ
  covers : ∀ a i q, cart (atRole x y c a i) q ∈ acl K (range (clocks a))
  pair : ∀ a b, a≠b → AlgebraicIndependent K (Sum.elim (clocks a) (clocks b))

variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
abbrev complexConstants (K : Type) [Field K] [Algebra K ℂ] : Subfield ℂ := (Const K).toSubfield

theorem iso_independent {z : ℂ} (hp : CartesianPlane K z) : AlgebraicIndependent (complexConstants K) ![z,conj z] := by
  let F := acl (Const K) (range ![z,conj z])
  have gen := cart_of_iso F (z := z) (subset_acl _ ⟨0,rfl⟩) (subset_acl _ ⟨1,rfl⟩)
  exact independent_of_acl (complex_ind hp) (by intro i; fin_cases i; exact gen.1; exact gen.2)

theorem cartesian_plane {P : IntermediateField (complexConstants K) ℂ} (a : Pin P)
    (hp : CartesianPlane K a.pt) : a.Plane := by
  have hi := iso_independent hp
  intro e; apply second_free hi; apply mem_acl.mp; rw [← a.dual]; exact unary_val.mpr e

/-- Reflection as well as transport: a dependent Cartesian pin may safely be
used as a curve (or constant) pin in the complexified field argument. -/
theorem cartesian_plane_iff {P : IntermediateField (complexConstants K) ℂ} (a : Pin P) :
    CartesianPlane K a.pt ↔ a.Plane := by
  refine ⟨cartesian_plane a,fun plane ↦ ?_⟩
  have : IsAlgClosed (complexConstants K) := (algebraicClosure.isAlgClosure K ℂ).isAlgClosed
  have hp := a.trans (a.nonconstant_of_plane (fun _ h ↦ const_conj h) plane)
  have both := (pair_indep hp (show Transcendental (complexConstants K)⟮a.p⟯ a.q from fun h ↦ plane (mem_acl.mpr h))).map' (f := P.val) P.val.injective
  let v := ![(a.pt.re:ℂ),(a.pt.im:ℂ)]
  let F := acl (Const K) (range v)
  have iso := iso_of_cart (z := a.pt) F (subset_acl _ ⟨0,rfl⟩) (subset_acl _ ⟨1,rfl⟩)
  have free : AlgebraicIndependent (Const K) v := independent_of_acl both (by
    intro i; fin_cases i; exact iso.1; change (a.q:ℂ)∈F; rw [a.dual]; exact iso.2)
  have he : realIncl K ∘ cart a.pt = v := funext fun i ↦ by fin_cases i <;> rfl
  exact AlgebraicIndependent.of_comp (realIncl K) (he ▸ free.restrictScalars (algebraMap K (Const K)).injective)

theorem cartesian_constant {z : ℂ} (hz : z∈complexConstants K) : CartesianConstant K z := by
  obtain ⟨a,b⟩ := const_cart hz; intro i; fin_cases i; exact a; exact b

theorem cartesian_constant_iff {z : ℂ} : CartesianConstant K z ↔ z∈complexConstants K := by
  refine ⟨fun h ↦ ?_,cartesian_constant⟩
  have old {v : ℝ} (a : IsAlgebraic K v) : (v:ℂ)∈Const K := mem_algebraicClosure_iff.mpr (a.algHom (realIncl K))
  exact (Complex.re_add_im z) ▸ (Const K).add_mem (old (h 0)) ((Const K).mul_mem (old (h 1)) const_I)

namespace CartesianBases
variable {x y : Fin 7 → ℂ} {c : ℂ} (B : CartesianBases K x y c)

abbrev cm (a : Fin 3) := realIncl K ∘ B.clocks a
abbrev field (a : Fin 3) := marginal (complexConstants K) (B.cm a)

theorem apart (a b : Fin 3) (ne : a≠b) : PairFree (B.field a) (B.field b) := by
  have : IsAlgClosed (complexConstants K) := (algebraicClosure.isAlgClosure K ℂ).isAlgClosed
  apply marginal_free
  have he : realIncl K ∘ Sum.elim (B.clocks b) (B.clocks a) = Sum.elim (B.cm b) (B.cm a) := funext fun i ↦ by cases i <;> rfl
  exact he ▸ (((B.pair b a ne.symm).map' (f := realIncl K) (realIncl K).injective).extendScalars (Const K))

def pin (a : Fin 3) (i : Fin 7) : Pin (B.field a) := by
  let z := atRole x y c a i
  have mem (q : Fin 2) : ((cart z q:ℝ):ℂ)∈B.field a := by
    have H := CarrierLift.map_acl (k := Const K) (realIncl K) (B.covers a i q)
    rwa [← range_comp] at H
  have vals := iso_of_cart (B.field a) (z := z) (mem 0) (mem 1)
  exact ⟨⟨z,vals.1⟩,⟨conj z,vals.2⟩,rfl⟩

@[simp] theorem pin_pt (a : Fin 3) (i : Fin 7) : (B.pin a i).pt = atRole x y c a i := rfl

def array {h : Fin 7 → ℂ} (ok : Proper x y c h) : Array (B.field 0) (B.field 1) (B.field 2) where
  a := B.pin 0
  b := B.pin 1
  c := B.pin 2 0
  h := h
  proper := ok
  xy := B.apart _ _ (by decide)
  xc := B.apart _ _ (by decide)
  yc := B.apart _ _ (by decide)

include B

/-- Physical endgame at any decoration rank. The constant displacement is
for one of the seven supplied sites, even when other input pins are fixed. -/
theorem plane_plane {h : Fin 7 → ℂ} (ok : Proper x y c h) {i : Fin 7}
    (xp : CartesianPlane K (x i)) (yp : CartesianPlane K (y i)) :
    ∃ j w, CartesianConstant K w ∧ h j=c+w := by
  let D := B.array ok
  have : IsAlgClosed (complexConstants K) := (algebraicClosure.isAlgClosure K ℂ).isAlgClosed
  have : IsAlgClosed (B.field 0) := marginal_closed _; have : IsAlgClosed (B.field 1) := marginal_closed _
  obtain ⟨j,hj⟩ := D.plane_plane (fun _ hz ↦ const_conj hz) const_I (cartesian_plane (D.a i) xp) (cartesian_plane (D.b i) yp)
  exact ⟨j,h j-c,cartesian_constant hj,by abel⟩

/-- Cartesian result over the real coefficient field. We distinguish a fixed
input point from a fixed scalar component. -/
theorem classify {h : Fin 7 → ℂ} (ok : Proper x y c h)
    (branch : CartesianPlane K c ∨ ∃ j, CartesianPlane K (x j) ∧ CartesianPlane K (y j)) :
    (∃ j, CartesianConstant K (x j) ∨ CartesianConstant K (y j)) ∨ ∃ j w, CartesianConstant K w ∧ h j=c+w := by
  let D := B.array ok
  have : IsAlgClosed (complexConstants K) := (algebraicClosure.isAlgClosure K ℂ).isAlgClosed
  have : IsAlgClosed (B.field 0) := marginal_closed _; have : IsAlgClosed (B.field 1) := marginal_closed _
  have hit : D.c.Plane ∨ ∃ j, (D.a j).Plane ∧ (D.b j).Plane := by
    rcases branch with h|⟨j,a,b⟩; exact .inl (cartesian_plane D.c h)
    exact .inr ⟨j,cartesian_plane (D.a j) a,cartesian_plane (D.b j) b⟩
  rcases D.classify (fun _ hz ↦ const_conj hz) const_I hit with ⟨j,hj⟩|⟨j,w,eq⟩
  · exact .inl ⟨j,hj.imp cartesian_constant cartesian_constant⟩
  · exact .inr ⟨j,w,cartesian_constant w.2,eq⟩

end CartesianBases
end
end Audit104.PacketPlane
