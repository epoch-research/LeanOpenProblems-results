import Submission.Proof.PacketPlanePhysical
import Submission.Proof.PacketPlaneCurve

/-! # Descending one common isotropic coordinate on every sheet
The other tested position need not have been declared plane. Nonconstancy
on every conditional fiber is derived using the real involution. -/
namespace Audit104.PacketPlane
noncomputable section
open ChordDivisor IntermediateField RectangleIncidence Set
open scoped ComplexConjugate
variable {k : Subfield ℂ} {P Q : IntermediateField k ℂ}

theorem conj_adjoin_public (stab : ∀ z∈k, conj z∈k) {s v : ℂ} (h : v∈k⟮s⟯) : conj v ∈ k⟮conj s⟯ := by
  induction h using IntermediateField.adjoin_induction with
  | mem x hx => rw [mem_singleton_iff.mp hx]; exact mem_adjoin_simple_self k (conj s)
  | algebraMap x => exact k⟮conj s⟯.algebraMap_mem (⟨_,stab _ x.2⟩ : k)
  | add x y _ _ x' y' => rw [map_add]; exact add_mem x' y'
  | mul x y _ _ x' y' => rw [map_mul]; exact mul_mem x' y'
  | inv x _ x' => rw [map_inv₀]; exact inv_mem x'

theorem conj_curve (stab : ∀ z∈k, conj z∈k) {s v : ℂ} (h : v∈curveField k s) : conj v∈curveField k (conj s) := by
  let j : k⟮s⟯ →+* k⟮conj s⟯ := ((starRingEnd ℂ).comp k⟮s⟯.subtype).codRestrict k⟮conj s⟯.toSubfield (fun c ↦ conj_adjoin_public stab c.2)
  exact mem_acl.mpr ((mem_acl.mp h).ringHom_of_comp_eq j (starRingEnd ℂ) j.injective (RingHom.ext fun _ ↦ rfl))

namespace Pin

def flip (a : Pin P) : Pin P := ⟨a.q,a.p,by rw [a.dual,RCLike.conj_conj]⟩

theorem movement [IsAlgClosed k] (stab : ∀ z∈k, conj z∈k) (a x : Pin P) (ap : a.Plane) (nx : x.Nonconstant) :
    Varies (k := k) a.p x.p ∨ Varies (k := k) a.p x.q := by
  by_contra! n
  have hx := unary_val.mpr n.1
  have hq := conj_curve stab (unary_val.mpr n.2)
  rw [x.dual,RCLike.conj_conj,← a.dual] at hq
  have tr : Transcendental k x.pt := fun e ↦ x.trans nx ((isAlgebraic_algHom_iff P.val P.val.injective).mp e)
  have eq := (CarrierLift.pure_eq_of_mem tr hx).symm.trans (CarrierLift.pure_eq_of_mem tr hq)
  apply ap ∘ unary_val.mp; change (a.q:ℂ) ∈ acl k {(a.p:ℂ)}; rw [eq]; exact (clock k (a.q:ℂ)).2

end Pin

/-- Matched coordinate on all unary sheets (in their own fields, not a
pointwise relation on a single chosen component). -/
def RationalPair {s : P} {t : Q} (hs : Transcendental k s) (ht : Transcendental k t) (x : P) (y : Q) :=
  ∃ f : RatFunc k, x = ratAt hs f ∧ y = ratAt ht f

private theorem rat_unary {A B : Type*} [Field A] [Field B] [Algebra k A] [Algebra k B] [IsAlgClosed A]
    {S X : A} {T Y : B} (hS : Parameter k S) (hT : Parameter k T)
    (agrees : ∀ j : B →ₐ[k] A, j T = S → j Y=X) : ∃ f : RatFunc k, ratAt hS.trans f = X ∧ ratAt hT.trans f = Y := by
  have := Algebra.charZero_of_charZero k A
  have := hS.alg
  have : IsAlgClosure k⟮S⟯ A := ⟨inferInstance,hS.alg⟩
  have : IsGalois k⟮S⟯ A := ⟨⟩
  obtain ⟨j,hj⟩ := exists_sheet hT hS.trans
  have Ex := agrees j hj
  have fixed : X ∈ range (algebraMap k⟮S⟯ A) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed X).mpr; intro σ
    let e := σ.toAlgHom.restrictScalars k
    have eq : (e.comp j) T = S := by change σ (j T)=S; rw [hj]; exact σ.commutes (AdjoinSimple.gen k S)
    exact (congrArg σ Ex.symm).trans (agrees (e.comp j) eq)
  obtain ⟨p,hp⟩ := fixed
  let e := RatFunc.algEquivOfTranscendental S hS.trans
  let f := e.symm p
  have hf : ratAt hS.trans f=X := by change (e (e.symm p):A)=X; rw [e.apply_symm_apply]; exact hp
  exact ⟨f,hf,j.injective ((ratAt_natural hT.trans hS.trans j hj f).trans (hf.trans Ex.symm))⟩

private theorem descend {s x : P} {t y : Q} [IsAlgClosed P] (hs : Transcendental k s) (ht : Transcendental k t)
    (xs : x∈curveField k s) (yt : y∈curveField k t)
    (agrees : ∀ j : curveField k t →ₐ[k] curveField k s, j (clock k t) = clock k s → (j ⟨y,yt⟩ : P)=x) :
    RationalPair hs ht x y := by
  have := curveField_closed (k := k) s
  obtain ⟨f,hf,hg⟩ := rat_unary (X := (⟨x,xs⟩ : curveField k s)) (Y := (⟨y,yt⟩ : curveField k t))
    (clock_parameter hs) (clock_parameter ht) (fun j hj ↦ Subtype.ext (agrees j hj))
  exact ⟨f,(congrArg (curveField k s).val hf).symm.trans (ratAt_natural (clock_parameter hs).trans hs (curveField k s).val rfl f),
    (congrArg (curveField k t).val hg).symm.trans (ratAt_natural (clock_parameter ht).trans ht (curveField k t).val rfl f)⟩

/-- The orientation cannot change between algebraic sheets. -/
theorem rational_fingerprint [IsAlgClosed k] [IsAlgClosed P] [IsAlgClosed Q] (ind : PairFree P Q)
    (a : Pin P) (b : Pin Q) (x : Pin P) (y : Pin Q) (stab : ∀ z∈k, conj z∈k)
    (ap : a.Plane) (bp : b.Plane) (na : a.Nonconstant) (nb : b.Nonconstant) (nx : x.Nonconstant) (ny : y.Nonconstant)
    (sq : IsSquare (chord a.p a.q b.p b.q / chord x.p x.q y.p y.q)) :
    (RationalPair (a.trans na) (b.trans nb) x.p y.p ∨ RationalPair (a.trans na) (b.trans nb) x.q y.q) ∧ x.Plane ∧ y.Plane := by
  let A := curveField k a.p; let B := curveField k b.p
  have move := a.movement stab x ap nx; have move' := b.movement stab y bp ny
  have alt (j : B →ₐ[k] A) (hm : j (clock k b.p) = clock k a.p) :
      (x.p∈A ∧ ∃ v : y.p∈B, (j ⟨y.p,v⟩ : P)=x.p) ∨
        (x.q∈A ∧ ∃ v : y.q∈B, (j ⟨y.q,v⟩ : P)=x.q) := by
    obtain ⟨S⟩ := fiber (b.trans nb) ind (A.val.comp j)
    rcases wall_match j S hm (Or.inl ap) move move' sq with eq|eq
    · exact Or.inl (S.fixed_of_eq j eq)
    · exact Or.inr (S.fixed_of_eq j eq)
  obtain ⟨j,jm⟩ := exists_match (a.trans na) (b.trans nb)
  have curve {D : IntermediateField k ℂ} {s p q : D} (tr' : Transcendental k q)
      (sway : Varies (k := k) s p ∨ Varies (k := k) s q) (one : p∈curveField k s ∨ q∈curveField k s) : Varies (k := k) p q := by
    intro h; have eq := CarrierLift.pure_eq_of_mem tr' h
    have inc {z : D} (h : z∈curveField k s) : curveField k z ≤ curveField k s := acl_le (singleton_subset_iff.mpr h)
    rcases one with u|u
    · exact sway.elim (· u) (· (inc u h))
    · exact sway.elim (· (inc u (show p ∈ acl k {q} by rw [eq]; exact (clock k p).2))) (· u)
  rcases alt j jm with ⟨X,Y,_⟩|⟨X,Y,_⟩
  · have fixed := fun j hm ↦ (alt j hm).resolve_right (fun ⟨u,_,_⟩ ↦ move.elim (· X) (· u))
    exact ⟨Or.inl (descend (a.trans na) (b.trans nb) X Y (fun j h ↦ (fixed j h).2.choose_spec)),
      curve (x.trans_dual stab nx) move (Or.inl X),curve (y.trans_dual stab ny) move' (Or.inl Y)⟩
  · have fixed := fun j hm ↦ (alt j hm).resolve_left (fun ⟨u,_,_⟩ ↦ move.elim (· u) (· X))
    exact ⟨Or.inr (descend (a.trans na) (b.trans nb) X Y (fun j h ↦ (fixed j h).2.choose_spec)),
      curve (x.trans_dual stab nx) move (Or.inr X),curve (y.trans_dual stab ny) move' (Or.inr Y)⟩

end
end Audit104.PacketPlane
