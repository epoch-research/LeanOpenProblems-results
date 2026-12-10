import Submission.Proof.PacketCurvePlaces
import Mathlib.Algebra.QuadraticDiscriminant

/-! # The moving branch quartic of the two Möbius models
With poles `a,b`, the other two branch locations have sum `a+l*b` and
product `a*b+e`. For a line `l=1,e≠0`; for a circle `l≠1,e=0`.
All simplicity and movement tests are proved at an independent plane pin. -/
namespace Audit104.PacketCurve
noncomputable section
open IntermediateField Polynomial ChordDivisor PacketPlane Finset
open scoped Classical
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

structure Branch (k : Type*) [Field k] {L : Type*} [Field L] [Algebra k L] (a b l e : L) where
  u : L
  v : L
  sum : u+v=a+l*b
  prod : u*v=a*b+e
  inj : Function.Injective ![a,b,u,v]
  moving : ∀ i : Fin 4, Transcendental k (![a,b,u,v] i)

private theorem distinct_zeros {F : Type*} [Field F] [Algebra F L] {a : L} (ha : Transcendental F a)
    (b d e : F) : (a+algebraMap F L d)^2 ≠ 4*(a*algebraMap F L b+algebraMap F L e) := by
  intro h
  let f : F[X] := X^2+C (2*d-4*b)*X+C (d^2-4*e)
  have z := transcendental_iff.mp ha f (by simp only [f,map_sub,map_pow,map_add,map_mul,aeval_X,aeval_C,map_ofNat]; linear_combination h)
  have v := congrArg (fun p : F[X] ↦ p.coeff 2) z
  have key (s t : F) : (X^2+C s*X+C t).coeff 2=1 := by simp [coeff_X_pow]
  rw [show f.coeff 2=1 from key _ _,coeff_zero] at v; exact one_ne_zero v

/-- Construct all four locations in the left algebraic cover, not just two
formal roots with unspecified residue fields. -/
theorem branch [CharZero k] [IsAlgClosed k] [IsAlgClosed L] {a b : L} (tb : Transcendental k b)
    (ta : Transcendental k⟮b⟯ a) (l e : k) (model : (l=1 ∧ e≠0) ∨ (l≠1 ∧ e=0)) :
    Nonempty (Branch k a b (algebraMap k L l) (algebraMap k L e)) := by
  have := Algebra.charZero_of_charZero k L
  let m := algebraMap k L; let d := m l*b; let s := a+d; let p := a*b+m e
  obtain ⟨u,hu'⟩ := exists_quadratic_eq_zero (b := -s) (c := p) (one_ne_zero (α := L)) (IsAlgClosed.exists_eq_mul_self _)
  let v := s-u
  have su : u+v=s := by dsimp [v]; ring
  have pr : u*v=p := by dsimp [v]; linear_combination -hu'
  let B := k⟮b⟯; let b' := AdjoinSimple.gen k b
  have ab : a≠b := by intro z; apply ta; rw [z]; exact isAlgebraic_algebraMap b'
  have bn : b≠0 := fun h ↦ tb (h ▸ isAlgebraic_zero)
  have an : a≠0 := fun h ↦ ta (h ▸ isAlgebraic_zero)
  have um : u≠v := by
    intro h; apply distinct_zeros ta b' (algebraMap k B l*b') (algebraMap k B e)
    change s^2=4*p; rw [← su,← pr,h]; ring
  have zero {z : L} (hz : z=u ∨ z=v) : z^2-s*z+p=0 := by
    rw [← su,← pr]; rcases hz with rfl|rfl <;> ring
  have root_ne {z : L} (hz : z=u ∨ z=v) : a≠z ∧ b≠z := by
    have eq := zero hz
    rcases model with ⟨rfl,en⟩|⟨ln,rfl⟩
    · have bad : m e≠0 := (map_ne_zero m).mpr en
      constructor <;> intro h <;> subst z <;> apply bad <;> simp only [s,d,p,map_one,one_mul] at eq <;> linear_combination eq
    · have bad : 1-m l ≠ 0 := sub_ne_zero.mpr (fun h ↦ ln (m.injective (h.symm.trans m.map_one.symm)))
      constructor <;> intro h <;> subst z <;> simp only [s,d,p,map_zero,add_zero] at eq
      · apply mul_ne_zero (mul_ne_zero bad an) bn; linear_combination eq
      · apply mul_ne_zero (mul_ne_zero bad bn) bn; linear_combination eq
  have moving {z : L} (hz : z=u ∨ z=v) : Transcendental k z := by
    apply trans_of_nonconstant; rintro w rfl
    let w' := algebraMap k B w
    have bw : b≠m w := fun h ↦ tb (h ▸ isAlgebraic_algebraMap w)
    let R := (algebraMap k B l*b'*w' - w'^2-algebraMap k B e)/(b'-w')
    apply ta; have eq : a=algebraMap B L R := by
      change a=(m l*b*m w-(m w)^2-m e)/(b-m w); apply (eq_div_iff (sub_ne_zero.mpr bw)).mpr
      have h := zero hz; dsimp only [s,d,p] at h; linear_combination h
    exact eq ▸ isAlgebraic_algebraMap R
  obtain ⟨au,bu⟩ := root_ne (Or.inl rfl : u=u ∨ u=v); obtain ⟨av,bv⟩ := root_ne (Or.inr rfl : v=u ∨ v=v)
  refine ⟨⟨u,v,su,pr,?_,?_⟩⟩
  · intro i j eq; fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (ab eq) | exact False.elim (ab eq.symm) | exact False.elim (au eq) | exact False.elim (au eq.symm) | exact False.elim (av eq) | exact False.elim (av eq.symm) | exact False.elim (bu eq) | exact False.elim (bu eq.symm) | exact False.elim (bv eq) | exact False.elim (bv eq.symm) | exact False.elim (um eq) | exact False.elim (um eq.symm)
  · intro i; fin_cases i; exact ta.of_tower_top k; exact tb; exact moving (.inl rfl); exact moving (.inr rfl)

namespace Branch
variable {a b l e : L} (B : Branch k a b l e)
abbrev loc := univ.image (![a,b,B.u,B.v] : Fin 4 → L)

theorem product {F : Type*} [CommMonoid F] (f : L → F) :
    (∏ v ∈ B.loc, f v) = f a*f b*f B.u*f B.v := by
  rw [loc,prod_image B.inj.injOn,Fin.prod_univ_four]; rfl

theorem eval_product (z : L) : (∏ v ∈ B.loc, (z-v)) =
    ((z-a)*(z-b))*(z^2-(a+l*b)*z+(a*b+e)) := by rw [B.product,← B.sum,← B.prod]; ring

theorem trans (v : L) (hv : v∈B.loc) : Transcendental k v := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact B.moving i

end Branch
end
end Audit104.PacketCurve
