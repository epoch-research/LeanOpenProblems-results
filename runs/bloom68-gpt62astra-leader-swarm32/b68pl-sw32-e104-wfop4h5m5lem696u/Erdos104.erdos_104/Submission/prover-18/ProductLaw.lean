import Submission.ChordCorrespondence
import Submission.EulerConstants

/-! # Split-chord law over an algebraically closed field of constants

Interface with the sign convention `h*(h-4)` used by the five differential records.
No derivation, domain certificate, or geometry is required from the caller. -/

open scoped TensorProduct
namespace Erdos104.ProductLaw

variable {k A B : Type*} [Field k] [Field A] [Field B] [Algebra k A] [Algebra k B]

def Disc (x y : A) (z w : B) : A ⊗[k] B :=
  let H := (x ⊗ₜ[k] (1:B) - (1:A) ⊗ₜ[k] z)*(y ⊗ₜ[k] (1:B) - (1:A) ⊗ₜ[k] w)
  H*(H-4)

/-- The Taylor embedding into an arbitrary amalgam supplies a domain witness, independently
of the ambient position or correlation of the record fields. -/
theorem product_domain (k A B : Type*) [Field k] [Field A] [Field B] [Algebra k A] [Algebra k B]
    [CharZero k] [IsAlgClosed k] [Algebra.EssFiniteType k B] : IsDomain (A ⊗[k] B) := by
  classical
  obtain ⟨D,hD⟩ := EulerConstants.exists_deriv (k:=k) (L:=B)
  obtain ⟨m,hm⟩ := Ideal.exists_maximal (A ⊗[k] B)
  let := hm
  let := Ideal.Quotient.field m
  let φ := Ideal.Quotient.mkₐ k m
  let a := φ.comp (Algebra.TensorProduct.includeLeft (S:=k) (A:=A) (B:=B))
  let b := φ.comp (Algebra.TensorProduct.includeRight (R:=k) (A:=A) (B:=B))
  have : CharZero ((A ⊗[k] B) ⧸ m) := charZero_of_injective_ringHom (algebraMap k _).injective
  exact (FormalTaylor.mixed_injective D b a hD).isDomain _

universe u

variable {k A B : Type u} [Field k] [Field A] [Field B] [Algebra k A] [Algebra k B]
  [CharZero k] [IsAlgClosed k] [Algebra.EssFiniteType k B]

omit [CharZero k] [IsAlgClosed k] in
private theorem flatten {x y : A} {a b c d : k}
    (hd : ChordCorrespondence.lin c d x ≠ 0)
    (he : y = ChordCorrespondence.lin a b x / ChordCorrespondence.lin c d x) :
    algebraMap k A c*x*y+algebraMap k A (-a)*x+algebraMap k A d*y+algebraMap k A (-b)=0 := by
  rw [eq_div_iff hd] at he
  simp only [ChordCorrespondence.lin] at he
  simp only [map_neg]
  linear_combination he

/-- A square with the `h*(h-4)` convention yields one nonzero bilinear form over the
base field annihilating both sites. -/
theorem common {F : Type*} [Field F] [Algebra (A ⊗[k] B) F] [IsFractionRing (A ⊗[k] B) F]
    {x y : A} {z w : B} (hx : Transcendental k x) (hy : Transcendental k y)
    (hz : Transcendental k z) (hw : Transcendental k w)
    (hsq : IsSquare (algebraMap (A ⊗[k] B) F (Disc (k:=k) x y z w))) :
    ∃ a b c d : k, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧
     algebraMap k A a*x*y+algebraMap k A b*x+algebraMap k A c*y+algebraMap k A d=0 ∧
     algebraMap k B a*z*w+algebraMap k B b*z+algebraMap k B c*w+algebraMap k B d=0 := by
  let H := ProductSquare.chord k x y z w
  let j := algebraMap (A ⊗[k] B) F
  let ι := j.comp (algebraMap k (A ⊗[k] B))
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:k) zero_lt_two
  have hneg : (ι i)^2 = -1 := by rw [←map_pow,hi,map_neg,map_one]
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp hsq
  change j (H*(H-4)) = v^2 at hv
  have hsq' : IsSquare (j (H*(4-H))) := by
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨ι i * v,?_⟩
    rw [mul_pow,hneg,←hv]
    simp only [map_sub,map_mul,map_ofNat]
    ring
  obtain ⟨D,hD⟩ := EulerConstants.exists_deriv (k:=k) (L:=B)
  obtain ⟨a,b,c,d,hd,hx',hz',hy',hw'⟩ := ChordCorrespondence.mobius (E:=F) D hD hx hy hz hw hsq'
  refine ⟨c,-a,d,-b,?_,flatten hx' hy',flatten hz' hw'⟩
  by_contra! h
  rw [h.1, h.2.2.1] at hx'
  simp [ChordCorrespondence.lin] at hx'

end Erdos104.ProductLaw
