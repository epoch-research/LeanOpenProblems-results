import Submission.Proof.CarrierLiftPlane

/-! # From four unit readings to a constant plane

The original clocks need not be the Cartesian abscissae. Finite recovery of
the point from its signed square ensures no coincident marks. -/
namespace Audit104.CarrierLift
noncomputable section
open IntermediateField RectangleIncidence
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

theorem coordinates_of_square [CharZero L] {s : Set L} (p : P2 L) (h : ∀ i, squareXY p i ∈ acl k s) :
    ∀ i, p i ∈ acl k s := by
  let H := acl k s
  have root {t : L} (ht : t^2 ∈ H) : t ∈ H := mem_acl.mpr (.of_pow (by decide : 0 < 2) (mem_acl.mp ht))
  have eq : Q p^2 = squareXY p 0^2+squareXY p 1^2 := by simp [Q,dot,squareXY]; ring
  have q : Q p ∈ H := root (eq ▸ H.add_mem (H.toSubalgebra.pow_mem (h 0) 2) (H.toSubalgebra.pow_mem (h 1) 2))
  intro i; apply root; fin_cases i
  · have he : p 0^2 = (Q p+squareXY p 0)/2 := by simp [Q,dot,squareXY]; ring
    exact he ▸ H.div_mem (H.add_mem q (h 0)) (H.natCast_mem 2)
  · have he : p 1^2 = (Q p-squareXY p 0)/2 := by simp [Q,dot,squareXY]; ring
    exact he ▸ H.div_mem (H.sub_mem q (h 0)) (H.natCast_mem 2)

theorem lift_mem {s : Set L} {p : P2 L} (h : ∀ i, p i ∈ acl k s) : ∀ i, lift p i ∈ acl k s := by
  let H := acl k s
  have q : Q p ∈ H := H.add_mem (H.mul_mem (h 0) (h 0)) (H.mul_mem (h 1) (h 1))
  intro i; fin_cases i
  · exact H.sub_mem (H.toSubalgebra.pow_mem (h 0) 2) (H.toSubalgebra.pow_mem (h 1) 2)
  · exact H.mul_mem (H.mul_mem (H.natCast_mem 2) (h 0)) (h 1)
  · exact H.sub_mem (H.toSubalgebra.pow_mem q 2) (H.mul_mem (H.natCast_mem 2) q)

structure ClockPin (k : Type*) [Field k] [Algebra k L] (x : L) (p : P2 L) : Prop where
  unary : ∀ i, p i ∈ acl k {x}
  recover : x ∈ acl k (Set.range p)

theorem ClockPin.lift_recovers [CharZero L] {x : L} {p : P2 L} (h : ClockPin k x p) :
    x ∈ acl k (Set.range (lift p)) := by
  apply acl_le (s := Set.range p) _ h.recover
  rintro _ ⟨i,rfl⟩; apply coordinates_of_square p _ i
  intro j; apply subset_acl; fin_cases j
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

private theorem sep_square [CharZero L] {x y : L} {a b : P2 L} (pa : ClockPin k x a) (pb : ClockPin k y b)
    (hi : y ∉ acl k {x}) : squareXY b ≠ squareXY a := by
  intro eq; apply hi; apply acl_le (s := Set.range b) _ pb.recover
  rintro _ ⟨i,rfl⟩; apply coordinates_of_square b _ i
  intro j; rw [eq]; fin_cases j
  · exact lift_mem pa.unary 0
  · exact lift_mem pa.unary 1

/-- A single affine equation with real-algebraic constant coefficients, obtained
from the signed readings at the given generic point. -/
theorem signed_plane [LinearOrder L] [IsStrictOrderedRing L] {x y z : L}
    [Algebra.IsAlgebraic (adjoin k {x,y}) L] (hi : AlgebraicIndependent k ![x,y]) (corn : Corner k x y z)
    {a b c h : P2 L} (pa : ClockPin k x a) (pb : ClockPin k y b) (pc : ClockPin k z c)
    (qa : Q (a-h)=1) (qb : Q (b-h)=1) (qc : Q (c-h)=1) (qs : Q (a+b+c-h)=1) :
    ∃ (l : L) (n : P3 L) (t : L), l ≠ 0 ∧ l ≠ 1 ∧ lift c = lift a+l • (lift b-lift a) ∧ n ≠ 0 ∧
      (∀ i, IsAlgebraic k (n i)) ∧ IsAlgebraic k t ∧
      lift a ⬝ᵥ n = t ∧ lift b ⬝ᵥ n = t ∧ lift c ⬝ᵥ n = t := by
  have yx : y ∉ acl k {x} := fun h ↦ hi.transcendental_adjoin (i := 1) (s := {(0:Fin 2)}) (by decide)
    (by rw [Set.image_singleton]; exact isAlgebraic_adjoin_iff.mp (mem_acl.mp h))
  have xy : x ∉ acl k {y} := fun h ↦ hi.transcendental_adjoin (i := 0) (s := {(1:Fin 2)}) (by decide)
    (by rw [Set.image_singleton]; exact isAlgebraic_adjoin_iff.mp (mem_acl.mp h))
  have extend {t : L} (h : z ∈ acl k {t}) : acl k {t,z} ≤ acl k {t} := by
    apply acl_le
    exact Set.insert_subset (subset_acl (k := k) {t} (Set.mem_singleton t)) (Set.singleton_subset_iff.mpr h)
  have zx : z ∉ acl k {x} := fun h ↦ yx (extend h corn.right)
  have zy : z ∉ acl k {y} := fun h ↦ xy (extend h corn.left)
  have proj {p q : P2 L} (e : lift p = lift q) : squareXY p = squareXY q := funext fun i ↦ by
    fin_cases i; exact congrFun e 0; exact congrFun e 1
  obtain ⟨l,hl⟩ := lifts_collinear qa qb qc qs (sep_square pa pb yx)
  have l0 : l ≠ 0 := fun e ↦ sep_square pa pc zx (proj (by simpa [e] using hl))
  have l1 : l ≠ 1 := fun e ↦ sep_square pb pc zy (proj (by simpa [e] using hl))
  obtain ⟨n,t,hs⟩ := constant_plane hi corn (lift_mem pa.unary) (lift_mem pb.unary) (lift_mem pc.unary)
    pa.lift_recovers pb.lift_recovers (surface_lift b) l0 l1 hl
  exact ⟨l,n,t,l0,l1,hl,hs⟩
end
end Audit104.CarrierLift
