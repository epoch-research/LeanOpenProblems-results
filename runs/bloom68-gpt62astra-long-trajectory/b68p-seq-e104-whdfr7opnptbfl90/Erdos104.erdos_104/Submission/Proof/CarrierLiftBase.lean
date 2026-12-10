import Submission.Proof.CarrierLiftReal

/-! # A compatible complex corner from the real one

Algebraically extending the ambient field and the constants preserves the
two-clock transcendence basis. The finite-pair corner supplies all relabels. -/
namespace Audit104.CarrierLift
noncomputable section
open Matrix IntermediateField RectangleIncidence
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

theorem trio_of_corner [CharZero L] (u : Fin 3 → L) (base : IsTranscendenceBasis k ![u 0,u 1])
    (c : Corner k (u 0) (u 1) (u 2)) : Trio k u := by
  let x := u 0; let y := u 1; let z := u 2
  have hi : AlgebraicIndependent k ![x,y] := base.1
  have xy : x ∉ Pure k y := fun h ↦ hi.transcendental_adjoin (i := 0) (s := {(1:Fin 2)}) (by decide)
    (by rw [Set.image_singleton]; exact isAlgebraic_adjoin_iff.mp (mem_acl.mp h))
  have yx : y ∉ Pure k x := fun h ↦ hi.transcendental_adjoin (i := 1) (s := {(0:Fin 2)}) (by decide)
    (by rw [Set.image_singleton]; exact isAlgebraic_adjoin_iff.mp (mem_acl.mp h))
  have le {a : L} (h : z ∈ Pure k a) : acl k {a,z} ≤ Pure k a := acl_le
    (Set.insert_subset (pureClock k a).2 (Set.singleton_subset_iff.mpr h))
  have zx : z ∉ Pure k x := fun h ↦ yx (le h c.right)
  have zy : z ∉ Pure k y := fun h ↦ xy (le h c.left)
  have xz : x ∉ Pure k z := fun h ↦ zx (by change z ∈ acl k {x}; rw [pure_eq_of_mem (show Transcendental k x from hi.transcendental 0) h]; exact (pureClock k z).2)
  have yz : y ∉ Pure k z := fun h ↦ zy (by change z ∈ acl k {y}; rw [pure_eq_of_mem (show Transcendental k y from hi.transcendental 1) h]; exact (pureClock k z).2)
  have span := base.isAlgebraic_field
  rw [Matrix.range_cons_cons_empty] at span
  have span' {b d : L} (hb : x ∈ acl k {b,d}) (hd : y ∈ acl k {b,d}) : Algebra.IsAlgebraic (adjoin k {b,d}) L := ⟨fun a ↦
    mem_acl.mp ((acl_le (Set.insert_subset hb (Set.singleton_subset_iff.mpr hd))) (mem_acl.mpr (span.isAlgebraic a)))⟩
  have xz' : Algebra.IsAlgebraic (adjoin k {x,z}) L := span' (subset_acl _ (by simp)) c.right
  have yz' : Algebra.IsAlgebraic (adjoin k {y,z}) L := span' c.left (subset_acl _ (by simp))
  constructor
  · intro i j ne alg; have hh := mem_acl.mpr alg
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact xy hh | exact yx hh | exact xz hh | exact zx hh | exact zy hh | exact yz hh
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact span | exact xz' | exact yz' | rw [Set.pair_comm]; first | exact span | exact xz' | exact yz'

variable {r R : Type*} [Field r] [Field R] [Algebra r R] [Algebra R L] [Algebra r L] [IsScalarTower r R L]
  [Algebra r k] [IsScalarTower r k L]

set_option maxHeartbeats 1200000 in
/-- The usual corner interface: `L` is algebraic over the real field and `k`
is algebraic over the original real constants. Neither separateness nor any
assumption on the tensor product of the unary fields is an input. -/
theorem complex_trio [CharZero L] [Algebra.IsAlgebraic r k] [Algebra.IsAlgebraic R L] (u : Fin 3 → R)
    [Algebra.IsAlgebraic (adjoin r {u 0,u 1}) R] (hi : AlgebraicIndependent r ![u 0,u 1]) (corn : Corner r (u 0) (u 1) (u 2)) :
    Trio k (algebraMap R L ∘ u) := by
  let j := IsScalarTower.toAlgHom r R L
  have b := hi.isTranscendenceBasis_iff_isAlgebraic.mpr (by rw [Matrix.range_cons_cons_empty]; exact IntermediateField.isAlgebraic_adjoin_iff_top.mp inferInstance)
  have b' := (Algebra.IsAlgebraic.isTranscendenceBasis_iff r k).mp (b.algebraMap_comp (A := L))
  have v : algebraMap R L ∘ ![u 0,u 1] = ![j (u 0),j (u 1)] := funext fun i ↦ by fin_cases i <;> rfl
  rw [v] at b'
  apply trio_of_corner (algebraMap R L ∘ u) b'
  change Corner k (j (u 0)) (j (u 1)) (j (u 2))
  exact ⟨by simpa only [Set.image_insert_eq,Set.image_singleton] using map_acl (k := k) j corn.out,
    by simpa only [Set.image_insert_eq,Set.image_singleton] using map_acl (k := k) j corn.left,
    by simpa only [Set.image_insert_eq,Set.image_singleton] using map_acl (k := k) j corn.right⟩
end
end Audit104.CarrierLift
