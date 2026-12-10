import Submission.BinaryPol18
import Submission.Gadget22

/-! Stage A: concrete non-Fano incidence pattern, its collared lift, and a sharp lower
coefficient along the binary affine orders. -/
namespace Erdos713.BinaryStage
open SimpleGraph FanoTwins Collar
open scoped Classical

/-- The seven points and nine lines are numbered in `FanoTwins.rows` order. -/
abbrev I := {e : Fin 7 × Fin 9 // e.1 ∈ FanoTwins.rows e.2}
abbrev X (e : I) := e.val.1
abbrev Y (e : I) := e.val.2
abbrev E (b : ℕ) := Collar.V (Fin 7) (Fin 9) I (Collar.width b)
abbrev H (b : ℕ) : SimpleGraph (E b) := Collar.gadget X Y (Collar.width b)

lemma pat_eq : Collar.pat X Y = FanoTwins.N := by
  ext i j
  constructor
  · rintro ⟨_,h|h⟩
    · cases h with | wire e => exact e.property
    · cases h with | wire e => exact e.property
  · cases i <;> cases j
    · exact False.elim
    case inl.inr p l =>
      intro h; exact ⟨by simp,.inl (Collar.Inc.wire (⟨(p,l),h⟩:I))⟩
    case inr.inl l p =>
      intro h; exact ⟨by simp,.inr (Collar.Inc.wire (⟨(p,l),h⟩:I))⟩
    · exact False.elim

lemma bip (b : ℕ) : (H b).IsBipartite := Collar.bip _ _ _
lemma nondeg (b : ℕ) : 2 ≤ (H b).edgeFinset.card :=
  Collar.two_edges (Collar.Ctr.point (P:=Fin 7) (L:=Fin 9) (I:=I) 0) (by simp [width])

lemma base_free (K : Type*) [Field K] [CharP K 2] : (Collar.pat X Y).Free (BinaryPol.base K) := by
  rintro ⟨f⟩
  apply BinaryPol.base_no_nonFano (fun i=>f (.inl i)) (fun j=>f (.inr j))
    (f.injective.comp Sum.inl_injective) (f.injective.comp Sum.inr_injective)
  intro i j h
  exact f.toHom.map_adj ⟨by simp,.inl (Collar.Inc.wire (⟨(i,j),h⟩:I))⟩

lemma clone_free (b : ℕ) (K : Type*) [Field K] [CharP K 2] :
    (H b).Free (BinaryPol.clone (BinaryPol.base K) b) := by
  apply Collar.gadget_free _ le_rfl (base_free K)
  intro p q l m a u c v
  exact (eq_or_ne p q).imp_right (fun h=>BinaryPol.base_partial h a u c v)

/-- This is definitionally `BinaryEndgame.BinaryLower (H b) b` and uses no conditional results. -/
theorem binaryLower (b : ℕ) : ∀ m : ℕ, m ≠ 0 →
    (b*(2^m)^2)*(b*(2^m-1)) ≤ 2*extremalNumber (b*(2^m)^2) (H b) := by
  intro m hm
  exact BinaryPol.binary_lower b m hm _ (clone_free b (GaloisField 2 m))

end Erdos713.BinaryStage
