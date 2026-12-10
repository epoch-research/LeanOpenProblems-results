import Submission.TwoPinFibers
import Submission.PinRoutesDef

/-! For a family with common poles, bound each obstruction to taking routes. -/

open Finset Erdos571.UpperPathCount

namespace Erdos571.TwoPin.LightRoutesAux

variable {V : Type*} [Fintype V] {s L : ℕ} {P Q : Finset (Fin (s+4) → V)}

/-- With the two poles fixed, the whole tuple is determined by its middle segment.
If the ends of that segment are also prescribed, there are at most `L` tuples. -/
theorem card_inner_le {u v x y : V} (hQ : Q ⊆ P)
    (hpoles : ∀ p ∈ Q, p 0 = u ∧ p (Fin.last (s+3)) = v)
    (hends : ∀ p ∈ Q, p (rLeft s) = x ∧ p (rRight s) = y)
    (hseg : SegBound P (s+1) L) : Q.card ≤ L := by
  have hl : 1 + (s+1) ≤ s+3 := by omega
  let cut (p : Fin (s+4) → V) := slice p 1 hl
  refine (le_trans ?_ (hseg x y))
  apply card_le_card_of_injOn cut
  · intro p hp
    have er : slot 1 hl (Fin.last (s+1)) = rRight s := Fin.ext (by change 1 + (s+1) = s+2; omega)
    exact mem_ends.mpr ⟨slice_mem_segments (hQ hp) 1 hl, (hends p hp).1,
      by simpa only [cut, slice_apply, er] using (hends p hp).2⟩
  · intro p hp q hq he
    funext i
    by_cases h₀ : i = 0
    · subst i; exact (hpoles p hp).1.trans (hpoles q hq).1.symm
    by_cases h₁ : i = Fin.last (s+3)
    · subst i; exact (hpoles p hp).2.trans (hpoles q hq).2.symm
    have hi₀ : i.val ≠ 0 := fun h => h₀ (Fin.ext h)
    have hi₁ : i.val ≠ s+3 := fun h => h₁ (Fin.ext h)
    let j : Fin (s+1+1) := ⟨i.val - 1, by have := i.isLt; omega⟩
    have ej : slot 1 hl j = i := Fin.ext (by change 1 + (i.val - 1) = i.val; omega)
    simpa only [cut, slice_apply, ej] using congrFun he j

/-- Fixing one midpoint makes both the prefix and suffix bounded endpoint fibers.
They determine the tuple, and their lengths lie in `[1,s+1]`. -/
theorem card_mid_le {u v z : V} (i : Fin s) (hQ : Q ⊆ P)
    (hpoles : ∀ p ∈ Q, p 0 = u ∧ p (Fin.last (s+3)) = v)
    (hval : ∀ p ∈ Q, p (rMid i) = z)
    (hseg : ∀ j, 1 ≤ j → j ≤ s+1 → SegBound P j L) : Q.card ≤ L^2 := by
  have hfin : Q ⊆ ends (segments P (s+3)) u v := by
    intro p hp
    refine mem_ends.mpr ⟨?_, hpoles p hp⟩
    refine mem_segments.mpr ⟨p, hQ hp, 0, by omega, ?_⟩
    funext j
    exact congrArg p (Fin.ext (Nat.zero_add j.val))
  have h := card_le_split_fibers (rMid i) hfin hval
  have hi := i.isLt
  rw [pow_two]
  exact h.trans (Nat.mul_le_mul
    (hseg _ (by change 1 ≤ i.val + 2; omega) (by change i.val + 2 ≤ s+1; omega) _ _)
    (hseg _ (by change 1 ≤ (s+3) - (i.val+2); omega)
      (by change (s+3) - (i.val+2) ≤ s+1; omega) _ _))

/-- These are exactly the two forbidden coincidences in `Routes.hends` and `Routes.hmid`. -/
def Conflict (p q : Fin (s+4) → V) : Prop :=
  (p (rLeft s) = q (rLeft s) ∧ p (rRight s) = q (rRight s)) ∨
    ∃ i : Fin s, p (rMid i) = q (rMid i)

omit [Fintype V] in
theorem Conflict.symm {p q : Fin (s+4) → V} : Conflict p q → Conflict q p := by
  rintro (⟨h₁, h₂⟩ | ⟨i, h⟩)
  exacts [.inl ⟨h₁.symm, h₂.symm⟩, .inr ⟨i, h.symm⟩]

open scoped Classical in
/-- Union bound over the midpoint slots and the single ordered inner endpoint pair. -/
theorem card_conflicts_le {u v : V} (hQ : Q ⊆ P)
    (hpoles : ∀ q ∈ Q, q 0 = u ∧ q (Fin.last (s+3)) = v)
    (hseg : ∀ j, 1 ≤ j → j ≤ s+1 → SegBound P j L) (p : Fin (s+4) → V) :
    (Q.filter (Conflict p)).card ≤ s * L^2 + L := by
  classical
  let E := Q.filter fun q => q (rLeft s) = p (rLeft s) ∧ q (rRight s) = p (rRight s)
  let M (i : Fin s) := Q.filter fun q => q (rMid i) = p (rMid i)
  have hE : E.card ≤ L := card_inner_le ((filter_subset ..).trans hQ)
    (fun q hq => hpoles q (mem_filter.mp hq).1) (fun q hq => (mem_filter.mp hq).2)
    (hseg (s+1) (by omega) le_rfl)
  have hM (i : Fin s) : (M i).card ≤ L^2 := card_mid_le i ((filter_subset ..).trans hQ)
    (fun q hq => hpoles q (mem_filter.mp hq).1) (fun q hq => (mem_filter.mp hq).2) hseg
  have cover : Q.filter (Conflict p) ⊆ (univ.biUnion M) ∪ E := by
    intro q hq
    obtain ⟨hq, h|h⟩ := mem_filter.mp hq
    · exact mem_union_right _ (mem_filter.mpr ⟨hq, h.1.symm, h.2.symm⟩)
    · obtain ⟨i, hi⟩ := h
      exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hq, hi.symm⟩⟩)
  refine (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add ?_ hE))
  simpa only [card_univ, Fintype.card_fin] using card_biUnion_le_card_mul univ M _ (fun i _ => hM i)

end Erdos571.TwoPin.LightRoutesAux
