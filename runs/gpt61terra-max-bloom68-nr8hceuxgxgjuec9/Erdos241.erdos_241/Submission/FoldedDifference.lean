import Submission.FoldedMatching

/-!
B₃ sets have unique directed nonzero differences.  This file uses the same
repetition-aware group definition as `Matching.lean`; it assumes no modular
property for the integer-to-cyclic folding used elsewhere.
-/

open Finset

namespace IndependentUpperDifference

open IndependentUpperMatching

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Pad both 2-multisets by the same point and cancel it. -/
theorem pair_unique {A : Finset G} (hA : IsB3 A)
    {a b c d : G} (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (hsum : a+b = c+d) :
    ({a,b} : Multiset G) = {c,d} := by
  have heq : a+a+b = a+c+d := by
    calc
      a+a+b = a+(a+b) := by abel
      _ = a+(c+d) := by rw [hsum]
      _ = a+c+d := by abel
  have ht := triple_unique hA ha ha hb ha hc hd heq
  exact (Multiset.cons_inj_right a).mp ht

private theorem pair_swap {a b c d : G}
    (h : ({a,b} : Multiset G) = {c,d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h' : (([a,b] : List G) : Multiset G) = (([c,d] : List G) : Multiset G) := by
    exact h
  have hp : ([a,b] : List G).Perm [c,d] := Multiset.coe_eq_coe.mp h'
  have hdis := List.perm_pair.mp hp
  simpa only [List.cons.injEq, and_true] using hdis

/-- A nonzero directed difference has a unique ordered source pair. -/
theorem directed_difference_unique {A : Finset G} (hA : IsB3 A)
    {a b c d : G} (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (hne : a ≠ b)
    (heq : a-b = c-d) : a = c ∧ b = d := by
  have hs : a+d = c+b := by
    calc
      a+d = (a-b)+(b+d) := by abel
      _ = (c-d)+(b+d) := by rw [heq]
      _ = c+b := by abel
  have ht := pair_unique hA ha hd hc hb hs
  rcases pair_swap ht with h | h
  · exact ⟨h.1, h.2.symm⟩
  · exact (hne h.1).elim

/-- The set of directed nonzero differences, constructed as an image. -/
def differences (A : Finset G) : Finset G :=
  A.offDiag.image (fun p => p.1 - p.2)

/-- Membership does not hide repeated summands or exclude any nonzero pair. -/
theorem mem_differences {A : Finset G} {x : G} :
    x ∈ differences A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a-b = x := by
  simp only [differences, Finset.mem_image, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨a,b⟩, ⟨ha,hb,hab⟩, rfl⟩
    exact ⟨a,ha,b,hb,hab,rfl⟩
  · rintro ⟨a,ha,b,hb,hab,rfl⟩
    exact ⟨(a,b), ⟨ha,hb,hab⟩, rfl⟩

/-- The directed-difference map is injective on the off-diagonal. -/
theorem difference_injOn {A : Finset G} (hA : IsB3 A) :
    Set.InjOn (fun p : G × G => p.1-p.2) A.offDiag := by
  intro p hp q hq heq
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  have hp' := Finset.mem_offDiag.mp hp
  have hq' := Finset.mem_offDiag.mp hq
  have h := directed_difference_unique hA hp'.1 hp'.2.1 hq'.1 hq'.2.1 hp'.2.2 heq
  exact Prod.ext h.1 h.2

/-- The number of nonzero directed differences is exactly k(k−1). -/
theorem differences_card {A : Finset G} (hA : IsB3 A) :
    (differences A).card = A.card * (A.card-1) := by
  rw [differences, Finset.card_image_of_injOn (difference_injOn hA), Finset.offDiag_card]
  simpa using (Nat.mul_sub_left_distrib A.card A.card 1).symm

#print axioms pair_unique
#print axioms directed_difference_unique
#print axioms difference_injOn
#print axioms differences_card
end IndependentUpperDifference
