import FormalConjecturesUtil

/-!
# Bounded-rank transversal certificates

A family of finite sets of rank at most `L` has a transversal of size at most `k`
if this holds for its restriction to every set of size at most `bound L k`.
Equivalently, failure to have such a transversal has a uniformly bounded finite
certificate. The ambient type and the family need not be finite. The decidable
equality used by intersections can always be supplied by `classical`.

This file is independent of `Submission.Spec`.
-/

namespace Erdos74Hitting

universe u

variable {α : Type u} [DecidableEq α]

/-- A bound on the size of a finite certificate for failure of a `k`-transversal
in a family whose members have cardinality at most `L`. -/
def bound (L : ℕ) : ℕ → ℕ
  | 0 => L
  | k + 1 => L + L * bound L k

@[simp] theorem bound_zero (L : ℕ) : bound L 0 = L := rfl

@[simp] theorem bound_succ (L k : ℕ) :
    bound L (k + 1) = L + L * bound L k := rfl

/-- Failure of a bounded-size transversal in a bounded-rank family is witnessed
on a uniformly bounded finite subset of the ambient type.

The transversal `D` in the conclusion is not required to be contained in `U`:
even allowing arbitrary elements of the ambient type cannot hit all members of
`ℱ` contained in `U` using at most `k` elements. -/
theorem exists_bounded_certificate {ℱ : Set (Finset α)} {L k : ℕ}
    (hrank : ∀ F ∈ ℱ, F.card ≤ L)
    (hno : ¬ ∃ D : Finset α, D.card ≤ k ∧ ∀ F ∈ ℱ, (F ∩ D).Nonempty) :
    ∃ U : Finset α, U.card ≤ bound L k ∧
      ¬ ∃ D : Finset α, D.card ≤ k ∧
        ∀ F ∈ ℱ, F ⊆ U → (F ∩ D).Nonempty := by
  classical
  induction k generalizing ℱ with
  | zero =>
      have hfamily : ℱ.Nonempty := by
        by_contra h
        apply hno
        refine ⟨∅, by simp, ?_⟩
        intro F hF
        exact (h ⟨F, hF⟩).elim
      obtain ⟨F₀, hF₀⟩ := hfamily
      refine ⟨F₀, hrank F₀ hF₀, ?_⟩
      rintro ⟨D, hD, hhit⟩
      have hDempty : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
      simpa [hDempty] using hhit F₀ hF₀ (Finset.Subset.refl F₀)
  | succ k ih =>
      have hfamily : ℱ.Nonempty := by
        by_contra h
        apply hno
        refine ⟨∅, by simp, ?_⟩
        intro F hF
        exact (h ⟨F, hF⟩).elim
      obtain ⟨F₀, hF₀⟩ := hfamily
      -- If the members avoiding `a` had a `k`-transversal, adjoining `a`
      -- would give a `(k + 1)`-transversal of the original family.
      have hres : ∀ a : α, ∃ U : Finset α, U.card ≤ bound L k ∧
          ¬ ∃ D : Finset α, D.card ≤ k ∧
            ∀ F ∈ ({F ∈ ℱ | a ∉ F} : Set (Finset α)),
              F ⊆ U → (F ∩ D).Nonempty := by
        intro a
        apply ih (ℱ := {F ∈ ℱ | a ∉ F})
        · intro F hF
          exact hrank F hF.1
        · rintro ⟨D, hD, hhit⟩
          apply hno
          refine ⟨insert a D, ?_, ?_⟩
          · exact (Finset.card_insert_le a D).trans (Nat.add_le_add_right hD 1)
          · intro F hF
            by_cases ha : a ∈ F
            · exact ⟨a, Finset.mem_inter.mpr ⟨ha, Finset.mem_insert_self a D⟩⟩
            · obtain ⟨b, hb⟩ := hhit F ⟨hF, ha⟩
              obtain ⟨hbF, hbD⟩ := Finset.mem_inter.mp hb
              exact ⟨b, Finset.mem_inter.mpr ⟨hbF, Finset.mem_insert_of_mem hbD⟩⟩
      choose U hUcard hUno using hres
      let W := F₀ ∪ F₀.biUnion U
      refine ⟨W, ?_, ?_⟩
      · calc
          W.card ≤ F₀.card + (F₀.biUnion U).card := Finset.card_union_le _ _
          _ ≤ L + F₀.card * bound L k :=
            Nat.add_le_add (hrank F₀ hF₀)
              (Finset.card_biUnion_le_card_mul F₀ U (bound L k) fun a _ => hUcard a)
          _ ≤ L + L * bound L k :=
            Nat.add_le_add_left (Nat.mul_le_mul_right (bound L k) (hrank F₀ hF₀)) L
          _ = bound L (k + 1) := rfl
      · rintro ⟨D, hD, hhit⟩
        obtain ⟨a, ha⟩ := hhit F₀ hF₀ Finset.subset_union_left
        obtain ⟨haF, haD⟩ := Finset.mem_inter.mp ha
        apply hUno a
        refine ⟨D.erase a, ?_, ?_⟩
        · have hcard := Finset.card_erase_add_one haD
          omega
        · intro F hF hFU
          have hFW : F ⊆ W := by
            intro b hb
            exact Finset.mem_union_right F₀ (Finset.mem_biUnion.mpr ⟨a, haF, hFU hb⟩)
          obtain ⟨b, hb⟩ := hhit F hF.1 hFW
          obtain ⟨hbF, hbD⟩ := Finset.mem_inter.mp hb
          refine ⟨b, Finset.mem_inter.mpr ⟨hbF, Finset.mem_erase.mpr ⟨?_, hbD⟩⟩⟩
          intro hba
          exact hF.2 (hba ▸ hbF)

/-- A finite Helly principle for transversals of a bounded-rank family.
Only restrictions to ambient sets of cardinality at most `bound L k` need to be
checked. No finiteness assumption on the ambient type or family is needed. -/
theorem exists_transversal_of_local {ℱ : Set (Finset α)} {L k : ℕ}
    (hrank : ∀ F ∈ ℱ, F.card ≤ L)
    (hlocal : ∀ U : Finset α, U.card ≤ bound L k →
      ∃ D : Finset α, D.card ≤ k ∧ ∀ F ∈ ℱ, F ⊆ U → (F ∩ D).Nonempty) :
    ∃ D : Finset α, D.card ≤ k ∧ ∀ F ∈ ℱ, (F ∩ D).Nonempty := by
  by_contra hno
  obtain ⟨U, hUcard, hU⟩ := exists_bounded_certificate hrank hno
  exact hU (hlocal U hUcard)

end Erdos74Hitting
