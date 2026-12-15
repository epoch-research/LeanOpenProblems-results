import Submission.GPY.RootCRT
import Submission.GPY.ResidueCounts

/-!
# Independent periodic conditions under the Chinese remainder theorem

Two distinct periodic predicates at coprime moduli factor exactly when counted
on a complete product period.  This extends the equal-predicate CRT count in
`GPY.RootCRT` and is useful for imposing a tuple-root condition at one set of
primes and a reduced-residue condition at the complementary primes.
-/

open Finset
open scoped BigOperators

namespace GPY.IndependentCRT

/-- Classes satisfying a predicate in a complete residue system. -/
noncomputable def classes (m : ℕ) (P : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Finset.range m).filter P

/-- Count simultaneous periodic conditions on a complete product period. -/
noncomputable def mixedClasses (m n : ℕ) (P Q : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Finset.range (m * n)).filter (fun a => P a ∧ Q a)

/-- Independent periodic conditions factor exactly at coprime moduli. -/
theorem card_mixedClasses (m n : ℕ) (hcop : Nat.Coprime m n)
    (P Q : ℕ → Prop) (hP : ∀ a, P (a % m) ↔ P a)
    (hQ : ∀ a, Q (a % n) ↔ Q a) :
    (mixedClasses m n P Q).card = (classes m P).card * (classes n Q).card := by
  classical
  by_cases hm : m = 0
  · subst m
    simp [mixedClasses, classes]
  by_cases hn : n = 0
  · subst n
    simp [mixedClasses, classes]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  let F : mixedClasses m n P Q →
      ((Finset.range m).filter P) × ((Finset.range n).filter Q) :=
    fun a =>
      ⟨⟨a.val % m, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hmpos),
          (hP a.val).2 (Finset.mem_filter.mp a.property).2.1⟩⟩,
       ⟨a.val % n, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hnpos),
          (hQ a.val).2 (Finset.mem_filter.mp a.property).2.2⟩⟩⟩
  have hinj : Function.Injective F := by
    intro a b hab
    have h1 := congrArg (fun z : ((Finset.range m).filter P) ×
      ((Finset.range n).filter Q) => z.1.val) hab
    have h2 := congrArg (fun z : ((Finset.range m).filter P) ×
      ((Finset.range n).filter Q) => z.2.val) hab
    change a.val % m = b.val % m at h1
    change a.val % n = b.val % n at h2
    have hmn : a.val ≡ b.val [MOD m * n] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, h2⟩
    have ha : a.val < m * n := Finset.mem_range.mp (Finset.mem_filter.mp a.property).1
    have hb : b.val < m * n := Finset.mem_range.mp (Finset.mem_filter.mp b.property).1
    apply Subtype.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hmn
  have hsurj : Function.Surjective F := by
    rintro ⟨a, b⟩
    let z := Nat.chineseRemainder hcop a.val b.val
    have hzlt : (z : ℕ) < m * n := Nat.chineseRemainder_lt_mul hcop a.val b.val hm hn
    have ha : a.val < m := Finset.mem_range.mp (Finset.mem_filter.mp a.property).1
    have hb : b.val < n := Finset.mem_range.mp (Finset.mem_filter.mp b.property).1
    have hz1 : (z : ℕ) % m = a.val := Nat.mod_eq_of_modEq z.property.1 ha
    have hz2 : (z : ℕ) % n = b.val := Nat.mod_eq_of_modEq z.property.2 hb
    have hzP : P (z : ℕ) := (hP z).1 (by simpa only [hz1] using
      (Finset.mem_filter.mp a.property).2)
    have hzQ : Q (z : ℕ) := (hQ z).1 (by simpa only [hz2] using
      (Finset.mem_filter.mp b.property).2)
    refine ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hzlt, hzP, hzQ⟩⟩, ?_⟩
    apply Prod.ext <;> apply Subtype.ext
    · exact hz1
    · exact hz2
  have hcard := Fintype.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩)
  simpa only [Fintype.card_coe, Fintype.card_prod, classes] using hcard

#print axioms card_mixedClasses

end GPY.IndependentCRT
