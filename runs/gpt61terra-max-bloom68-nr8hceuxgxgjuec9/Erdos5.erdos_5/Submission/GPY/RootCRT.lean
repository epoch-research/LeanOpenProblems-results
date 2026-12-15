import Submission.GPY.RootBounds
import Submission.GPY.SingularSubsets

/-!
# Exact Chinese-remainder factorization of GPY root counts

Both the unweighted tuple-root density and the reduced prime-root density
are multiplicative.  The proof constructs the CRT bijection of actual
finite residue classes; it does not use any distribution of primes.
-/

open Finset
open scoped BigOperators

namespace GPY.RootCRT

open GPY.Detector GPY.DivisorExpansion

/-- Classes satisfying an arbitrary condition in a complete residue system. -/
noncomputable def residueClasses (P : ℕ → ℕ → Prop) (q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range q).filter (P q)

/-- If a condition is periodic at each of two coprime moduli and splits
under their product, the number of its residue classes factors exactly. -/
theorem card_residueClasses_mul (P : ℕ → ℕ → Prop) (m n : ℕ)
    (hcop : Nat.Coprime m n)
    (hmodm : ∀ a, P m (a % m) ↔ P m a)
    (hmodn : ∀ a, P n (a % n) ↔ P n a)
    (hmul : ∀ a, P (m * n) a ↔ P m a ∧ P n a) :
    (residueClasses P (m * n)).card =
      (residueClasses P m).card * (residueClasses P n).card := by
  classical
  by_cases hm : m = 0
  · subst m
    simp [residueClasses]
  by_cases hn : n = 0
  · subst n
    simp [residueClasses]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  let F : residueClasses P (m * n) → residueClasses P m × residueClasses P n :=
    fun a =>
      ⟨⟨a.val % m, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hmpos),
          (hmodm a.val).2 ((hmul a.val).1 (Finset.mem_filter.mp a.property).2).1⟩⟩,
       ⟨a.val % n, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hnpos),
          (hmodn a.val).2 ((hmul a.val).1 (Finset.mem_filter.mp a.property).2).2⟩⟩⟩
  have hinj : Function.Injective F := by
    intro a b hab
    have h1 := congrArg (fun z : residueClasses P m × residueClasses P n => z.1.val) hab
    have h2 := congrArg (fun z : residueClasses P m × residueClasses P n => z.2.val) hab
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
    have hzm : P m (z : ℕ) := (hmodm z).1 (by simpa only [hz1] using
      (Finset.mem_filter.mp a.property).2)
    have hzn : P n (z : ℕ) := (hmodn z).1 (by simpa only [hz2] using
      (Finset.mem_filter.mp b.property).2)
    refine ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hzlt,
      (hmul z).2 ⟨hzm, hzn⟩⟩⟩, ?_⟩
    apply Prod.ext <;> apply Subtype.ext
    · exact hz1
    · exact hz2
  have hcard := Fintype.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩)
  simpa only [Fintype.card_coe, Fintype.card_prod] using hcard

/-- Coprimality with a modulus depends only on the residue class. -/
theorem coprime_mod_iff (a q : ℕ) : Nat.Coprime (a % q) q ↔ Nat.Coprime a q := by
  change Nat.gcd (a % q) q = 1 ↔ Nat.gcd a q = 1
  rw [Nat.gcd_comm a q, Nat.gcd_rec q a]

/-- The same fact after adding a fixed prime shift. -/
theorem shifted_coprime_mod_iff (a q h : ℕ) :
    Nat.Coprime (a % q + h) q ↔ Nat.Coprime (a + h) q := by
  rw [← coprime_mod_iff (a % q + h) q, ← coprime_mod_iff (a + h) q,
    Nat.mod_add_mod]

/-- Exact multiplicativity of the tuple-root count for coprime moduli. -/
theorem card_roots_mul (m n : ℕ) (hcop : Nat.Coprime m n) (S : Finset ℕ) :
    (roots (m * n) S).card = (roots m S).card * (roots n S).card := by
  let P : ℕ → ℕ → Prop := fun q a => q ∣ tupleProduct S a
  have hmod : ∀ q a, P q (a % q) ↔ P q a := fun q a => tuple_dvd_mod_iff q S a
  have hmul : ∀ a, P (m * n) a ↔ P m a ∧ P n a := by
    intro a
    constructor
    · intro h
      exact ⟨(dvd_mul_right m n).trans h, (dvd_mul_left n m).trans h⟩
    · rintro ⟨hm, hn⟩
      exact hcop.mul_dvd_of_dvd_of_dvd hm hn
  have hset : ∀ q, residueClasses P q = roots q S := by
    intro q
    ext a
    simp [residueClasses, roots, P]
  simpa only [hset] using card_residueClasses_mul P m n hcop (hmod m) (hmod n) hmul

/-- Exact multiplicativity of the reduced-root count, for an arbitrary
fixed prime shift. -/
theorem card_reducedRoots_mul (m n : ℕ) (hcop : Nat.Coprime m n)
    (S : Finset ℕ) (h : ℕ) :
    (reducedRoots (m * n) S h).card =
      (reducedRoots m S h).card * (reducedRoots n S h).card := by
  classical
  let P : ℕ → ℕ → Prop := fun q a => q ∣ tupleProduct S a ∧ Nat.Coprime (a + h) q
  have hmod : ∀ q a, P q (a % q) ↔ P q a := by
    intro q a
    exact and_congr (tuple_dvd_mod_iff q S a) (shifted_coprime_mod_iff a q h)
  have hmul : ∀ a, P (m * n) a ↔ P m a ∧ P n a := by
    intro a
    have hd : m * n ∣ tupleProduct S a ↔
        m ∣ tupleProduct S a ∧ n ∣ tupleProduct S a := by
      constructor
      · intro h'
        exact ⟨(dvd_mul_right m n).trans h', (dvd_mul_left n m).trans h'⟩
      · rintro ⟨hm, hn⟩
        exact hcop.mul_dvd_of_dvd_of_dvd hm hn
    exact (and_congr hd Nat.coprime_mul_iff_right).trans (by tauto)
  have hset : ∀ q, residueClasses P q = reducedRoots q S h := by
    intro q
    ext a
    simp [residueClasses, reducedRoots, roots, P, and_assoc]
  simpa only [hset] using card_residueClasses_mul P m n hcop (hmod m) (hmod n) hmul

/-- Root counts packaged as an arithmetic function. -/
noncomputable def rootCount (S : Finset ℕ) : ArithmeticFunction ℕ :=
  ⟨fun q => (roots q S).card, by simp [roots]⟩

/-- Reduced-root counts packaged as an arithmetic function. -/
noncomputable def reducedRootCount (S : Finset ℕ) (h : ℕ) : ArithmeticFunction ℕ :=
  ⟨fun q => (reducedRoots q S h).card, by simp [reducedRoots, roots]⟩

@[simp] theorem rootCount_apply (S : Finset ℕ) (q : ℕ) :
    rootCount S q = (roots q S).card := rfl

@[simp] theorem reducedRootCount_apply (S : Finset ℕ) (h q : ℕ) :
    reducedRootCount S h q = (reducedRoots q S h).card := rfl

/-- Both count functions are multiplicative, including at modulus one. -/
theorem rootCount_multiplicative (S : Finset ℕ) : (rootCount S).IsMultiplicative := by
  constructor
  · simp [rootCount, roots]
  · intro m n hcop
    exact card_roots_mul m n hcop S

theorem reducedRootCount_multiplicative (S : Finset ℕ) (h : ℕ) :
    (reducedRootCount S h).IsMultiplicative := by
  constructor
  · simp [reducedRootCount, reducedRoots, roots]
  · intro m n hcop
    exact card_reducedRoots_mul m n hcop S h

/-- For squarefree moduli, the previous upper bound is in fact an exact
Euler product of prime root counts. -/
theorem card_roots_squarefree_eq_product (q : ℕ) (hq : Squarefree q) (S : Finset ℕ) :
    (roots q S).card = ∏ p ∈ q.primeFactors, (roots p S).card := by
  simpa only [rootCount_apply] using
    ((rootCount_multiplicative S).prod_primeFactors hq).symm

/-- The analogous exact product for reduced prime-root classes. -/
theorem card_reducedRoots_squarefree_eq_product (q h : ℕ) (hq : Squarefree q)
    (S : Finset ℕ) :
    (reducedRoots q S h).card = ∏ p ∈ q.primeFactors, (reducedRoots p S h).card := by
  simpa only [reducedRootCount_apply] using
    ((reducedRootCount_multiplicative S h).prod_primeFactors hq).symm

#print axioms card_residueClasses_mul
#print axioms card_roots_mul
#print axioms card_reducedRoots_mul
#print axioms rootCount_multiplicative
#print axioms reducedRootCount_multiplicative
#print axioms card_roots_squarefree_eq_product
#print axioms card_reducedRoots_squarefree_eq_product

end GPY.RootCRT
