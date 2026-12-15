import Submission.GPY.DivisorExpansion
import Submission.GPY.SingularCRT

/-!
# GPY root-count multiplicities

For a prime modulus the roots of the tuple product are the negatives of the
shifts, hence there are at most `|S|` of them.  For squarefree moduli, CRT
embeds the roots into the product of the local root sets.  Thus the root
count is at most `|S| ^ ω(q)`.  This is the multiplicity factor used in the
GPY progression-error analysis.
-/

open Finset
open scoped BigOperators ArithmeticFunction.omega

namespace GPY.RootBounds

open GPY.DivisorExpansion

/-- For prime modulus `p`, each root is the negative of one of the shifts. -/
theorem card_roots_prime_le (p : ℕ) (hp : p.Prime) (S : Finset ℕ) :
    (roots p S).card ≤ S.card := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let f : ℕ → ℕ := fun h => (-(h : ZMod p)).val
  have hsubset : roots p S ⊆ S.image f := by
    intro a ha
    have har := Finset.mem_filter.mp ha
    have halt : a < p := Finset.mem_range.mp har.1
    have hd : p ∣ ∏ h ∈ S, (a + h) := har.2
    obtain ⟨h, hh, hdiv⟩ := (hp.prime.dvd_finset_prod_iff _).mp hd
    have hz : ((a : ZMod p) + (h : ZMod p)) = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff (a + h) p).2 hdiv
    have heq : (a : ZMod p) = -(h : ZMod p) := eq_neg_iff_add_eq_zero.mpr hz
    have hval : ((a : ZMod p)).val = a := by simp [ZMod.val_natCast, Nat.mod_eq_of_lt halt]
    apply Finset.mem_image.mpr
    refine ⟨h, hh, ?_⟩
    dsimp [f]
    rw [← heq, hval]
  exact (Finset.card_le_card hsubset).trans Finset.card_image_le

/-- Reduction of a root modulo `q` to a root modulo any positive divisor. -/
def reduceRoot (q p : ℕ) (S : Finset ℕ) (hp : 0 < p) (hpq : p ∣ q)
    (a : roots q S) : roots p S := by
  refine ⟨a.val % p, ?_⟩
  have ha := Finset.mem_filter.mp a.property
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
  apply (tuple_dvd_mod_iff p S a.val).mpr
  exact hpq.trans ha.2

/-- CRT bounds the number of roots modulo a squarefree modulus by the product
of the numbers of roots modulo its prime factors. -/
theorem card_roots_squarefree_le_product (q : ℕ) (hq : Squarefree q)
    (S : Finset ℕ) :
    (roots q S).card ≤ ∏ p ∈ q.primeFactors, (roots p S).card := by
  classical
  let I := ↑q.primeFactors
  let r : I → ℕ := fun p => p.val
  have hrpos : ∀ p : I, 0 < r p := fun p => (Nat.prime_of_mem_primeFactors p.property).pos
  have hrpair : Pairwise (fun p t : I => Nat.Coprime (r p) (r t)) := by
    intro p t hne
    apply (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
      (Nat.prime_of_mem_primeFactors t.property)).2
    intro heq
    apply hne
    exact Subtype.ext heq
  have hprod : ∏ p : I, r p = q := by
    calc
      _ = ∏ p ∈ q.primeFactors, p := by
        change (∏ p : ↑q.primeFactors, (p : ℕ)) = _
        exact Finset.prod_coe_sort q.primeFactors id
      _ = q := Nat.prod_primeFactors_of_squarefree hq
  let F : roots q S → ∀ p : I, roots (r p) S := fun a p =>
    reduceRoot q (r p) S (hrpos p) (Nat.dvd_of_mem_primeFactors p.property) a
  have hF : Function.Injective F := by
    intro a b hab
    let af : Fin (∏ p : I, r p) := ⟨a.val, by
      rw [hprod]
      exact Finset.mem_range.mp (Finset.mem_filter.mp a.property).1⟩
    let bf : Fin (∏ p : I, r p) := ⟨b.val, by
      rw [hprod]
      exact Finset.mem_range.mp (Finset.mem_filter.mp b.property).1⟩
    have hmaps : GPY.SingularCRT.residueMap r hrpos af =
        GPY.SingularCRT.residueMap r hrpos bf := by
      funext p
      apply Fin.ext
      have hv := congrArg Subtype.val (congrFun hab p)
      exact hv
    have hf := (GPY.SingularCRT.residueMap_bijective r hrpos hrpair).1 hmaps
    apply Subtype.ext
    exact congrArg Fin.val hf
  have hc := Fintype.card_le_of_injective F hF
  calc
    _ ≤ ∏ p : I, (roots p.val S).card := by
      simpa only [Fintype.card_coe, Fintype.card_pi, r] using hc
    _ = ∏ p ∈ q.primeFactors, (roots p S).card := by
      change (∏ p : ↑q.primeFactors, (roots p.val S).card) = _
      exact Finset.prod_coe_sort q.primeFactors (fun p => (roots p S).card)

/-- For squarefree `q`, the root count is at most `|S|^ω(q)`. -/
theorem card_roots_squarefree_le (q : ℕ) (hq : Squarefree q) (S : Finset ℕ) :
    (roots q S).card ≤ S.card ^ ω q := by
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (roots p S).card := card_roots_squarefree_le_product q hq S
    _ ≤ ∏ _p ∈ q.primeFactors, S.card := by
      apply Finset.prod_le_prod'
      intro p hp
      exact card_roots_prime_le p (Nat.prime_of_mem_primeFactors hp) S
    _ = _ := by
      rw [Finset.prod_const, ArithmeticFunction.cardDistinctFactors_apply,
        ← List.card_toFinset, Nat.toFinset_factors]

/-- Reduced roots form a subset of all tuple roots. -/
theorem card_reducedRoots_squarefree_le (q h : ℕ) (hq : Squarefree q) (S : Finset ℕ) :
    (reducedRoots q S h).card ≤ S.card ^ ω q := by
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
    (card_roots_squarefree_le q hq S)

#print axioms card_roots_prime_le
#print axioms reduceRoot
#print axioms card_roots_squarefree_le_product
#print axioms card_roots_squarefree_le
#print axioms card_reducedRoots_squarefree_le

end GPY.RootBounds
