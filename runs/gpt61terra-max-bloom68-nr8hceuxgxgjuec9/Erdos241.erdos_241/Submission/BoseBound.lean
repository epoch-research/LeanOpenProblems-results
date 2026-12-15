import Submission.BoseLift
import Submission.Spec

/-!
# Unconditional Bose–Chowla lower bounds for `Erdos241.f`

This file imports the given specification solely for the definition `f`.  The
two admitted conjecture declarations in that specification are never used.
The independent cyclic construction is proved for every prime power and every
`r ≥ 2`, not only for triples.
-/

open Finset

namespace BoseBound

/-- The cyclic Bose–Chowla set exists in `[1,q^r-1]`, for every prime power
`q` and every exponent `r ≥ 2`.  Its `r`-term sum property is modulo `q^r-1`
and includes repeated summands. -/
theorem exists_bose_set {q r : ℕ} (hq : IsPrimePow q) (hr : 2 ≤ r) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 (q^r - 1) ∧ A.card = q ∧
      BoseLift.IsCyclicBr A (q^r - 1) r := by
  classical
  obtain ⟨p, k, hp, hqeq⟩ := (isPrimePow_iff_pow_succ q).mp hq
  subst q
  letI : Fact (Nat.Prime p) := ⟨Nat.prime_iff.mpr hp⟩
  letI : NeZero r := ⟨by omega⟩
  let F := GaloisField p (k + 1)
  let K := FiniteField.Extension F p r
  have hF : Nat.card F = p^(k+1) := GaloisField.card p (k+1) (by omega)
  have hK : Nat.card K = (p^(k+1))^r := by
    rw [FiniteField.natCard_extension, hF]
  have hdim : Module.finrank F K = r := FiniteField.finrank_extension F p r
  obtain ⟨e, he⟩ := BoseCyclic.bose_embedding (F := F) (K := K) hr hdim
  have hM : Nat.card K - 1 ≠ 0 := by
    rw [← Nat.card_units K]
    exact Nat.card_ne_zero.mpr ⟨⟨1⟩, inferInstance⟩
  obtain ⟨A, hsub, hcard, hb⟩ := BoseLift.lift_embedding hM e he
  refine ⟨A, ?_, ?_, ?_⟩
  · simpa only [hK] using hsub
  · simpa only [hF] using hcard
  · simpa only [hK] using hb

/-- A cyclic B_r set in `[1,N]` is admissible for the actual specification. -/
theorem cyclic_card_le_f {A : Finset ℕ} {M N r : ℕ}
    (hsub : A ⊆ Icc 1 N) (hcyc : BoseLift.IsCyclicBr A M r) :
    A.card ≤ Erdos241.f N r := by
  classical
  have hB : ∀ m n : Multiset ℕ, m.card = r → n.card = r →
      (∀ x ∈ m, x ∈ A) → (∀ x ∈ n, x ∈ A) → m.sum = n.sum → m = n := by
    intro m n hm hn hmem hnem heq
    exact hcyc m n hm hn hmem hnem (congrArg (fun x : ℕ => x % M) heq)
  unfold Erdos241.f
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hB⟩)

/-- General Bose–Chowla lower bound for the `f` of the specification. -/
theorem bose_chowla_lower_bound {q r : ℕ} (hq : IsPrimePow q) (hr : 2 ≤ r) :
    q ≤ Erdos241.f (q^r - 1) r := by
  obtain ⟨A, hsub, hcard, hcyc⟩ := exists_bose_set hq hr
  simpa only [hcard] using cyclic_card_le_f hsub hcyc

/-- Monotone-envelope form: any prime-power construction whose cyclic modulus
fits in `[1,N]` already yields a lower bound at `N`. -/
theorem bose_chowla_le_of_pow_le {q r N : ℕ} (hq : IsPrimePow q) (hr : 2 ≤ r)
    (hfit : q^r - 1 ≤ N) : q ≤ Erdos241.f N r := by
  obtain ⟨A, hsub, hcard, hcyc⟩ := exists_bose_set hq hr
  have hsub' : A ⊆ Icc 1 N := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := mem_Icc.mp (hsub ha)
    exact mem_Icc.mpr ⟨ha1, ha2.trans hfit⟩
  simpa only [hcard] using cyclic_card_le_f hsub' hcyc

/-- Requested triple-sum lower bound for every prime power. -/
theorem bose_chowla_three {q : ℕ} (hq : IsPrimePow q) :
    q ≤ Erdos241.f (q^3 - 1) 3 :=
  bose_chowla_lower_bound hq (by decide)

#print axioms exists_bose_set
#print axioms cyclic_card_le_f
#print axioms bose_chowla_lower_bound
#print axioms bose_chowla_le_of_pow_le
#print axioms bose_chowla_three

end BoseBound
