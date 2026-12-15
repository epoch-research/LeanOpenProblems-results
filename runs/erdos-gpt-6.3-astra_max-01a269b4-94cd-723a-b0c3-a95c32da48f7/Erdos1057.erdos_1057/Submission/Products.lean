import FormalConjecturesForMathlib.NumberTheory.Carmichael

/-!
# Carmichael products

The sufficient direction of Korselt's criterion in the form used for products
of distinct primes, and an injective construction with fixed extra factors.
-/

namespace Erdos1057
open Finset

/-- If a product of distinct primes is one modulo each of their predecessors,
then it is Carmichael, as long as it has at least two factors. -/
theorem carmichael_prod {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) (hs : 2 ≤ S.card)
    (hd : ∀ p ∈ S, p - 1 ∣ (∏ q ∈ S, q) - 1) : IsCarmichael (∏ q ∈ S, q) := by
  have hf := Nat.primeFactors_prod h
  have hcomp : ¬ (∏ q ∈ S, q).Prime := by
    intro hp
    rw [hp.primeFactors] at hf
    rw [← hf, card_singleton] at hs
    omega
  have hpos : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (h q hq).pos
  have hone : (∏ q ∈ S, q) ≠ 1 := by
    intro he
    rw [he, Nat.primeFactors_one] at hf
    simp [← hf] at hs
  intro b hb hc
  refine ⟨?_, hcomp, by omega⟩
  apply prod_primes_dvd _ (fun q hq => (h q hq).prime)
  intro p hp
  have hdvd : p ∣ ∏ q ∈ S, q := dvd_prod_of_mem (fun q => q) hp
  have hm := Nat.ModEq.pow_totient (hc.of_dvd_left hdvd).symm
  rw [Nat.totient_prime (h p hp)] at hm
  obtain ⟨r, hr⟩ := hd p hp
  rw [hr, pow_mul]
  apply Nat.ModEq.dvd'
  simpa only [one_pow] using (hm.pow r).symm

/-- Each subset giving the desired congruence supplies a distinct Carmichael
number, even with the same correcting primes `Q` used for all of them. -/
theorem products_supply {P Q : Finset ℕ} {k X A M : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X ∧ p - 1 ∣ M)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p - 1 ∣ M) (hd : Disjoint Q P)
    (hk : 2 ≤ k) (hA : A = ∏ q ∈ Q, q) :
    ∃ C : Finset ℕ, C.card = ((P.powersetCard k).filter fun S ↦
        A * (∏ p ∈ S, p) ≡ 1 [MOD M]).card ∧
      ∀ n ∈ C, IsCarmichael n ∧ n ≤ A * X ^ k := by
  let T := (P.powersetCard k).filter fun S ↦ A * (∏ p ∈ S, p) ≡ 1 [MOD M]
  let f := fun S : Finset ℕ ↦ A * (∏ p ∈ S, p)
  have sub {S : Finset ℕ} (hS : S ∈ T) := (mem_powersetCard.mp (mem_filter.mp hS).1).1
  have hp {S : Finset ℕ} (hS : S ∈ T) : ∀ p ∈ S, p.Prime :=
    fun p h => (hP p (sub hS h)).1
  refine ⟨T.image f, card_image_iff.mpr ?_, ?_⟩
  · have hApos : 0 < A := hA.symm ▸ prod_pos fun q hq => (hQ q hq).1.pos
    intro S hS R hR heq
    have e : (∏ p ∈ S, p) = ∏ p ∈ R, p := Nat.mul_left_cancel hApos heq
    exact (Nat.primeFactors_prod (hp hS)).symm.trans <|
      (congrArg Nat.primeFactors e).trans (Nat.primeFactors_prod (hp hR))
  · intro n hn
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hn
    have hs := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    constructor
    · have hprod : (∏ p ∈ Q ∪ S, p) = f S := by
        rw [prod_union (Disjoint.mono_right (sub hS) hd), ← hA]
      have hdiv : M ∣ f S - 1 := (mem_filter.mp hS).2.symm.dvd'
      rw [← hprod] at hdiv ⊢
      apply carmichael_prod _ (hk.trans <| hs ▸ card_le_card (subset_union_right (s₁ := Q)))
      · intro p h
        rcases mem_union.mp h with h | h
        · exact (hQ p h).2.trans hdiv
        · exact (hP p (sub hS h)).2.2.trans hdiv
      · intro p h
        exact (mem_union.mp h).elim (fun h => (hQ p h).1) (hp hS p)
    · exact Nat.mul_le_mul_left A (hs ▸ prod_le_pow_card S id X
        (fun p h => (hP p (sub hS h)).2.1))

end Erdos1057
