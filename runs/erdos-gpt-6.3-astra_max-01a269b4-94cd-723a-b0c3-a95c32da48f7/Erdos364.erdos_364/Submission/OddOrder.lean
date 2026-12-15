import Submission.Order
import Mathlib.Data.Nat.Prime.Infinite

/-! An unconditional odd-valuation witness in each odd squarefree order. -/
open Nat

namespace Erdos364
namespace Binary

lemma Witness.odd_fermat {a q : ℕ} {s : Finset ℕ} {b : Bool}
    (w : Witness a s b q) (hs : Valid s) (ha : 1 < a) (hn : q ∉ s) :
    ¬q ∣ a ∧ Odd ((a ^ (q - 1) - 1).factorization q) := by
  have hq := w.prime
  have h3 := w.mod4
  have ht := Nat.one_lt_pow hs.pos.ne' (Nat.one_lt_pow (by decide : 2 ≠ 0) ha)
  have hd : q ∣ (a ^ 2) ^ expo s - 1 := w.occurs
  have hqa : ¬ q ∣ a := by
    intro h
    have hm := (Nat.modEq_iff_dvd' ht.le).mpr hd
    exact hq.not_dvd_one ((hm.dvd_iff (dvd_refl q)).mpr
      ((h.trans (dvd_pow_self a (by decide : 2 ≠ 0))).trans (dvd_pow_self _ hs.pos.ne')))
  have hf : q ∣ a ^ (q - 1) - 1 := Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card hq (hq.coprime_iff_not_dvd.mpr hqa).symm)
  have h1 : 1 < a ^ (q - 1) := Nat.one_lt_pow (by omega) ha
  have hm : ¬ q ∣ q - 1 := fun h ↦ by
    have := Nat.eq_zero_of_dvd_of_lt h (by omega : q - 1 < q)
    omega
  have hn' : ¬q ∣ 2 * expo s := fun h ↦ (hq.dvd_mul.mp h).elim
    (fun e ↦ by have := Nat.le_of_dvd (by decide : 0 < 2) e; omega) (hs.not_dvd hq hn)
  refine ⟨hqa, ?_⟩
  rw [← val_lift h1 hf hn', ← pow_mul, Nat.mul_comm, pow_mul, pow_mul a 2, val_lift ht hd hm]
  exact w.top_odd ha hs hn

lemma odd_witness {a : ℕ} (ha : a % 4 = 2) {s : Finset ℕ} (hs : Valid s)
    (hne : s.Nonempty) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ ¬q ∣ a ∧ Odd ((a ^ (q - 1) - 1).factorization q) ∧
      2 * expo s ∣ q - 1 ∧ ∀ j : ℕ, q ∣ (a ^ 2) ^ j - 1 ↔ expo s ∣ j := by
  obtain ⟨q,hn,b,w⟩ := external hs ha hne
  have ha' : 1 < a := by omega
  obtain ⟨hqa,ho⟩ := w.odd_fermat hs ha' hn
  have hq3 := w.mod4
  have he := (w.order_iff hs hn _).mp (w.fermat hs ha')
  exact ⟨q,w.prime,hq3,hqa,ho,(Nat.coprime_two_right.mpr hs.odd).symm.mul_dvd_of_dvd_of_dvd
    (by omega) he,w.order_iff hs hn⟩

lemma support_of_odd_squarefree {d : ℕ} (hd : Squarefree d) (ho : Odd d) :
    expo (oddSupport d) = d := by
  have hn : 2 ∉ d.primeFactors := fun h ↦ Nat.not_even_iff_odd.mpr ho
    (even_iff_two_dvd.mpr (mem_primeFactors.mp h).2.1)
  rw [expo, oddSupport, Finset.erase_eq_of_notMem hn, Nat.prod_primeFactors_of_squarefree hd]

end Binary

/-- Every odd squarefree order bigger than one has a prime in the class 3 modulo 4
    with odd Fermat valuation. No powerfulness hypothesis is used here. -/
theorem odd_valuation_exact_order {a d : ℕ} (ha : a % 4 = 2) (hd : Squarefree d)
    (ho : Odd d) (h1 : 1 < d) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ ¬q ∣ a ∧ Odd ((a ^ (q - 1) - 1).factorization q) ∧
      2 * d ∣ q - 1 ∧ ∀ j : ℕ, q ∣ (a ^ 2) ^ j - 1 ↔ d ∣ j := by
  have he := Binary.support_of_odd_squarefree hd ho
  have hn : (oddSupport d).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h,Binary.expo,Finset.prod_empty] at he
    omega
  have h := Binary.odd_witness ha (Binary.valid_oddSupport d) hn
  rwa [he] at h

/-- Within each of these progressions there are arbitrarily large primes at which
    the Fermat congruence either fails modulo the square or holds modulo the cube. -/
theorem odd_order_dichotomy {a d : ℕ} (ha : a % 4 = 2) (hd : Squarefree d)
    (ho : Odd d) (N : ℕ) :
    ∃ q : ℕ, N < q ∧ q % 4 = 3 ∧ 2 * d ∣ q - 1 ∧ (NonWieferich a q ∨ CubePrime a q) := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (N + 3)
  let s := insert p (oddSupport d)
  have hs : Binary.Valid s := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | h
    · exact ⟨hpr,hpr.odd_of_ne_two (by omega)⟩
    · exact Binary.valid_oddSupport d r h
  obtain ⟨q,hq,hq3,hqa,he,hdiv,_⟩ := Binary.odd_witness ha hs (Finset.insert_nonempty ..)
  have hps : p ∣ Binary.expo s := Finset.dvd_prod_of_mem id (Finset.mem_insert_self ..)
  have hd' : d ∣ Binary.expo s := by
    nth_rw 1 [← Binary.support_of_odd_squarefree hd ho]
    exact Binary.expo_dvd (Finset.subset_insert ..)
  have hle := Nat.le_of_dvd (by omega : 0 < q - 1)
    ((dvd_mul_of_dvd_right hps 2).trans hdiv)
  refine ⟨q,by omega,hq3,(Nat.mul_dvd_mul_left _ hd').trans hdiv,?_⟩
  by_cases h : q ^ 2 ∣ a ^ (q - 1) - 1
  · have ht : 1 < a ^ (q - 1) := Nat.one_lt_pow (by omega) (by omega)
    have hz : a ^ (q - 1) - 1 ≠ 0 := by omega
    refine Or.inr ⟨hq,?_⟩
    rw [hq.pow_dvd_iff_le_factorization hz] at h ⊢
    rw [Nat.odd_iff] at he
    omega
  · exact Or.inl ⟨hq,hqa,h⟩

end Erdos364
