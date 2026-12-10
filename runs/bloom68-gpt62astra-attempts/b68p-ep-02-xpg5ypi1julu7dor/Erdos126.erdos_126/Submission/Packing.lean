import Submission.Deep
import Submission.Height
import Submission.Local
import Submission.Tail

/-! # Bounding a set by the prime support of its off-diagonal sums -/

namespace Erdos126

open Finset

/-- Cover the positive elements by two families of prime-power congruence classes.
Each family is indexed by the primes in `S`, and each class has size `O(S.card^2)`. -/
private theorem positive_card_bound (E S : Finset ℕ) (hE : ∀ b ∈ E, 0 < b)
    (hm : 257 ≤ E.card) (hsupp : ∀ b ∈ E, ∀ c ∈ E, b ≠ c → (b+c).primeFactors ⊆ S)
    (hprime : ∀ q ∈ S, Nat.Prime q) : E.card ≤ 2 * (S.card * (1 + 4*S.card^2)) := by
  classical
  obtain ⟨H, x, z, hx, hz, h16, hheight, hcover⟩ := height_cover E hE hm
  let Good (p h : ℕ) : Prop := 0 < h ∧ H ≤ p ^ (4*S.card*h)
  let B (a p : ℕ) := E.filter fun y => ∃ h, Good p h ∧ p^((2*a).factorization p + h) ∣ a+y
  have hbound (a : ℕ) (ha : a ∈ E) (p : ℕ) (hp : p ∈ S) :
      (B a p).card ≤ 1 + 4*S.card^2 := by
    by_cases hne : (B a p).Nonempty
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨k, hk, _⟩ := (mem_filter.mp hy).2
      have hex : ∃ j : ℕ, Good p j := ⟨k, hk⟩
      let h := Nat.find hex
      have hh : Good p h := Nat.find_spec hex
      have hsub : B a p ⊆ E := filter_subset _ _
      have hpos : ∀ b ∈ B a p, 0 < b := fun b hb => hE b (hsub hb)
      apply tail_bound (B a p) S a p h H (hprime p hp) hp (hE a ha) hh.1 hpos
      · exact fun b hb c hc => hsupp b (hsub hb) c (hsub hc)
      · intro q hq
        exact local_bound _ q H (hprime q hq) hpos
          (fun b hb c hc _ => hheight b (hsub hb) c (hsub hc))
      · exact hprime
      · omega
      · exact hh.2
      · intro b hb
        obtain ⟨i, hi, hdvd⟩ := (mem_filter.mp hb).2
        have hle : h ≤ i := Nat.find_min' hex hi
        exact (pow_dvd_pow p (Nat.add_le_add_left hle _)).trans hdvd
    · simp [not_nonempty_iff_eq_empty.mp hne]
  have hfar_mem (a : ℕ) (ha : a ∈ E) (y : ℕ) (hy : y ∈ E)
      (hfar : H ≤ ((a+y) / Nat.gcd a y)^2) : y ∈ S.biUnion (B a) := by
    have hne : a ≠ y := by
      rintro rfl
      have hdiag : (a+a) / Nat.gcd a a = 2 := by
        rw [Nat.gcd_self, ← two_mul, Nat.mul_div_cancel _ (hE a ha)]
      rw [hdiag] at hfar
      omega
    obtain ⟨p, hp, h, hh, hpow, hdvd⟩ := exists_deep S a y H (hE a ha) (hE y hy) h16 hfar
      (hsupp a ha y hy hne)
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hy, h, ⟨hh, hpow⟩, hdvd⟩⟩
  have hsub : E ⊆ S.biUnion (B x) ∪ S.biUnion (B z) := by
    intro y hy
    rcases hcover y hy with h | h
    · exact mem_union_left _ (hfar_mem x hx y hy h)
    · exact mem_union_right _ (hfar_mem z hz y hy h)
  have hcard (a : ℕ) (ha : a ∈ E) := card_biUnion_le_card_mul S (B a) _ (hbound a ha)
  calc
    E.card ≤ (S.biUnion (B x) ∪ S.biUnion (B z)).card := card_le_card hsub
    _ ≤ (S.biUnion (B x)).card + (S.biUnion (B z)).card := card_union_le ..
    _ ≤ _ := by have := hcard x hx; have := hcard z hz; omega

/-- A polynomial bound uniform in the sizes of the elements themselves. -/
theorem polynomial_bound (A : Finset ℕ) (hm : 258 ≤ A.card) :
    A.card ≤ 11 * (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card ^ 3 := by
  let E := A.erase 0
  let P := ∏ bc ∈ A.offDiag, (bc.1 + bc.2)
  let S := P.primeFactors
  change A.card ≤ 11 * S.card ^ 3
  have hP : P ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro bc hbc
    have hne := (mem_offDiag.mp hbc).2.2
    omega
  have hcard : A.card - 1 ≤ E.card := pred_card_le_card_erase
  have hpos : ∀ b ∈ E, 0 < b := fun _ hb => Nat.pos_of_ne_zero (ne_of_mem_erase hb)
  have hbound := positive_card_bound E S hpos (by omega) (by
    intro b hb c hc hne
    apply Nat.primeFactors_mono _ hP
    exact dvd_prod_of_mem (fun bc : ℕ × ℕ => bc.1 + bc.2)
      (mem_offDiag.mpr ⟨mem_of_mem_erase hb, mem_of_mem_erase hc, hne⟩ : (b,c) ∈ A.offDiag))
    (fun _ hq => Nat.prime_of_mem_primeFactors hq)
  have hs : 0 < S.card := by
    by_contra h
    have hz : S.card = 0 := by omega
    rw [hz, Nat.zero_mul, Nat.mul_zero] at hbound
    omega
  have hs₁ : 1 ≤ S.card^3 := Nat.pow_pos hs
  have hs₃ : S.card ≤ S.card^3 := by
    simpa using Nat.pow_le_pow_right hs (by decide : 1 ≤ 3)
  have hpoly : 2 * (S.card * (1 + 4*S.card^2)) = 2*S.card + 8*S.card^3 := by ring
  omega

end Erdos126
