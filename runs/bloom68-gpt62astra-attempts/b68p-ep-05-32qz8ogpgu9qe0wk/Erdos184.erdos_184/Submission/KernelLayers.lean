import Submission.KernelPrice

/-! Prefixes of vertex covers and suffixes of edge budgets. -/
namespace EG184.Kernel
open Finset

def pre {l : ℕ} (S : Fin l → Block) (j : Fin l) := (univ.filter (· ≤ j)).biUnion S
def suf {l : ℕ} (H : Fin l → ES) (j : Fin l) := (univ.filter (j ≤ ·)).biUnion H

lemma pre_le {l : ℕ} {S : Fin l → Block} {q : Fin l → ℕ} {B : ℕ} (j : Fin l)
    (hsep : ∀ i j, i < j → 2*q j ≤ q i) (h : ∀ i, (S i).card * (q i)^3 ≤ B) :
    (pre S j).card * (q j)^3 ≤ 2*B := by
  let I := univ.filter (· ≤ j)
  calc
    _ ≤ (∑ i ∈ I, (S i).card) * (q j)^3 := Nat.mul_le_mul_right _ card_biUnion_le
    _ ≤ _ := sum_inverse I (fun i => (q i)^3) _ B ((q j)^3) (by
      intro i k hik; have hle := Nat.pow_le_pow_left (hsep _ _ hik) 3
      rw [mul_pow] at hle; norm_num at hle; omega) (fun i _ => h i) (by
      intro i hi; rcases (mem_filter.mp hi).2.lt_or_eq with h | rfl
      · exact Nat.pow_le_pow_left (by have := hsep i j h; omega) _
      · exact le_rfl)

lemma suf_le {l : ℕ} {H : Fin l → ES} {q : Fin l → ℕ} {B : ℕ} (j : Fin l)
    (hsep : ∀ i j, i < j → 2*q j ≤ q i) (h : ∀ i, (H i).card ≤ B*q i) :
    (suf H j).card ≤ (2*B)*q j := by
  let I := univ.filter (j ≤ ·)
  have hs := sum_prices I q (q j) hsep (by
    intro i hi; rcases (mem_filter.mp hi).2.lt_or_eq with h | rfl
    · have := hsep j i h; omega
    · exact le_rfl)
  calc
    _ ≤ ∑ i ∈ I, (H i).card := card_biUnion_le
    _ ≤ ∑ i ∈ I, B*q i := sum_le_sum fun i _ => h i
    _ = B*(∑ i ∈ I, q i) := (mul_sum ..).symm
    _ ≤ B*(2*q j) := Nat.mul_le_mul_left B hs
    _ = _ := by ring

lemma all_covers_le {l : ℕ} {S : Fin l → Block} {q : Fin l → ℕ} {B p : ℕ}
    (hp : 2 ≤ p) (hmin : ∀ i, p ≤ q i) (hsep : ∀ i j, i < j → 2*q j ≤ q i)
    (h : ∀ i, (S i).card*(q i)^3 ≤ B) : (univ.biUnion S).card*p ≤ 2*B := by
  apply (Nat.mul_le_mul_right p card_biUnion_le).trans
  apply sum_inverse _ q _ _ _ hsep _ (fun i _ => hmin i)
  intro i _; apply le_trans _ (h i); apply Nat.mul_le_mul_left
  have hpos : 0 < q i := by have := hmin i; omega
  simpa using Nat.pow_le_pow_right hpos (by decide : 1 ≤ 3)

end EG184.Kernel
