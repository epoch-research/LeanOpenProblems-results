import Submission.Core
import Submission.RadixPack
import Submission.RadixGood

/-!
# Buffered mixed-radix lift

The input bits consist of one bit for each original weight and a block of `b` padding
bits for each coordinate. The encoded sum has the original bit count above its radix
digits. Digit `j` adds the original coordinate sum to `m j` times the binary padding
block. The bases are large enough for these sums not to carry, even with all bits set.
-/

namespace DSS
namespace Radix

private abbrev Slot (ι : Type) (r b : ℕ) := ι ⊕ (Fin r × Fin b)

variable {ι : Type} [Fintype ι] {r b : ℕ}

private def base (m : Fin r → ℕ) (b q : ℕ) (j : Fin r) := m j * (2 ^ b + q)

private def count (v : Slot ι r b → ℕ) := ∑ i : ι, v (.inl i)

private def pad (v : Slot ι r b → ℕ) (j : Fin r) :=
  pack (fun _ : Fin b => 2) (fun h => v (.inr (j, h))) 0

private def digit (m : Fin r → ℕ) (u : Fin r → ι → ℕ) (v : Slot ι r b → ℕ) (j : Fin r) :=
  (∑ i, v (.inl i) * u j i) + m j * pad v j

private def liftMap (m : Fin r → ℕ) (u : Fin r → ι → ℕ) : (Slot ι r b → ℕ) →+ ℕ where
  toFun v := pack (base m b (Fintype.card ι)) (digit m u v) (count v)
  map_zero' := by
    have hd : digit m u (0 : Slot ι r b → ℕ) = fun _ => 0 := by
      funext j
      simp [digit, pad]
    simp [hd, count]
  map_add' v w := by
    have hp (j : Fin r) : pad (v + w) j = pad v j + pad w j :=
      pack_add (fun _ : Fin b => 2) (fun h => v (.inr (j, h))) (fun h => w (.inr (j, h))) 0 0
    have hd : digit m u (v + w) = fun j => digit m u v j + digit m u w j := by
      funext j
      simp only [digit, Pi.add_apply, add_mul, Finset.sum_add_distrib, hp, mul_add]
      omega
    have hc : count (v + w) = count v + count w := by simp [count, Finset.sum_add_distrib]
    rw [hd, hc]
    exact pack_add _ _ _ _ _

private theorem digit_lt (m : Fin r → ℕ) (hm : ∀ j, 0 < m j)
    (u : Fin r → ι → ℕ) (hu : ∀ j i, u j i < m j) (v : Slot ι r b → ℕ) (hv : ∀ k, v k ≤ 1)
    (j : Fin r) : digit m u v j < base m b (Fintype.card ι) j := by
  have ho : (∑ i : ι, v (.inl i) * u j i) ≤ Fintype.card ι * m j := calc
    _ ≤ ∑ _i : ι, m j := Finset.sum_le_sum fun i _ => calc
      v (.inl i) * u j i ≤ 1 * u j i := Nat.mul_le_mul_right _ (hv _)
      _ ≤ m j := by simpa using (hu j i).le
    _ = _ := by simp
  have hp : pad v j < 2 ^ b := by
    simpa [pad] using pack_lt (fun _ : Fin b => 2) (fun h => v (.inr (j, h))) 0
      (fun _ => Nat.lt_succ_of_le (hv _))
  calc
    digit m u v j < Fintype.card ι * m j + m j * 2 ^ b :=
      Nat.add_lt_add_of_le_of_lt ho (Nat.mul_lt_mul_of_pos_left hp (hm j))
    _ = _ := by unfold base; ring

private theorem liftMap_inj (m : Fin r → ℕ) (hm : ∀ j, 0 < m j)
    (u : Fin r → ι → ℕ) (hu : ∀ j i, u j i < m j)
    (hinj : ∀ z : ι → ℤ, Small z → (∑ i, z i) = 0 →
      (∀ j, (m j : ℤ) ∣ ∑ i, z i * (u j i : ℤ)) → z = 0)
    (v w : Slot ι r b → ℕ) (hv : ∀ k, v k ≤ 1) (hw : ∀ k, w k ≤ 1)
    (heq : liftMap m u v = liftMap m u w) : v = w := by
  obtain ⟨hd, hc⟩ := pack_inj _ _ _ (digit_lt m hm u hu v hv) (digit_lt m hm u hu w hw) heq
  let z (i : ι) : ℤ := (v (.inl i) : ℤ) - (w (.inl i) : ℤ)
  have hsmall : Small z := by
    intro i
    have hv' := hv (.inl i)
    have hw' := hw (.inl i)
    dsimp [z]
    omega
  have hzero : (∑ i, z i) = 0 := by
    have hc' := congrArg (fun n : ℕ => (n : ℤ)) hc
    simp only [count, Nat.cast_sum] at hc'
    simp only [z, Finset.sum_sub_distrib, hc', sub_self]
  have hdvd (j : Fin r) : (m j : ℤ) ∣ ∑ i, z i * (u j i : ℤ) := by
    refine ⟨(pad w j : ℤ) - (pad v j : ℤ), ?_⟩
    have hj := congrArg (fun n : ℕ => (n : ℤ)) (congrFun hd j)
    simp only [digit, Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hj
    simp only [z, sub_mul, Finset.sum_sub_distrib, mul_sub]
    linarith only [hj]
  have hz := hinj z hsmall hzero hdvd
  have horig (i : ι) : v (.inl i) = w (.inl i) := by
    have h := congrFun hz i
    change (v (.inl i) : ℤ) - (w (.inl i) : ℤ) = 0 at h
    omega
  have hpad (j : Fin r) : pad v j = pad w j := by
    have h := congrFun hd j
    simp only [digit, horig] at h
    exact Nat.eq_of_mul_eq_mul_left (hm j) (Nat.add_left_cancel h)
  funext k
  rcases k with i | ⟨j, h⟩
  · exact horig i
  · have hh := (pack_inj (fun _ : Fin b => 2) (fun l => v (.inr (j, l))) (fun l => w (.inr (j, l)))
        (fun _ => Nat.lt_succ_of_le (hv _)) (fun _ => Nat.lt_succ_of_le (hw _)) (hpad j)).1
    exact congrFun hh h

end Radix

open Radix in
/-- A balanced cyclic-coordinate seed lifts to a set with distinct subset sums. -/
theorem radix_lift {ι : Type} [Fintype ι] (r : ℕ) (m : Fin r → ℕ) (hm : ∀ j, 0 < m j)
    (u : Fin r → ι → ℕ) (hu : ∀ j i, u j i < m j)
    (hinj : ∀ w : ι → ℤ, Small w → (∑ i, w i) = 0 →
      (∀ j, (m j : ℤ) ∣ ∑ i, w i * (u j i : ℤ)) → w = 0) :
    ∃ (A : Finset ℕ) (N : ℕ), Good A N ∧ 0 < N ∧
      N * 2 ^ (Fintype.card ι) ≤ 4 * (∏ j, m j) * 2 ^ A.card := by
  classical
  obtain ⟨b, hb⟩ := exists_buffer (Fintype.card ι) r
  let B := base m b (Fintype.card ι)
  let M := ∏ j, B j
  have hM : 0 < M := Finset.prod_pos fun j _ =>
    Nat.mul_pos (hm j) (by positivity : 0 < 2 ^ b + Fintype.card ι)
  have hN (k : Slot ι r b) : liftMap m u (Pi.single k 1) ≤ 2 * M := by
    have hk (l : Slot ι r b) : (Pi.single k 1 : Slot ι r b → ℕ) l ≤ 1 := by
      simp only [Pi.single_apply]; split <;> decide
    have hc : count (Pi.single k (1 : ℕ)) ≤ 1 := by
      cases k <;> simp [count, Pi.single_apply]
    have ht := pack_lt B _ (count (Pi.single k (1 : ℕ))) (digit_lt m hm u hu (Pi.single k 1) hk)
    exact ht.le.trans (Nat.mul_le_mul_right M (by omega : count (Pi.single k (1 : ℕ)) + 1 ≤ 2))
  obtain ⟨A, hg, hcard⟩ := good_of_bits (liftMap (b := b) m u) (2 * M)
    (liftMap_inj m hm u hu hinj) hN
  refine ⟨A, 2 * M, hg, Nat.mul_pos (by decide) hM, ?_⟩
  have hMeq : M = (∏ j, m j) * (2 ^ b + Fintype.card ι) ^ r := by
    simp [M, B, base, Finset.prod_mul_distrib]
  have hA : A.card = Fintype.card ι + r * b := by simpa [Slot] using hcard
  rw [hA, hMeq]
  calc
    _ ≤ 2 * ((∏ j, m j) * (2 * (2 ^ b) ^ r)) * 2 ^ (Fintype.card ι) := by gcongr
    _ = _ := by rw [pow_add, Nat.mul_comm r b, pow_mul]; ring

end DSS
