import Submission.CoprimeRadices

/-! # Encoding matrix rows with complementary radix products -/

namespace HaarCube

open Matrix

/-- The extra coordinate records the full product, while each column records
its entries with complementary product weights on top of that product. -/
noncomputable def radixRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℤ) (m : ι → ℕ) : Unit ⊕ ι → ℤ :=
  let P := ∏ i, (m i : ℤ)
  fun
    | .inl () => P
    | .inr j => P + ∑ i, (∏ k ∈ Finset.univ.erase i, (m k : ℤ)) * E i j

/-- A relation in the encoded row determines integral quotients of the matrix
image by the individual radices and a relation among those quotients. -/
theorem radix_decode {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℤ) (m : ι → ℕ) (hp : ∀ i, 0 < m i)
    (hc : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (z : Unit ⊕ ι → ℤ) (hz : (∑ j, radixRow E m j * z j) = 0) :
    ∃ k : ι → ℤ, (∀ i, (E *ᵥ (fun j => z (.inr j))) i = (m i : ℤ) * k i) ∧
      z (.inl ()) + (∑ j, z (.inr j)) + (∑ i, k i) = 0 := by
  let P := ∏ i, (m i : ℤ)
  let Q (i : ι) := ∏ k ∈ Finset.univ.erase i, (m k : ℤ)
  let x (j : ι) := z (.inr j)
  let y := E *ᵥ x
  have hswap : (∑ j, (∑ i, Q i * E i j) * x j) = ∑ i, Q i * y i := by
    simp only [Finset.sum_mul, y, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hrow : P * (z (.inl ()) + ∑ j, x j) + (∑ i, Q i * y i) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique] at hz
    change P * z (.inl ()) + (∑ j, (P + ∑ i, Q i * E i j) * x j) = 0 at hz
    simpa only [add_mul, Finset.sum_add_distrib, hswap, ← Finset.mul_sum,
      ← add_assoc, ← mul_add] using hz
  have hd : P ∣ ∑ i, Q i * y i := by
    refine ⟨-(z (.inl ()) + ∑ j, x j), ?_⟩
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_right hrow
  choose k hk using split_moduli m hc y hd
  refine ⟨k, hk, ?_⟩
  have hQ (i : ι) : Q i * (m i : ℤ) = P :=
    Finset.prod_erase_mul _ (fun k => (m k : ℤ)) (Finset.mem_univ i)
  have hzero : P * (z (.inl ()) + (∑ j, x j) + ∑ i, k i) = 0 := by
    rw [mul_add, Finset.mul_sum]
    simpa only [hk, ← mul_assoc, hQ] using hrow
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Int.natCast_ne_zero.mpr (hp i).ne'
  exact (mul_eq_zero.mp hzero).resolve_left hP

/-- Once each modulus dominates all column absolute sums, every entry of the
encoded row has absolute value at most twice the full product. -/
theorem radix_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) :
    ∃ L : ℕ, ∀ m : ι → ℕ, (∀ i, L ≤ m i) → ∀ p,
      (radixRow E m p).natAbs ≤ 2 * ∏ i, m i := by
  let col (j : ι) := ∑ i, (E i j).natAbs
  let L := (Finset.univ.sup col).succ
  have hcol (j : ι) : col j ≤ L :=
    Nat.le_succ_of_le (Finset.le_sup (f := col) (Finset.mem_univ j))
  refine ⟨L, ?_⟩
  intro m hm p
  let P := ∏ i, m i
  let Q (i : ι) := ∏ k ∈ Finset.univ.erase i, m k
  rcases p with ⟨⟩ | j
  · simpa only [radixRow, ← Nat.cast_prod, Int.natAbs_natCast, two_mul] using Nat.le_add_right P P
  · have hQ (i : ι) : L * Q i ≤ P := calc
      L * Q i ≤ m i * Q i := Nat.mul_le_mul_right _ (hm i)
      _ = P := Finset.mul_prod_erase _ m (Finset.mem_univ i)
    have hweighted : (∑ i, Q i * (E i j).natAbs) ≤ P := by
      refine Nat.le_of_mul_le_mul_left (c := L) ?_ (Nat.succ_pos _)
      calc
        L * (∑ i, Q i * (E i j).natAbs) = ∑ i, (L * Q i) * (E i j).natAbs := by
          simp only [Finset.mul_sum, mul_assoc]
        _ ≤ ∑ i, P * (E i j).natAbs := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hQ i)
        _ = P * col j := by simp only [col, Finset.mul_sum]
        _ ≤ P * L := Nat.mul_le_mul_left _ (hcol j)
        _ = L * P := mul_comm _ _
    have hsum : (∑ i, (Q i : ℤ) * E i j).natAbs ≤ P := by
      refine (Int.natAbs_sum_le Finset.univ _).trans ?_
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hweighted
    calc
      (radixRow E m (.inr j)).natAbs = ((P : ℤ) + ∑ i, (Q i : ℤ) * E i j).natAbs := by
        simp only [radixRow, P, Q, Nat.cast_prod]
      _ ≤ (P : ℤ).natAbs + (∑ i, (Q i : ℤ) * E i j).natAbs := Int.natAbs_add_le _ _
      _ ≤ P + P := Nat.add_le_add (Int.natAbs_natCast P).le hsum
      _ = 2 * P := (two_mul P).symm

end HaarCube
