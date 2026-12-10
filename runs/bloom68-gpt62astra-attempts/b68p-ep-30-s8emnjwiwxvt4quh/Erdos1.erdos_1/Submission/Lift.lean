import Submission.Base

/-! Lifting independence by replacing each index with a block. -/

namespace SplitDSS

/-- Restoring the omitted factor gives the full product of the moduli. -/
theorem rest_mul {ι : Type*} [Fintype ι] (q : ι → ℕ) (i : ι) :
    rest q i * q i = ∏ j, q j := by
  classical
  simpa only [rest, Finset.filter_ne'] using
    Finset.prod_erase_mul Finset.univ q (Finset.mem_univ i)

/-- In a relation among the weighted block sums, reduction modulo `q i`
annihilates every other block and leaves a weight coprime to `q i`. -/
private theorem dvd_block_sum {ι : Type*} [Fintype ι] (a q : ι → ℕ) (s : ι → ℤ)
    (hp : Pairwise fun i j => Nat.Coprime (q i) (q j))
    (hc : ∀ i, Nat.Coprime (q i) (a i))
    (hs : ∑ j, (↑(a j * rest q j) : ℤ) * s j = 0) (i : ι) : (q i : ℤ) ∣ s i := by
  classical
  have hrest : Nat.Coprime (q i) (rest q i) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    exact hp (Finset.mem_filter.mp hj).2.symm
  apply ((hc i).mul_right hrest).isCoprime.dvd_of_dvd_mul_left
  have hother : (q i : ℤ) ∣ ∑ j ∈ Finset.univ.erase i, (↑(a j * rest q j) : ℤ) * s j := by
    apply Finset.dvd_sum
    intro j hj
    have hd : q i ∣ rest q j := Finset.dvd_prod_of_mem q
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hj).1.symm⟩)
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hd (a j))) _
  apply (dvd_add_right hother).mp
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), hs]
  exact dvd_zero _

/-- Replacing each entry of an independent family by its scaled block
preserves independence. -/
theorem lift_independent {ι : Type*} [Fintype ι] (a : ι → ℕ) (ha : Independent a)
    (r q : ι → ℕ) (hq : ∀ i, 0 < q i) (hp : Pairwise fun i j => Nat.Coprime (q i) (q j))
    (hc : ∀ i, Nat.Coprime (q i) (a i)) (B : ∀ i, Block (r i) (q i)) :
    Independent (fun x : (Σ i, Fin (r i)) => a x.1 * rest q x.1 * (B x.1).b x.2) := by
  classical
  intro c htri hsum
  let s (i : ι) : ℤ := ∑ j, c ⟨i, j⟩ * ((B i).b j : ℤ)
  have hblocks : ∑ i, (↑(a i * rest q i) : ℤ) * s i = 0 := by
    rw [Fintype.sum_sigma] at hsum
    simpa only [s, Finset.mul_sum, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hsum
  have hreduce (i : ι) : ∃ k : ℤ, Tri k ∧ s i = (q i : ℤ) * k ∧
      (k = 0 → ∀ j, c ⟨i, j⟩ = 0) :=
    (B i).reduce (fun j => c ⟨i, j⟩) (fun j => htri ⟨i, j⟩)
      (dvd_block_sum a q s hp hc hblocks i)
  choose k hk hs htriv using hreduce
  have hscaled : (↑(∏ j, q j) : ℤ) * (∑ i, k i * (a i : ℤ)) = 0 := by
    calc
      _ = ∑ i, (↑(a i * rest q i) : ℤ) * s i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← rest_mul q i, hs i]
        push_cast
        ring
      _ = 0 := hblocks
  have hpos : 0 < ∏ i, q i := Finset.prod_pos fun i _ => hq i
  have hrel : ∑ i, k i * (a i : ℤ) = 0 :=
    (mul_eq_zero.mp hscaled).resolve_left (by exact_mod_cast hpos.ne')
  rintro ⟨i, j⟩
  exact htriv i (ha k hk hrel i) j

end SplitDSS
