import FormalConjecturesUtil

/-! # An energy bound for a residue bucket of pairwise sums -/

namespace Erdos126

/-- If distinct members of a bucket contribute at least `T` energy at a distinguished
prime, while all their prime-energies add to a nonpositive value and the total energy at
each other prime is at least `-B.card * L`, then the bucket is small. -/
theorem aggregate_bucket6 {B S : Finset ℕ} {p : ℕ} {L T : ℝ} (K : ℕ × ℕ → ℕ → ℝ)
    (hp : p ∈ S) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hedge : ∀ z ∈ B.offDiag, ∑ q ∈ S, K z q ≤ 0)
    (hpedge : ∀ z ∈ B.offDiag, T ≤ K z p)
    (henergy : ∀ q ∈ S, q ≠ p → -(B.card : ℝ) * L ≤ ∑ z ∈ B.offDiag, K z q) :
    (B.card : ℝ) * T ≤ T + S.card * L := by
  classical
  have hall : ∑ q ∈ S, ∑ z ∈ B.offDiag, K z q ≤ 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_nonpos hedge
  have hrem := Finset.sum_le_sum (s := S.erase p) (f := fun _ ↦ -(B.card : ℝ) * L)
    (g := fun q ↦ ∑ z ∈ B.offDiag, K z q)
    (fun q hq ↦ henergy q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1)
  have hkey := Finset.sum_le_sum hpedge
  simp only [Finset.sum_const, nsmul_eq_mul] at hrem hkey
  rw [← Finset.add_sum_erase S (fun q ↦ ∑ z ∈ B.offDiag, K z q) hp] at hall
  have hbr : (S.erase p).card ≤ S.card := Finset.card_le_card (Finset.erase_subset p S)
  have hneg : -(B.card : ℝ) * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hL
  have hrem' := mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hbr : ((S.erase p).card:ℝ) ≤ S.card) hneg
  by_cases hz : B.card = 0
  · rw [hz]; simp only [Nat.cast_zero, zero_mul]; exact add_nonneg hT (mul_nonneg (Nat.cast_nonneg _) hL)
  have hB : (1:ℕ) ≤ B.card := Nat.one_le_iff_ne_zero.mpr hz
  have hcard := Nat.mul_le_mul_left B.card hB
  simp only [Nat.mul_one] at hcard
  rw [Finset.offDiag_card, Nat.cast_sub hcard, Nat.cast_mul] at hkey
  have hpos : 0 < (B.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  nlinarith only [hall, hrem, hkey, hrem']

end Erdos126
