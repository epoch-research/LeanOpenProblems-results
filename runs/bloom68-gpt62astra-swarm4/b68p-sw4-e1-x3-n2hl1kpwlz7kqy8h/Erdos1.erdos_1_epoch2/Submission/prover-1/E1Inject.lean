import Submission.E1Row
import Submission.E1Carry
import Submission.E1Digits

/-! # Injectivity of all subset sums of the signed block row -/
namespace SumDistinctCycle
open Finset

private theorem weighted_sum_sub {M : ℕ} (p : Params M) (j : ℕ) (hj : j < p.m) (z : Pos → ℤ) :
    (∑ i ∈ range (p.L j), z ⟨j,i⟩ * weight p ⟨j,i⟩) =
      (scale p.R j : ℤ) * bin (p.L j) (fun i => z ⟨j,i⟩) -
      (scale p.R (j+1) : ℤ) * trans M (p.L j) (fun i => z ⟨j,i⟩) := by
  simp only [weight, hj, if_true, bin, trans, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _; ring

private theorem weighted_sum_last {M : ℕ} (p : Params M) (z : Pos → ℤ) :
    (∑ i ∈ range (p.L p.m), z ⟨p.m,i⟩ * weight p ⟨p.m,i⟩) =
      (scale p.R p.m : ℤ) * bin (p.L p.m) (fun i => z ⟨p.m,i⟩) +
        ((M:ℤ)-1) * trans M (p.L p.m) (fun i => z ⟨p.m,i⟩) := by
  simp only [weight, lt_irrefl, if_false, bin, trans, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro i _; ring

theorem row_injective {M : ℕ} (hM : 2 ≤ M) (p : Params M) (z : Pos → ℤ)
    (hz : ∀ u ∈ positions p, |z u| ≤ 1) (hrel : (∑ u ∈ positions p, z u * weight p u) = 0) :
    ∀ u ∈ positions p, z u = 0 := by
  let U := fun j => bin (p.L j) (fun i => z ⟨j,i⟩)
  let V := fun j => trans M (p.L j) (fun i => z ⟨j,i⟩)
  have hzi (j : ℕ) (hj : j ≤ p.m) : ∀ i < p.L j, |z ⟨j,i⟩| ≤ 1 :=
    fun i hi => hz ⟨j,i⟩ ((mem_positions p j i).2 ⟨hj,hi⟩)
  have heq : (∑ j ∈ range p.m, ((scale p.R j : ℤ)*U j - (scale p.R (j+1) : ℤ)*V j)) +
      (scale p.R p.m : ℤ)*U p.m + ((M:ℤ)-1)*V p.m = 0 := by
    rw [positions, sum_sigma, sum_range_succ] at hrel
    rw [add_assoc]
    convert hrel using 1
    congr 1
    · apply sum_congr rfl; intro j hj; exact (weighted_sum_sub p j (mem_range.mp hj) z).symm
    · exact (weighted_sum_last p z).symm
  have h0 := carry_unique hM p U V
    (fun j hj => block_bounds hM _ (hzi j hj))
    (fun j hj => (block_approx hM _ (hzi j hj)).trans (by exact_mod_cast p.hE j hj))
    (fun j hj => block_monotone hM _ (hzi j hj)) heq
  intro ⟨j,i⟩ hmem
  obtain ⟨hj,hi⟩ := (mem_positions p j i).1 hmem
  exact block_injective _ (hzi j hj) (h0 j hj) i hi

end SumDistinctCycle
