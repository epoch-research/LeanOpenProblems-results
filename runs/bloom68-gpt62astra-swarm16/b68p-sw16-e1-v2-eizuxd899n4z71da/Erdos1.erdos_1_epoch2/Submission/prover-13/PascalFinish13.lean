import Submission.PascalCore1
import Submission.PascalBlockDiag5
import Submission.PascalCofac5
import Submission.End13

/-! # Pascal block amplification and the distinct-subset-sums counterexamples -/

namespace PascalFinish13
open Finset Matrix Pascal5

/-- Either a coordinate of a nonzero lattice point has magnitude bigger than one,
    or its coordinate sum has magnitude at least two. -/
private def Good {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ z ≠ 0, (∀ i, |(A *ᵥ z) i| ≤ 1) → 2 ≤ |∑ i, (A *ᵥ z) i|

/-- Adjoining a Pascal block with sum threshold `n+2` preserves `Good`, because
    no short point in the previous `n` coordinates can cancel that sum. -/
private theorem good_beside {n m} (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hA : Good A) (hB : ∀ z ≠ 0, (∀ i, |(B *ᵥ z) i| ≤ 1) → (n:ℤ)+2 ≤ |∑ i, (B *ᵥ z) i|) :
    Good (beside A B) := by
  intro z hz hs
  have hl (i) : |(A *ᵥ leftPart z) i| ≤ 1 := by
    rw [← leftPart_beside_mulVec A B z]; exact hs (Fin.castAdd m i)
  have hr (i) : |(B *ᵥ rightPart z) i| ≤ 1 := by
    rw [← rightPart_beside_mulVec A B z]; exact hs (Fin.natAdd n i)
  rw [sum_parts (beside A B *ᵥ z)]; simp only [leftPart_beside_mulVec, rightPart_beside_mulVec]
  by_cases h0 : rightPart z = 0
  · have hne : leftPart z ≠ 0 := fun he ↦ hz (zero_of_parts z he h0)
    simpa [h0] using hA (leftPart z) hne hl
  · have hb := hB (rightPart z) h0 hr
    have ha : |∑ i, (A *ᵥ leftPart z) i| ≤ (n:ℤ) := calc
      _ ≤ ∑ i, |(A *ᵥ leftPart z) i| := abs_sum_le_sum_abs _ univ
      _ ≤ ∑ _i : Fin n, (1:ℤ) := sum_le_sum fun i _ ↦ hl i
      _ = _ := by simp
    have hh := abs_sub_abs_le_abs_sub (∑ i, (B *ᵥ rightPart z) i) (-(∑ i, (A *ᵥ leftPart z) i))
    rw [abs_neg, sub_neg_eq_add, add_comm] at hh
    omega

private theorem amplify (k : ℕ) : ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
    0 < A.det ∧ (A.det : ℝ) ≤ 2^n*(3/4:ℝ)^k ∧ Good A := by
  induction k with
  | zero =>
    refine ⟨0, 1, by simp, by simp, ?_⟩
    intro z hz; exact False.elim (hz (Subsingleton.elim _ _))
  | succ k ih =>
    obtain ⟨n,A,ha,hdet,hA⟩ := ih
    obtain ⟨m,_,B,hb,hdet',hB⟩ := PascalCore1.core (n+2)
    refine ⟨n+m,beside A B, by simp only [det_beside]; exact mul_pos ha hb, ?_, ?_⟩
    · calc ((beside A B).det : ℝ) = (A.det:ℝ)*B.det := by simp
           _ ≤ (2^n*(3/4:ℝ)^k) * (2^m*(3/4:ℝ)) :=
             mul_le_mul hdet hdet' (by exact_mod_cast hb.le) (by positivity)
           _ = _ := by rw [pow_add, pow_succ]; ring
    · exact good_beside A B hA (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hB)

/-- Lattices of minimum height two with maximal minors `o(2^n)`, used for dyadic lifting. -/
theorem lattices (C : ℝ) (hC : 0 < C) : ∃ (n : ℕ) (K : Matrix (Fin (n+1)) (Fin n) ℤ),
    (∀ v ≠ 0, 2 ≤ ErdosLattice8.ht (K *ᵥ v)) ∧
    ∀ i : Fin (n+1), ((K.submatrix i.succAbove id).det.natAbs : ℝ) / 2^n < C := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hC (by norm_num : (3/4:ℝ)<1)
  obtain ⟨n,A,ha,hdet,hA⟩ := amplify k
  refine ⟨n, appendSum A, ?_, ?_⟩
  · intro v hv
    by_contra! hlt
    have hs (i : Fin (n+1)) : |(appendSum A *ᵥ v) i| ≤ 1 := by
      have h := Finset.le_sup (f := fun i ↦ ((appendSum A *ᵥ v) i).natAbs) (mem_univ i)
      change _ ≤ ErdosLattice8.ht (appendSum A *ᵥ v) at h
      rw [← Int.natCast_natAbs]; omega
    have hb := hA v hv (fun i ↦ hs i.succ)
    have hh := hs 0
    simp only [appendSum_mulVec_zero] at hh
    omega
  · intro i
    rw [natAbs_det_minor_appendSum, Nat.cast_natAbs, abs_of_pos ha]
    exact ((div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hdet)).trans_lt hk

end PascalFinish13
