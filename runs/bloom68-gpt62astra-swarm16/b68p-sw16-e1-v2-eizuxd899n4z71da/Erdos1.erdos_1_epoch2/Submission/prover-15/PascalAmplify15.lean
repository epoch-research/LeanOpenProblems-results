import Submission.PascalCore1
import Submission.PascalBlockDiag5
import Submission.PascalCofac5
import Submission.LatticeBridge8

/-! # Amplification by blocks of increasing height

The last active block has height larger than all the coordinates before it can
cancel. Adding a row recording total height therefore gives a lattice avoiding
the nonzero ternary vectors. Its maximal minors are small simultaneously.
-/

namespace PascalAmplify15
open Pascal5 Finset Matrix

private theorem square (k : ℕ) : ∃ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ),
    0 < B.det ∧ (B.det : ℝ) ≤ (2:ℝ)^n * (3/4)^k ∧
    ∀ z : Fin n → ℤ, z ≠ 0 → (∀ i, |(B *ᵥ z) i| ≤ 1) → 2 ≤ |∑ i, (B *ᵥ z) i| := by
  classical
  induction k with
  | zero =>
    refine ⟨0, 1, by simp, by simp, ?_⟩
    intro z hz
    exact (hz (funext (fun i => Fin.elim0 i))).elim
  | succ k ih =>
    obtain ⟨n, A, hApos, hAdet, hA⟩ := ih
    obtain ⟨m, _, B, hBpos, hBdet, hB⟩ := PascalCore1.core (n + 2)
    refine ⟨n + m, beside A B, ?_, ?_, ?_⟩
    · rw [det_beside]; exact mul_pos hApos hBpos
    · rw [det_beside, Int.cast_mul, pow_add, pow_succ]
      calc
        _ ≤ ((2:ℝ)^n * (3/4)^k) * (2^m * (3/4)) := by
          exact mul_le_mul hAdet hBdet (by exact_mod_cast hBpos.le) (by positivity)
        _ = _ := by ring
    · intro z hz hs
      have hleft (i : Fin n) : |(A *ᵥ leftPart z) i| ≤ 1 := by
        rw [← leftPart_beside_mulVec]; exact hs _
      have hright (i : Fin m) : |(B *ᵥ rightPart z) i| ≤ 1 := by
        rw [← rightPart_beside_mulVec]; exact hs _
      rw [sum_parts (beside A B *ᵥ z), leftPart_beside_mulVec, rightPart_beside_mulVec]
      by_cases hzero : rightPart z = 0
      · have hleft_ne : leftPart z ≠ 0 := fun hh => hz (zero_of_parts z hh hzero)
        simpa [hzero] using hA (leftPart z) hleft_ne hleft
      · have hbig := hB (rightPart z) hzero hright
        have hsmall : |∑ i, (A *ᵥ leftPart z) i| ≤ (n:ℤ) := calc
          _ ≤ ∑ i, |(A *ᵥ leftPart z) i| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin n, (1:ℤ) := sum_le_sum (fun i _ => hleft i)
          _ = _ := by simp
        have htri := abs_add_le (-(∑ i, (A *ᵥ leftPart z) i))
          ((∑ i, (A *ᵥ leftPart z) i) + (∑ i, (B *ᵥ rightPart z) i))
        rw [neg_add_cancel_left, abs_neg] at htri
        push_cast at hbig
        omega

/-- Arbitrarily small normalized maximal minors, with ternary vectors excluded. -/
theorem small_lattice (k : ℕ) : ∃ (n : ℕ) (K : Matrix (Fin (n+1)) (Fin n) ℤ),
    (∀ z ≠ 0, 2 ≤ ErdosLattice8.ht (K *ᵥ z)) ∧
    ∀ i : Fin (n+1), ((K.submatrix i.succAbove id).det.natAbs : ℝ) / 2^n ≤ (3/4:ℝ)^k := by
  obtain ⟨n,B,hpos,hdet,hsum⟩ := square k
  refine ⟨n,appendSum B,?_,?_⟩
  · intro z hz
    suffices he : ∃ i, (2:ℤ) ≤ |(appendSum B *ᵥ z) i| by
      obtain ⟨i,hi⟩ := he
      have hnat : 2 ≤ ((appendSum B *ᵥ z) i).natAbs := by
        rw [← Int.natCast_natAbs] at hi
        exact_mod_cast hi
      exact hnat.trans (le_sup (f := fun j ↦ ((appendSum B *ᵥ z) j).natAbs) (mem_univ i))
    by_cases hs : ∀ i, |(B *ᵥ z) i| ≤ 1
    · exact ⟨0, by simpa using hsum z hz hs⟩
    · push Not at hs
      obtain ⟨i,hi⟩ := hs
      exact ⟨i.succ, by rw [appendSum_mulVec_succ]; omega⟩
  · intro i
    rw [natAbs_det_minor_appendSum, Nat.cast_natAbs, abs_of_pos hpos]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hdet)

end PascalAmplify15
