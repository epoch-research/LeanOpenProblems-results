import Submission.PascalCore1
import Submission.PascalBlockDiag5
import Submission.PascalCofac5
import Submission.LatticeBridge8
import Submission.Final14

/-!
# From Pascal blocks to counterexamples

Adjoining successively taller blocks makes the determinant ratios multiply,
while preventing cancellation in the sum of the coordinates of a short point.
The sum row then turns that noncancellation into an ordinary lattice minimum.
-/

namespace PascalCounterexample
open Matrix Finset Pascal5

private def guarded {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ z : Fin n → ℤ, z ≠ 0 → (∀ i, |(B *ᵥ z) i| ≤ 1) → 2 ≤ |∑ i, (B *ᵥ z) i|

private theorem blocks (k : ℕ) : ∃ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ),
    0 < B.det ∧ (B.det : ℝ) ≤ (2:ℝ)^n * (3/4:ℝ)^k ∧ guarded B := by
  induction k with
  | zero =>
    refine ⟨0, 1, by simp, by simp, ?_⟩
    intro z hz
    exact (hz (Subsingleton.elim _ _)).elim
  | succ k ih =>
    obtain ⟨n,A,hA,hAd,hguard⟩ := ih
    obtain ⟨m,_,B,hB,hBd,hbig⟩ := PascalCore1.core (n+2)
    refine ⟨n+m,beside A B,by simpa using (mul_pos hA hB),?_,?_⟩
    · rw [det_beside, Int.cast_mul, pow_add, pow_succ (3/4 : ℝ)]
      have hb0 : (0:ℝ) ≤ B.det := by exact_mod_cast hB.le
      have h := mul_le_mul hAd hBd hb0 (by positivity)
      linarith only [h]
    · intro z hz hs
      have hl : ∀ i, |(A *ᵥ leftPart z) i| ≤ 1 := by
        intro i
        rw [← leftPart_beside_mulVec A B z]; exact hs (Fin.castAdd m i)
      have hr : ∀ i, |(B *ᵥ rightPart z) i| ≤ 1 := by
        intro i
        rw [← rightPart_beside_mulVec A B z]; exact hs (Fin.natAdd n i)
      rw [sum_parts (beside A B *ᵥ z), leftPart_beside_mulVec, rightPart_beside_mulVec]
      by_cases hzero : rightPart z = 0
      · simp only [hzero, mulVec_zero, Pi.zero_apply, sum_const_zero, add_zero]
        exact hguard (leftPart z) (fun he => hz (zero_of_parts z he hzero)) hl
      · have hR := hbig (rightPart z) hzero hr
        have hL : |∑ i, (A *ᵥ leftPart z) i| ≤ (n:ℤ) := by
          calc _ ≤ ∑ i, |(A *ᵥ leftPart z) i| := abs_sum_le_sum_abs _ _
               _ ≤ ∑ _ : Fin n, (1:ℤ) := sum_le_sum fun i _ => hl i
               _ = _ := by simp
        let l := ∑ i, (A *ᵥ leftPart z) i
        let r := ∑ i, (B *ᵥ rightPart z) i
        change |l| ≤ (n:ℤ) at hL
        change (↑(n+2):ℤ) ≤ |r| at hR
        change 2 ≤ |l+r|
        have ht := abs_add_le (-l) (l+r)
        simp only [neg_add_cancel_left, abs_neg] at ht
        omega

/-- A sequence of dyadic arrays of separated subset sums defeats every
proposed positive uniform lower-bound constant. -/
theorem refute : ¬ (∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ),
      (A ⊆ Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) ↦ S.sum id).Injective) →
      N ≠ 0 → C * 2 ^ A.card < N) := by
  classical
  apply Final14.refute
  intro C hC
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hC (by norm_num : (3/4:ℝ)<1)
  obtain ⟨n,B,hp,hd,hguard⟩ := blocks k
  let K := appendSum B
  have hminimum (v : Fin n → ℤ) (hv : v ≠ 0) : 2 ≤ ErdosLattice8.ht (K *ᵥ v) := by
    have hh : ∃ i : Fin (n+1), (2:ℤ) ≤ |(K *ᵥ v) i| := by
      by_contra! H
      have hshort (i : Fin n) : |(B *ᵥ v) i| ≤ 1 := by
        have h := H i.succ
        change |(B *ᵥ v) i| < 2 at h; omega
      have hh := hguard v hv hshort
      exact (not_lt_of_ge hh) (by simpa only [K, appendSum_mulVec_zero] using H 0)
    obtain ⟨i,hi⟩ := hh
    apply le_sup_of_le (mem_univ i)
    exact_mod_cast (show (2:ℤ) ≤ (((K *ᵥ v) i).natAbs : ℤ) by simpa only [Int.natCast_natAbs] using hi)
  obtain ⟨rows,hsep,hl⟩ := ErdosLattice8.dyadic_row_approx K (D:=2) (by decide) hminimum
  refine ⟨n,rows,hsep,fun i => ⟨_,?_,hl i⟩⟩
  change ((((appendSum B).submatrix i.succAbove id).det.natAbs : ℝ) / 2^n) < C
  rw [natAbs_det_minor_appendSum,Nat.cast_natAbs,abs_of_pos hp]
  exact lt_of_le_of_lt ((div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr (by simpa only [mul_comm] using hd)) hk

end PascalCounterexample
