import Submission.Amplify
import Submission.CheapBlock

/-! Assemble the blocks and apply the integral lift. Each additional block
buys a factor `3/4` in the bound for `N / 2^A.card`. -/

namespace Erdos1Construction
open Finset ClearanceAudit

/-- The graph adds the negative sum of the coordinates. If all the original
coordinates are short, the clearance ensures that this last one is not. -/
private theorem graph_bound (B : Block 2) (z : Fin B.dim → ℤ) (hz : z ≠ 0) :
    ∃ i, 2 ≤ |graph (Matrix.vecMul z B.mat) i| := by
  by_contra! small
  have boxed (i : Fin B.dim) : |Matrix.vecMul z B.mat i| ≤ 1 := by
    have h := small i.castSucc
    simp only [graph, shear, Fin.snoc_castSucc] at h
    omega
  have hl := B.short z hz boxed
  have hs := small (Fin.last _)
  simp only [graph, shear, Fin.snoc_last, Fin.snoc_castSucc, zero_sub, abs_neg] at hs
  omega

private theorem entry_bound (B : Block 2) :
    ∃ h : ℕ, 1 ≤ h ∧ ∀ i j, |B.mat i j| ≤ h := by
  let b (i j : Fin B.dim) := (B.mat i j).natAbs
  refine ⟨(∑ a, ∑ c, b a c) + 1, by omega, ?_⟩
  intro i j
  have hj : b i j ≤ ∑ c, b i c := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hi : (∑ c, b i c) ≤ ∑ a, ∑ c, b a c := single_le_sum (f := fun a => ∑ c, b a c) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [← Int.natCast_natAbs]
  exact_mod_cast Nat.le_succ_of_le (hj.trans hi)

/-- For each `k` there is a genuine finite sum-distinct set of positive
integers with normalized upper bound at most `(3/4)^k`. -/
theorem counterexamples (k : ℕ) :
    ∃ (N : ℕ) (A : Finset ℕ), 0 < N ∧ A ⊆ Icc 1 N ∧
      (fun (p : A.powerset) => p.val.sum id).Injective ∧
      4^k * N ≤ 3^k * 2^A.card := by
  obtain ⟨B, hb⟩ := amplify cheap_block k
  obtain ⟨h, hh, hhi⟩ := entry_bound B
  obtain ⟨_, N, A, _, hN, _, hsub, hinj, hscale⟩ := matrix_lift B.mat B.lower B.posDiag
    h hh hhi (graph_bound B)
  refine ⟨N, A, hN, hsub, hinj, ?_⟩
  have hnonneg : 0 ≤ B.mat.det := by
    rw [Matrix.det_of_isLowerTriangular _ B.lower]
    exact prod_nonneg fun i _ => le_trans zero_le_one (B.posDiag i)
  have hb' : (4:ℕ)^k * B.mat.det.toNat ≤ 3^k * 2^B.dim := by
    apply (Nat.cast_le (α := ℤ)).mp
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.toNat_of_nonneg hnonneg] using hb
  refine le_of_mul_le_mul_right ?_ (show 0 < (2:ℕ)^B.dim by positivity)
  calc 4^k * N * 2^B.dim = 4^k * (B.mat.det.toNat * 2^A.card) := by rw [mul_assoc, hscale]
       _ = (4^k * B.mat.det.toNat) * 2^A.card := (mul_assoc ..).symm
       _ ≤ (3^k * 2^B.dim) * 2^A.card := Nat.mul_le_mul_right _ hb'
       _ = 3^k * 2^A.card * 2^B.dim := by ring

end Erdos1Construction
