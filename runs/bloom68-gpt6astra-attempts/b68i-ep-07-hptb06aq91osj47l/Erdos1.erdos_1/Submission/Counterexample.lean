import Submission.FlowCore
import Submission.Primitive
import Submission.Perturbation
import Submission.BinaryEncoding

/-!
# Sum-distinct sets with arbitrarily small normalized maximum

The recursive separated matrices have normalized determinants tending to zero.
A fixed integral perturbation makes each column lattice primitive, without an
index loss. At sufficiently large dyadic scales its normal has no short integer
relation. Binary expansion of that normal gives the required finite sets.
-/

namespace ErdosFlow

open scoped BigOperators

/-- The normal-coordinate estimate has the required scale after binary expansion. -/
theorem binaryEncoding_lt {n r : ℕ} (hr : 0 < r) (a : Fin (n + 1) → ℤ) (c : ℝ)
    (ha : ∀ i, ((a i).natAbs : ℝ) < c * (2 : ℝ) ^ (n * r + 1)) :
    ∀ x ∈ binaryEncoding a r, (x : ℝ) < c * (2 : ℝ) ^ ((n + 1) * r) := by
  intro x hx
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hx
  have hj : (2 : ℝ) ^ j.val ≤ (2 : ℝ) ^ (r - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (show j.val ≤ r - 1 by have := j.isLt; omega)
  calc
    (binaryWeight a (i, j) : ℝ) = (2 : ℝ) ^ j.val * ((a i).natAbs : ℝ) := by
      simp [binaryWeight]
    _ ≤ (2 : ℝ) ^ (r - 1) * ((a i).natAbs : ℝ) :=
      mul_le_mul_of_nonneg_right hj (by positivity)
    _ < (2 : ℝ) ^ (r - 1) * (c * (2 : ℝ) ^ (n * r + 1)) :=
      mul_lt_mul_of_pos_left (ha i) (pow_pos (by norm_num) _)
    _ = c * (2 : ℝ) ^ ((n + 1) * r) := by
      have hexp : r - 1 + (n * r + 1) = (n + 1) * r := by
        rw [Nat.add_mul, one_mul]
        omega
      rw [mul_left_comm, ← pow_add, hexp]

/-- Counterexamples to every proposed positive uniform constant. -/
theorem arbitrarily_small_sum_distinct (c : ℝ) (hc : 0 < c) :
    ∃ (N : ℕ) (A : Finset ℕ), N ≠ 0 ∧ A ⊆ Finset.Icc 1 N ∧
      Function.Injective (fun S : A.powerset => S.val.sum id) ∧
      (N : ℝ) < c * (2 : ℝ) ^ A.card := by
  classical
  obtain ⟨n, C, hn, hsep, hcol, hdet, hsmall⟩ := exists_small_separated c hc
  have hdetZ : (lowerBlock C).det ≠ 0 := by
    exact_mod_cast (ne_of_gt hdet)
  have hratio : ((lowerBlock C).det : ℝ) / (2 : ℝ) ^ (n + 1) < c := by
    apply (div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr
    rw [pow_succ]
    have hp : 0 < c * (2 : ℝ) ^ n := mul_pos hc (pow_pos (by norm_num) _)
    nlinarith
  obtain ⟨F, hF⟩ := exists_primitive_perturbation hn C hdetZ
  obtain ⟨r, a, hr, hker, ha⟩ :=
    exists_short_kernel_normal C F hsep hcol hdet hF c hratio
  let A := binaryEncoding a r
  have hcard : A.card = (n + 1) * r := binaryEncoding_card a hker
  have hA : A.Nonempty := by
    apply Finset.card_pos.mp
    rw [hcard]
    exact Nat.mul_pos (Nat.succ_pos _) hr
  have hpos : ∀ x ∈ A, 0 < x := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact binaryWeight_pos a hker p
  refine ⟨A.max' hA, A, ?_, ?_, binaryEncoding_sum_injective a hker, ?_⟩
  · exact Nat.ne_of_gt (hpos _ (Finset.max'_mem A hA))
  · intro x hx
    exact Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' A x hx⟩
  · rw [hcard]
    exact binaryEncoding_lt hr a c ha _ (Finset.max'_mem A hA)

end ErdosFlow
