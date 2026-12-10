import Submission.ApproxLimit
import Submission.ApproxBinary

/-!
# Approximation by positive integer distinct-subset-sum sets

An admissible balanced integer row lattice is first perturbed to a full integral
cofactor kernel using Smith coordinates. A uniform lower bound on that kernel
allows binary streams. Continuity of determinant supplies the quantified
approximation, for the original finite-set/powerset predicate `SumDistinct`.
-/

open Matrix Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false

namespace DSSCounterexample

open Approx

theorem approximate_matrix (d : ℕ) (hd : 0 < d)
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (hav : NoSmallRow (augment M)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ A : Finset ℕ, SumDistinct A N ∧ N ≠ 0 ∧
      (N : ℝ) < (|(M.det : ℝ)| / (2 : ℝ) ^ (d+1) + ε) * (2 : ℝ) ^ A.card := by
  classical
  obtain ⟨S, F, r, hS, hcompletion⟩ := primitive_perturbation M hdet
  let P := S * M
  have hPdet : P.det ≠ 0 := by
    dsimp [P]
    rw [Matrix.det_mul]
    exact mul_ne_zero hS.ne_zero hdet
  have hPav : NoSmallRow (augment P) := noSmallRow_mul M S hS hav
  have hPabs : |(P.det : ℝ)| = |(M.det : ℝ)| := by
    exact_mod_cast abs_det_mul S M hS
  obtain ⟨C₀, hminimum⟩ := uniform_minimum P hPdet hPav F
  obtain ⟨h, hh⟩ := (eventual_normals P hPdet F C₀
    (ε * (2 : ℝ) ^ (d+1)) (by positivity)).exists
  let U : Matrix (Fin d) (Fin (d+1)) ℤ :=
    ((2 ^ h + C₀ : ℕ) : ℤ) • augment P + F
  let a : Fin (d+1) → ℤ := fun j => P.det.sign * normal U j
  have ha : ∀ j, 0 < a j := fun j => (hh j).1
  have hab : ∀ j, (a j : ℝ) / ((2 : ℝ) ^ h) ^ d <
      |(P.det : ℝ)| + ε * (2 : ℝ) ^ (d+1) := fun j => (hh j).2
  have hkernel : ∀ c : Fin (d+1) → ℤ,
      (∀ j, |c j| < (2 : ℤ) ^ (h+1)) → (∑ j, c j * a j) = 0 → c = 0 := by
    intro c hc hca
    have hsign : P.det.sign ≠ 0 := mt Int.sign_eq_zero_iff_zero.mp hPdet
    have hcn : ∑ j, c j * normal U j = 0 := by
      apply (mul_eq_zero.mp (show P.det.sign * (∑ j, c j * normal U j) = 0 from ?_)).resolve_left hsign
      rw [Finset.mul_sum]
      convert hca using 1
      apply Finset.sum_congr rfl
      intro j _
      dsimp [a]
      ring
    obtain ⟨m, hm⟩ := full_kernel U r (hcompletion ((2 ^ h + C₀ : ℕ) : ℤ)) c hcn
    by_cases hmzero : m = 0
    · simpa [hmzero] using hm.symm
    · have hlo := hminimum (2 ^ h) m hmzero
      change 2 * ((2 ^ h : ℕ) : ℝ) ≤ ‖realVec (Matrix.vecMul m U)‖ at hlo
      rw [hm] at hlo
      have hlt : ‖realVec c‖ < (2 : ℝ) ^ (h+1) := by
        apply (pi_norm_lt_iff (by positivity)).mpr
        intro j
        rw [Real.norm_eq_abs]
        exact_mod_cast hc j
      have hp : 2 * ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ (h+1) := by
        push_cast
        rw [pow_succ]
        ring
      rw [hp] at hlo
      exact False.elim (not_lt_of_ge hlo hlt)
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j : Fin (d+1) => (a j).toNat)
    ⟨⟨0, Nat.lt_succ_of_lt hd⟩, Finset.mem_univ _⟩
  obtain ⟨A, hA, hcard⟩ := binary_streams h a ha hkernel (a i).toNat
    (fun j => hi j (Finset.mem_univ _))
  refine ⟨(a i).toNat * 2 ^ h, A, hA, ?_, ?_⟩
  · exact ne_of_gt (Nat.mul_pos (Int.pos_iff_toNat_pos.mp (ha i)) (pow_pos (by decide) h))
  · have hcast : ((a i).toNat : ℝ) = (a i : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (ha i).le
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hcast, hcard]
    have hb : (a i : ℝ) < (|(P.det : ℝ)| + ε * (2 : ℝ) ^ (d+1)) * ((2 : ℝ) ^ h) ^ d :=
      (div_lt_iff₀ (by positivity)).mp (hab i)
    have hpow : (2 : ℝ) ^ ((d+1) * (h+1)) =
        (2 : ℝ) ^ (d+1) * ((2 : ℝ) ^ h) ^ d * (2 : ℝ) ^ h := by
      calc
        _ = (2 : ℝ) ^ (h*d + h + (d+1)) := by congr 1; ring
        _ = _ := by rw [pow_add, pow_add, pow_mul]; ring
    calc
      (a i : ℝ) * (2 : ℝ) ^ h <
          ((|(P.det : ℝ)| + ε * (2 : ℝ) ^ (d+1)) * ((2 : ℝ) ^ h) ^ d) * (2 : ℝ) ^ h :=
        mul_lt_mul_of_pos_right hb (by positivity)
      _ = (|(M.det : ℝ)| / (2 : ℝ) ^ (d+1) + ε) * (2 : ℝ) ^ ((d+1) * (h+1)) := by
        rw [hPabs, hpow]
        field_simp

end DSSCounterexample
