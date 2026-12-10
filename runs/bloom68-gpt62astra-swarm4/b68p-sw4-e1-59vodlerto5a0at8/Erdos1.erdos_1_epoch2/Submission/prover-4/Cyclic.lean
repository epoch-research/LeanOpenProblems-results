import Submission.Smith
import Submission.Character
import Submission.Offsets
import Submission.PeriodLimit

/-!
# Cyclic faithful encoding of a dilated lattice cell

After positive diagonalization, perturb the large multiples of the diagonal
entries to pairwise coprime integers. A CRT character then tests membership
in the perturbed lattice. By an elementary row bound using the adjugate, no
nonzero period can be reached by the bounded digit arrays.
-/

namespace E1Counter

open Matrix

private def mass {L : ℕ} (M : Matrix (Fin L) (Fin L) ℤ) : ℕ :=
  ∑ i, ∑ j, (M i j).natAbs

private theorem row_estimate {L : ℕ} (M : Matrix (Fin L) (Fin L) ℤ)
    (v : Fin L → ℤ) {D : ℤ} (hD : 0 ≤ D) (hv : ∀ j, |v j| ≤ D) (i : Fin L) :
    |M.mulVec v i| ≤ (mass M : ℤ) * D := by
  have hsum : (∑ j, (M i j).natAbs) ≤ mass M :=
    Finset.single_le_sum (s := Finset.univ) (f := fun a => ∑ j, (M a j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hsum' : ∑ j, |M i j| ≤ (mass M : ℤ) := by
    simpa only [Nat.cast_sum, Int.natCast_natAbs] using
      (show (↑(∑ j, (M i j).natAbs) : ℤ) ≤ ↑(mass M) by exact_mod_cast hsum)
  calc
    |M.mulVec v i| ≤ ∑ j, |M i j * v j| :=
      Finset.abs_sum_le_sum_abs (fun j : Fin L => M i j * v j) Finset.univ
    _ ≤ ∑ j, |M i j| * D := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _))
    _ ≤ (mass M : ℤ)*D := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum' hD

/-- No nonzero vector of the perturbed lattice lies in the allowed box,
provided the padding is larger than the two adjugate row bounds. -/
private theorem period_separate {L : ℕ} (hL : 0 < L) (B C : Matrix (Fin L) (Fin L) ℤ)
    (hB : B.det ≠ 0) {t R : ℕ} (ht : R + (mass B.adjugate + mass (B.adjugate*C)) < t)
    (x y v : Fin L → ℤ) (hx : ∀i, |x i| ≤ 1) (hy : ∀i, |y i| < (R:ℤ))
    (he : x + B.mulVec y = (t:ℤ) • B.mulVec v + C.mulVec v) : x + B.mulVec y = 0 := by
  classical
  by_cases hv0 : v = 0
  · simpa [hv0] using he
  · have : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
    have hm i : |v i| ≤ |v j| := hj i (Finset.mem_univ i)
    have hmax : (1:ℤ) ≤ |v j| := by
      by_contra hzero
      apply hv0
      ext i
      have h := hm i
      have h' := abs_nonneg (v i)
      exact (abs_eq_zero.mp (by omega))
    have hdet : (1:ℤ) ≤ |B.det| := by have h' := abs_pos.mpr hB; omega
    have hAJ := congrFun (congrArg (Matrix.mulVec B.adjugate) he) j
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hAJ
    have href : (t:ℤ) * (B.det * v j) = (B.adjugate.mulVec x j + B.det * y j) +
        (-((B.adjugate * C).mulVec v j)) := by linarith
    have hs := calc
      |(t:ℤ)*(B.det*v j)| ≤ |B.adjugate.mulVec x j| + |B.det * y j| + |(B.adjugate*C).mulVec v j| := by
        rw [href]
        grw [abs_add_le, abs_add_le]
        simp
      _ ≤ (mass B.adjugate : ℤ) + |B.det| * R + (mass (B.adjugate*C) : ℤ) * |v j| := by
        apply add_le_add _ (row_estimate _ v (abs_nonneg _) hm j)
        apply add_le_add _ _
        · simpa using row_estimate B.adjugate x (show (0:ℤ) ≤ 1 by decide) hx j
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy j).le (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), abs_mul] at hs
    have ht' : (R:ℤ) + ((mass B.adjugate : ℤ) + (mass (B.adjugate*C) : ℤ)) < t := by exact_mod_cast ht
    have hmx : |v j| ≤ |B.det| * |v j| := by nlinarith only [mul_le_mul_of_nonneg_right hdet (abs_nonneg (v j))]
    have hprod : 0 < |B.det| * |v j| := by positivity
    have h1 : (mass B.adjugate:ℤ) ≤ (mass B.adjugate:ℤ)*(|B.det| *|v j|) := by
      have h' : (1:ℤ) ≤ |B.det| *|v j| := by omega
      simpa using (mul_le_mul_of_nonneg_left h' (Int.natCast_nonneg (mass B.adjugate)))
    have h2 : (mass (B.adjugate*C):ℤ)*|v j| ≤ (mass (B.adjugate*C):ℤ)*(|B.det| *|v j|) :=
      mul_le_mul_of_nonneg_left hmx (Int.natCast_nonneg _)
    have h3 : |B.det| * (R:ℤ) ≤ (R:ℤ) * (|B.det| *|v j|) := by
      nlinarith only [mul_le_mul_of_nonneg_left hmax (mul_nonneg (Int.natCast_nonneg R) (abs_nonneg B.det))]
    exfalso
    linarith [mul_lt_mul_of_pos_right ht' hprod]

/-- Use disjoint congruences to write a bounded input as an element of the
perturbed lattice, allowing the separation criterion to be applied. -/
private theorem extract_period {L : ℕ} (B U V : Matrix (Fin L) (Fin L) ℤ)
    (hU : IsUnit U.det) (hV : IsUnit V.det) (d b : Fin L → ℕ)
    (hdiag : U * B * V = Matrix.diagonal fun i => (d i : ℤ))
    (t : ℕ) (z : Fin L → ℤ) (hc : ∀ i, ((t*d i + b i : ℕ):ℤ) ∣ U.mulVec z i) :
    ∃ v : Fin L → ℤ, z = (t:ℤ) • B.mulVec v +
      (U⁻¹ * Matrix.diagonal (fun i => (b i:ℤ)) * V⁻¹).mulVec v := by
  choose v hv using hc
  refine ⟨V.mulVec v, ?_⟩
  apply Matrix.mulVec_injective_of_det_ne_zero hU.ne_zero
  have heq (i) := hv i
  funext i
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U B V, hdiag]
  simp [Matrix.mulVec_diagonal, ← Matrix.mul_assoc, U.mul_nonsing_inv hU, V.nonsing_inv_mul hV,
    heq, Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc]

/-- Faithful finite cyclic encoding of the bounded tree kernel, with a modulus
coprime to earlier periods and a positive character near the origin. -/
theorem exists_cyclic_encoding {L : ℕ} (hL : 0<L) (B : Matrix (Fin L) (Fin L) ℤ)
    (hB : B.det ≠ 0) (hdens : 8*B.det.natAbs ≤ 5*2^L) (Q : ℕ) (hQ : 0<Q) :
    ∃ (r p : ℕ) (w : Fin L → ℤ), 0 < p ∧ p.Coprime Q ∧ 4*p ≤ 3*2^((r+1)*L) ∧
      (∀i, 0 ≤ w i ∧ (L:ℤ)*w i < p) ∧
      ∀ x y : Fin L → ℤ, (∀ i, |x i| ≤ 1) → (∀ i, |y i| < (2:ℤ)^r) →
        (p:ℤ) ∣ ∑ i, w i * (x i + (B.mulVec y) i) → x + B.mulVec y = 0 := by
  classical
  obtain ⟨U,V,d,hU,hV,hd,hdiag⟩ := exists_smith L B hB
  have hdet := congrArg Int.natAbs (congrArg Matrix.det hdiag)
  simp only [Matrix.det_mul, Matrix.det_diagonal, ← Nat.cast_prod, Int.natAbs_natCast,
    Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp hU,Int.isUnit_iff_natAbs_eq.mp hV,
    one_mul, mul_one] at hdet
  obtain ⟨k,hk,hpos⟩ := choose_character_coeffs U hU d hd
  obtain ⟨b,W,hW,hb,hcop⟩ := exists_coprime_offsets L Q hQ d hd k hk
  set C := U⁻¹ * Matrix.diagonal (fun i => (b i:ℤ)) * V⁻¹
  obtain ⟨r,t,htW,hcut,hsize,hrow⟩ := exists_period_limit hL d b hd hb k U hpos
    (hdet ▸ hdens) W (mass B.adjugate + mass (B.adjugate*C)) hW
  let q := fun i => t*d i + b i
  obtain ⟨hcQ,hck,hpair⟩ := hcop t htW
  refine ⟨r, ∏ i,q i, charRow U k q, Finset.prod_pos (fun i _ => Nat.add_pos_right _ (hb i)),
    Nat.Coprime.prod_left (fun i _ => hcQ i), hsize, hrow, ?_⟩
  intro x y hx hy hz
  have hcoord := dvd_mulVec_of_charRow_dvd U k q hpair hck (x+B.mulVec y) hz
  obtain ⟨v,hv⟩ := extract_period B U V hU hV d b hdiag t _ hcoord
  exact period_separate hL B C hB hcut x y v hx (fun i => by exact_mod_cast hy i) hv

end E1Counter
