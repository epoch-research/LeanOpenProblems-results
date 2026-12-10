import Submission.Cycle
import Submission.Glue
import Submission.Primitive
import Submission.Scale
import Submission.Digits

/-!
# Slicing the marked packing

The iterated packing matrix `C` has column sums `s = (3/2)^h` and determinant
less than two. Change the input basis to `e_i - e_last` and `e_last`. In the
new coordinates the sum of the output is `s` times the last input. Consequently
the last row of the adjugate is constant, with value `det C / s`. This is the
small row that we approximate by an integral normal at large dyadic scales.
-/

namespace E1

open scoped Matrix

/-- The first `n` columns span the integral sum-zero lattice; the last is `e_last`. -/
private def changeBasis (R : Type*) [Ring R] (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j => if i = j then 1 else if i = Fin.last n then -1 else 0

private theorem changeBasis_det (R : Type*) [CommRing R] (n : ℕ) : (changeBasis R n).det = 1 := by
  have h : (changeBasis R n).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hi := (hij.trans_le (Fin.le_last j)).ne
    simp [changeBasis, hij.ne, hi]
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp [changeBasis]

private theorem packed_changeBasis {n : ℕ} {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ}
    (hp : Packed C) : Packed (C * changeBasis ℚ n) := by
  intro z h
  have hcast : (fun i => ((changeBasis ℤ n *ᵥ z) i : ℚ)) =
      changeBasis ℚ n *ᵥ (fun i => (z i : ℚ)) := by
    funext i
    have he (j : Fin (n + 1)) : (changeBasis ℤ n i j : ℚ) = changeBasis ℚ n i j := by
      unfold changeBasis
      split_ifs <;> norm_num
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, he]
  have hz : changeBasis ℤ n *ᵥ z = 0 := hp _ (fun i => by
    simpa only [hcast, Matrix.mulVec_mulVec] using h i)
  have hz' := congrArg (changeBasis ℤ n).adjugate.mulVec hz
  simpa only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, changeBasis_det, one_smul,
    Matrix.one_mulVec, Matrix.mulVec_zero] using hz'

private theorem const_changeBasis (s : ℚ) (n : ℕ) :
    (fun _ : Fin (n + 1) => s) ᵥ* changeBasis ℚ n = Pi.single (Fin.last n) s := by
  funext j
  change (∑ i, s * changeBasis ℚ n i j) = _
  rw [Fin.sum_univ_castSucc]
  cases j using Fin.lastCases with
  | last => simp [changeBasis]
  | cast j => simp [changeBasis, (Fin.castSucc_lt_last j).ne', mul_ite]

private theorem slice_adjugate {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    {s : ℚ} (hs : 0 < s) (hc : ColSum C s) (i : Fin (n + 1)) :
    (C * changeBasis ℚ n).adjugate (Fin.last n) i = C.det / s := by
  let u : Fin (n + 1) → ℚ := fun _ => 1
  let D := C * changeBasis ℚ n
  have hC : u ᵥ* C = fun _ => s := by
    funext j
    simpa [u, Matrix.vecMul, dotProduct] using hc j
  have hD : u ᵥ* D = Pi.single (Fin.last n) s := by
    dsimp only [D]
    rw [← Matrix.vecMul_vecMul, hC, const_changeBasis]
  have h := congrFun (Matrix.vecMul_vecMul u D D.adjugate) i
  rw [hD, Matrix.single_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at h
  apply (eq_div_iff hs.ne').mpr
  simpa [u, D, Matrix.det_mul, changeBasis_det, mul_comm] using h

/-- At each positive rational scale there is a sum-distinct set violating the bound. -/
theorem witnesses (c : ℚ) (hc : 0 < c) : Witness c := by
  obtain ⟨h, hh⟩ := pow_unbounded_of_one_lt (2 / c) (show (1 : ℚ) < 3 / 2 by norm_num)
  obtain ⟨n, C, m, hp, _, hs, hd, hb⟩ := iterPacking cyclePacking h 1 (by norm_num)
  have hs' : 0 < (3 / 2 : ℚ) ^ h := by positivity
  let D := C * changeBasis ℚ n
  have hdet : D.det ≠ 0 := by simpa [D, Matrix.det_mul, changeBasis_det] using hd.ne'
  have hrow (i : Fin (n + 1)) : |D.adjugate (Fin.last n) i| < c := by
    dsimp only [D]
    rw [slice_adjugate C hs' hs, abs_of_pos (div_pos hd hs'), div_lt_iff₀ hs']
    have hl := (div_lt_iff₀ hc).mp hh
    linarith [mul_comm c ((3 / 2 : ℚ) ^ h)]
  obtain ⟨k, hk, a, hfree, ha⟩ := scalePacking D hdet (packed_changeBasis hp) c hc hrow
    (fun V _ => primitive_perturb V)
  exact digitWitness hk a hfree c hc ha

end E1
