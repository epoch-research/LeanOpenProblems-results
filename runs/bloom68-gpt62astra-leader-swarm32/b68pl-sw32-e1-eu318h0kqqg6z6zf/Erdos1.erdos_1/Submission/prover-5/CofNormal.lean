import FormalConjecturesUtil

/-! # Cofactor normals for rectangular integer matrices -/

open scoped BigOperators Topology
open Filter Matrix

namespace Erdos1Construction

/-- Normal to a matrix of codimension one, oriented by appending a last column. -/
def rectCof {d : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (d+1)) (Fin d) R) (i : Fin (d+1)) : R :=
  (-1 : R) ^ (i.val + d) * (M.submatrix i.succAbove id).det

/-- The scalar product with the oriented normal is the augmented determinant. -/
theorem det_snoc_eq_sum_rectCof {d : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (d+1)) (Fin d) R) (z : Fin (d+1) → R) :
    Matrix.det (fun i => Fin.snoc (M i) (z i)) = ∑ i, rectCof M i * z i := by
  let Q : Matrix (Fin (d+1)) (Fin (d+1)) R := fun i => Fin.snoc (M i) (z i)
  change Q.det = _
  rw [Matrix.det_succ_column Q (Fin.last d)]
  apply Finset.sum_congr rfl
  intro i _
  have hm : Q.submatrix
      i.succAbove (Fin.last d).succAbove = M.submatrix i.succAbove id := by
    ext k l
    simp [Q, Matrix.submatrix]
  rw [hm]
  simp [rectCof, Q, mul_comm, mul_assoc]

/-- Homogeneity and functoriality of the normal. -/
theorem rectCof_cast_div {d : ℕ} (M : Matrix (Fin (d+1)) (Fin d) ℤ)
    (q : ℚ) (i : Fin (d+1)) :
    rectCof (fun k l => (M k l : ℚ) / q) i = ((rectCof M i : ℤ) : ℚ) / q ^ d := by
  let Mq : Matrix (Fin (d+1)) (Fin d) ℚ := fun k l => (M k l : ℚ) / q
  change rectCof Mq i = _
  have hm : Mq.submatrix
      i.succAbove id = q⁻¹ • (Int.castRingHom ℚ).mapMatrix (M.submatrix i.succAbove id) := by
    ext k l
    simp [Mq, Matrix.submatrix, div_eq_inv_mul]
  rw [rectCof, hm, Matrix.det_smul, ← RingHom.map_det]
  simp [rectCof, div_eq_inv_mul, mul_comm, mul_assoc]

/-- Cofactors of scaled integer approximants have the prescribed sign and size. -/
theorem eventually_rectCof_bounds {d : ℕ} (M : ℕ → Matrix (Fin (d+1)) (Fin d) ℤ)
    (T : Matrix (Fin (d+1)) (Fin d) ℚ) (r : ℚ) (hr : 0 < r) (hT : ∀ i, rectCof T i = r)
    (hconv : ∀ i j, Tendsto (fun m => (M m i j : ℚ) / (2 : ℚ)^m) atTop (𝓝 (T i j))) :
    ∀ᶠ m in atTop, ∀ i, 0 < rectCof (M m) i ∧
      ((rectCof (M m) i : ℤ) : ℚ) < 2*r*((2:ℚ)^m)^d := by
  apply eventually_all.mpr
  intro i
  let U : ℕ → Matrix (Fin (d+1)) (Fin d) ℚ := fun m k l => (M m k l : ℚ) / (2 : ℚ)^m
  have hmat : Tendsto (fun m => (U m).submatrix i.succAbove id) atTop
      (𝓝 (T.submatrix i.succAbove id)) :=
    tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun l => hconv _ _
  have hdet : Tendsto (fun m => ((U m).submatrix i.succAbove id).det) atTop
      (𝓝 ((T.submatrix i.succAbove id).det)) :=
    ((continuous_id : Continuous (id : Matrix (Fin d) (Fin d) ℚ → _)).matrix_det.tendsto _).comp hmat
  have hn : Tendsto (fun m => rectCof (U m) i) atTop (𝓝 r) := by
    rw [← hT i]
    exact tendsto_const_nhds.mul hdet
  filter_upwards [hn.eventually_const_lt hr, hn.eventually_lt_const (show r < 2*r by linarith)] with m hl hu
  simp only [U, rectCof_cast_div] at hl hu
  have hq : 0 < ((2 : ℚ)^m)^d := by positivity
  constructor
  · exact_mod_cast (div_pos_iff_of_pos_right hq).mp hl
  · exact (div_lt_iff₀ hq).mp hu

end Erdos1Construction
