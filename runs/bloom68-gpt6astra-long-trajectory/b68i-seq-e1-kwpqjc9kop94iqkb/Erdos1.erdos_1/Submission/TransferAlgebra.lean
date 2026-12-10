import Submission.Basic

/-! Positive Smith diagonals and the exact integral kernel for transfer.
The progression target is affine in the scale; its error from the ideal normal
is fixed, so no coordinatewise rounding is needed. -/

open scoped BigOperators
open Matrix Module

namespace Erdos1Disproof

/-- Smith coordinates with positive diagonal entries.  Only inclusion in the
original lattice is needed; changing signs of the diagonal does not change it. -/
theorem positive_smith_data {d : ℕ} (P : AddSubgroup (Fin d → ℤ))
    (hP : P.FiniteIndex) :
    ∃ (U V : Matrix (Fin d) (Fin d) ℤ) (a : Fin d → ℕ),
      U * V = 1 ∧ V * U = 1 ∧ (∀ i, 0 < a i) ∧
      (∀ w : Fin d → ℤ, U *ᵥ (fun i => (a i : ℤ) * w i) ∈ P) ∧
      P.index = ∏ i, a i := by
  obtain ⟨b, a, bP, hbP, ha, hindex⟩ := exists_diagonal_presentation P hP.index_ne_zero
  obtain ⟨U, V, hUV, hVU, hU, hV⟩ := basis_coordinate_matrices b
  refine ⟨U, V, fun i => (a i).natAbs, hUV, hVU,
    fun i => Int.natAbs_pos.mpr (ha i), ?_, hindex⟩
  intro w
  rw [hU, b.equivFun_symm_apply]
  apply P.sum_mem
  intro i _
  have hm := P.zsmul_mem (bP i).property (w i * (a i).sign)
  rw [hbP i, smul_smul] at hm
  convert hm using 1
  congr 1
  rw [mul_assoc, Int.sign_mul_self, mul_comm]

/-- The bidiagonal perturbation in Smith coordinates. -/
def progressionMatrix {n : ℕ} (D : Fin (n + 1) → ℕ) (h t : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.diagonal (fun i => ((h ^ 2 * (∏ j, D j) * t : ℕ) : ℤ) * (D i : ℤ)) +
    shiftMatrix ℤ n

/-- Its positive determinant. -/
def progressionOrder {n : ℕ} (D : Fin (n + 1) → ℕ) (h t : ℕ) : ℕ :=
  (h ^ 2 * (∏ j, D j) * t) ^ (n + 1) * (∏ j, D j)

/-- The forced first-coordinate residue makes the adjugate character primitive. -/
def progressionTarget {n : ℕ} (D : Fin (n + 1) → ℕ) (h t : ℕ)
    (u : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ :=
  fun i => ((h * (∏ j, D j) * t : ℕ) : ℤ) * (D i : ℤ) * u i +
    if i = 0 then 1 else 0

theorem progression_det {n : ℕ} (D : Fin (n + 1) → ℕ) (h t : ℕ) :
    (progressionMatrix D h t).det = (progressionOrder D h t : ℤ) := by
  rw [progressionMatrix, det_diagonal_add_shift, Finset.prod_mul_distrib]
  simp [progressionOrder, Finset.prod_const, Nat.cast_prod]

theorem progression_order_pos {n : ℕ} (D : Fin (n + 1) → ℕ)
    (hD : ∀ i, 0 < D i) {h t : ℕ} (hh : 0 < h) (ht : 0 < t) :
    0 < progressionOrder D h t := by
  have hK : 0 < ∏ i, D i := Finset.prod_pos (fun i _ => hD i)
  dsimp [progressionOrder]
  positivity

theorem progression_mod {n : ℕ} (D : Fin (n + 1) → ℕ) (h t : ℕ) :
    (progressionMatrix D h t).map ((↑) : ℤ → ZMod (h * (∏ i, D i) * t)) =
      shiftMatrix (ZMod (h * (∏ i, D i) * t)) n := by
  let L := h * (∏ i, D i) * t
  have hs : ((h ^ 2 * (∏ i, D i) * t : ℕ) : ZMod L) = 0 := by
    have he : h ^ 2 * (∏ i, D i) * t = h * L := by dsimp [L]; ring
    rw [he]
    simp
  push_cast at hs
  ext i j
  by_cases hij : i = j
  · subst j
    simp [progressionMatrix, Matrix.map_apply, shiftMatrix, hs]
  · simp [progressionMatrix, Matrix.map_apply, Matrix.diagonal_apply_ne _ hij,
      shiftMatrix]

theorem progression_target_mod {n : ℕ} (D : Fin (n + 1) → ℕ) (h t : ℕ)
    (u : Fin (n + 1) → ℤ) :
    (progressionTarget D h t u 0 : ZMod (h * (∏ i, D i) * t)) = 1 := by
  simp only [progressionTarget, ite_true, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Int.cast_one, ZMod.natCast_self, zero_mul, zero_add]

theorem progression_kernel {n : ℕ} (D : Fin (n + 1) → ℕ)
    (hD : ∀ i, 0 < D i) {h t : ℕ} (hh : 0 < h) (ht : 0 < t)
    (u : Fin (n + 1) → ℤ) :
    (Matrix.toLin' (progressionMatrix D h t)).range.toAddSubgroup =
      (rowCharacter (progressionOrder D h t)
        ((progressionMatrix D h t).adjugate.transpose *ᵥ progressionTarget D h t u)).ker := by
  have hq := progression_order_pos D hD hh ht
  have hdet : (progressionMatrix D h t).det ≠ 0 := by
    rw [progression_det]
    exact_mod_cast ne_of_gt hq
  have habs : (progressionMatrix D h t).det.natAbs = progressionOrder D h t := by
    rw [progression_det, Int.natAbs_natCast]
  have hdvd : ((progressionMatrix D h t).det.natAbs : ℤ) ∣
      ((h * (∏ i, D i) * t : ℕ) : ℤ) ^ (2 * (n + 1) + 1) := by
    rw [habs]
    simpa only [progressionOrder, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using
      transfer_modulus_dvd_power (h : ℤ) (∏ i, (D i : ℤ)) (t : ℤ) (n + 1)
  rw [← habs]
  exact exact_adjugate_kernel_of_progression
    (progressionMatrix D h t) hdet (progressionTarget D h t u)
    (progression_mod D h t) (progression_target_mod D h t u) _ hdvd

/-- Transport the adjugate row through the integral ambient change of basis. -/
theorem transfer_row_identity {I : Type*} [Fintype I] [DecidableEq I]
    (U V M : Matrix I I ℤ) (hVU : V * U = 1) (z : I → ℤ) :
    (U * M).transpose *ᵥ (V.transpose *ᵥ (M.adjugate.transpose *ᵥ z)) =
      M.det • z := by
  have hT : U.transpose * V.transpose = 1 := by
    rw [← Matrix.transpose_mul, hVU, Matrix.transpose_one]
  rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ U.transpose V.transpose,
    hT, Matrix.one_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.adjugate_mul, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Every integer relation, not just the chosen lattice generators, belongs to
the graph of the perturbed matrix. -/
theorem transfer_entire_kernel {I : Type*} [Fintype I] [DecidableEq I]
    (U V M : Matrix I I ℤ) (hUV : U * V = 1)
    (z : I → ℤ) (q : ℕ) (hq : 0 < q) (hdet : M.det = (q : ℤ))
    (hker : (Matrix.toLin' M).range.toAddSubgroup =
      (rowCharacter q (M.adjugate.transpose *ᵥ z)).ker)
    (x : I → ℤ) (y : ℤ)
    (hrel : (V.transpose *ᵥ (M.adjugate.transpose *ᵥ z)) ⬝ᵥ x + (q : ℤ) * y = 0) :
    ∃ w : I → ℤ, x = (U * M) *ᵥ w ∧ y = -(z ⬝ᵥ w) := by
  have hrel' : (M.adjugate.transpose *ᵥ z) ⬝ᵥ (V *ᵥ x) + (q : ℤ) * y = 0 := by
    simpa only [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec] using hrel
  have hmem : V *ᵥ x ∈ (Matrix.toLin' M).range.toAddSubgroup := by
    rw [hker]
    change (((M.adjugate.transpose *ᵥ z) ⬝ᵥ (V *ᵥ x) : ℤ) : ZMod q) = 0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    refine ⟨-y, ?_⟩
    linarith
  obtain ⟨w, hw⟩ := hmem
  change M *ᵥ w = V *ᵥ x at hw
  have hx : x = (U * M) *ᵥ w := by
    rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec]
  refine ⟨w, hx, ?_⟩
  rw [← hw, adjugate_character_identity, hdet] at hrel'
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  have hz : (q : ℤ) * ((z ⬝ᵥ w) + y) = 0 := by nlinarith [hrel']
  have hh := (mul_eq_zero.mp hz).resolve_left hqz
  linarith

end Erdos1Disproof
