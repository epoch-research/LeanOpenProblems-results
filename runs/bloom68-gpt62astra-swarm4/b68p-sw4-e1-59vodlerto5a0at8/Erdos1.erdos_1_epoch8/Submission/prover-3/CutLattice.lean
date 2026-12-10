import FormalConjecturesUtil

/-!
# Cutting a square cube-admissible lattice to a rectangular one

Reindex the distinguished input as the last coordinate and delete it. Extending an
integer vector by zero recovers the action of the square matrix. Its determinant
is the distinguished column sum times the determinant of the top square minor.
-/

namespace Erdos1

open Matrix
open scoped BigOperators

/-- Number a finite pointed type by `Fin (n+1)` with the distinguished point last. -/
theorem cutLattice_equiv_last {τ : Type*} [Fintype τ] (d : τ) :
    ∃ (n : ℕ) (e : τ ≃ Fin (n+1)), e d = Fin.last n := by
  have hcard : 0 < Fintype.card τ := Fintype.card_pos_iff.mpr ⟨d⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
  let e : τ ≃ Fin (n+1) := Fintype.equivFinOfCardEq hn
  exact ⟨n, e.trans (Equiv.swap (e d) (Fin.last n)), by simp⟩

/-- When only the last column sum can be nonzero, the determinant factors without
any sign: the last-row, last-column cofactor is the top principal minor. -/
theorem cutLattice_det_last {n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (n+1)) (Fin (n+1)) R) {H : R}
    (hcol : ∀ j, (∑ i, B i j) = if j = Fin.last n then H else 0) :
    B.det = H * (B.submatrix Fin.castSucc Fin.castSucc).det := by
  have hzero (j : Fin (n+1)) (hj : j ≠ Fin.last n) : ∑ i, B i j = 0 := by
    simpa [hj] using hcol j
  rw [det_eq_sum_column_mul_submatrix_succAbove_succAbove_det B (Fin.last n) (Fin.last n) hzero,
    hcol, if_pos rfl, Fin.succAbove_last, Fin.val_last, Even.neg_one_pow ⟨n, rfl⟩, one_mul]

/-- Dropping the last input preserves cube-admissibility: extend the parameter by a zero. -/
theorem cutLattice_drop_last_admissible {ι : Type*} {n : ℕ} (B : Matrix ι (Fin (n+1)) ℚ)
    (hadm : ∀ z : Fin (n+1) → ℤ, (∀ i, |(B *ᵥ (fun j ↦ (z j : ℚ))) i| < 1) → z = 0) :
    ∀ z : Fin n → ℤ,
      (∀ i, |(B.submatrix id Fin.castSucc *ᵥ (fun j ↦ (z j : ℚ))) i| < 1) → z = 0 := by
  intro z hz
  let w : Fin (n+1) → ℤ := Fin.snoc z 0
  have hw : w = 0 := hadm w fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, w, Fin.snoc_castSucc,
      Fin.snoc_last, Int.cast_zero, mul_zero, add_zero, submatrix_apply, id_eq] using hz i
  funext j
  simpa only [w, Fin.snoc_castSucc, Pi.zero_apply] using congrFun hw j.castSucc

/-- Cut a square, pointed lattice down to a column-sum-zero rectangular lattice.
The inputs may be indexed by any finite type, including a singleton. -/
theorem cutLattice_of_square {τ : Type*} [Fintype τ] [DecidableEq τ]
    (B : Matrix τ τ ℚ) (d : τ) {H ε : ℚ} (hdet : B.det ≠ 0) (hH : 0 < H)
    (hcol : ∀ j, (∑ i, B i j) = if j = d then H else 0) (hsmall : |B.det| < ε * H)
    (hadm : ∀ z : τ → ℤ, (∀ i, |(B *ᵥ (fun j ↦ (z j : ℚ))) i| < 1) → z = 0) :
    ∃ (n : ℕ) (A : Matrix (Fin (n+1)) (Fin n) ℚ),
      (∀ j, ∑ i, A i j = 0) ∧ 0 < |(A.submatrix Fin.castSucc id).det| ∧
      |(A.submatrix Fin.castSucc id).det| < ε ∧
      ∀ z : Fin n → ℤ, (∀ i, |(A *ᵥ (fun j ↦ (z j : ℚ))) i| < 1) → z = 0 := by
  obtain ⟨n, e, he⟩ := cutLattice_equiv_last d
  let C := B.submatrix e.symm e.symm
  let A := C.submatrix id Fin.castSucc
  have hCcol (j : Fin (n+1)) : (∑ i, C i j) = if j = Fin.last n then H else 0 := by
    calc
      (∑ i, C i j) = ∑ i, B i (e.symm j) := e.symm.sum_comp (fun i ↦ B i (e.symm j))
      _ = _ := by simp only [hcol, e.symm_apply_eq, he]
  have hfactor : B.det = H * (A.submatrix Fin.castSucc id).det :=
    (det_submatrix_equiv_self e.symm B).symm.trans (cutLattice_det_last C hCcol)
  refine ⟨n, A, ?_, ?_, ?_, cutLattice_drop_last_admissible C ?_⟩
  · intro j
    exact (hCcol j.castSucc).trans (if_neg (Fin.castSucc_ne_last j))
  · apply abs_pos.mpr
    intro hm
    exact hdet (by rw [hfactor, hm, mul_zero])
  · apply (mul_lt_mul_iff_left₀ hH).mp
    simpa only [hfactor, abs_mul, abs_of_pos hH, mul_comm H] using hsmall
  · intro z hz
    have hz₀ : z ∘ e = 0 := hadm (z ∘ e) fun i ↦ by
      simpa only [C, submatrix_mulVec_equiv, Function.comp_def, Equiv.symm_symm,
        Equiv.symm_apply_apply] using hz (e i)
    funext j
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] using
      congrFun hz₀ (e.symm j)

/-- A rectangular witness can always be taken to have at least one column. A rank-zero
minor has determinant `1`, so in that case the column `(1,-1)` works at the same bound. -/
theorem cutLattice_positive_rank {ε : ℚ}
    (hex : ∃ (n : ℕ) (A : Matrix (Fin (n+1)) (Fin n) ℚ),
      (∀ j, ∑ i, A i j = 0) ∧ 0 < |(A.submatrix Fin.castSucc id).det| ∧
      |(A.submatrix Fin.castSucc id).det| < ε ∧
      ∀ z : Fin n → ℤ, (∀ i, |(A *ᵥ (fun j ↦ (z j : ℚ))) i| < 1) → z = 0) :
    ∃ n ≥ 1, ∃ A : Matrix (Fin (n+1)) (Fin n) ℚ,
      (∀ j, ∑ i, A i j = 0) ∧ 0 < |(A.submatrix Fin.castSucc id).det| ∧
      |(A.submatrix Fin.castSucc id).det| < ε ∧
      ∀ z : Fin n → ℤ, (∀ i, |(A *ᵥ (fun j ↦ (z j : ℚ))) i| < 1) → z = 0 := by
  obtain ⟨n, A, hcol, hpos, hsmall, hadm⟩ := hex
  cases n with
  | succ n => exact ⟨n+1, Nat.succ_le_succ (Nat.zero_le n), A, hcol, hpos, hsmall, hadm⟩
  | zero =>
    have hε : 1 < ε := by simpa only [det_isEmpty, abs_one] using hsmall
    let A₁ : Matrix (Fin 2) (Fin 1) ℚ := fun i _ ↦ if i = 0 then 1 else -1
    have h₁ : (A₁.submatrix Fin.castSucc id).det = 1 := by
      rw [det_fin_one]; rfl
    refine ⟨1, le_rfl, A₁, ?_, ?_, ?_, ?_⟩
    · intro j
      simp [A₁, Fin.sum_univ_two]
    · rw [h₁, abs_one]; exact zero_lt_one
    · rwa [h₁, abs_one]
    · intro z hz
      have h : |(z 0 : ℚ)| < 1 := by simpa [A₁, Matrix.mulVec, dotProduct] using hz 0
      have hz₀ : z 0 = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast h)
      funext j
      rw [Subsingleton.elim j 0]
      exact hz₀

end Erdos1
