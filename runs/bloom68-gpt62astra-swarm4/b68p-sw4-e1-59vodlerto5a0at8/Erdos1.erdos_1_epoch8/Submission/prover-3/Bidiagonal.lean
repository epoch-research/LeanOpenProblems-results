import FormalConjecturesUtil

/-!
# A saturated one-row extension of a diagonal matrix over `ℤ`

For a diagonal `s`, putting ones just below the diagonal, including one in a new
last row, makes the entire integer kernel of an explicit normal. The bottom
square minor is upper triangular with diagonal ones. This includes `d = 0`.
-/

namespace Erdos1
open Matrix Finset

/-- Matrix with diagonal `s` and a subdiagonal of ones, including in the final row. -/
def bidMat {d : ℕ} (s : Fin d → ℤ) : Matrix (Fin (d+1)) (Fin d) ℤ :=
  fun i j => (if i = j.castSucc then s j else 0) + (if i = j.succ then 1 else 0)

/-- Primitive normal (first coefficient `1`) of the bidiagonal matrix. -/
def bidWt {d : ℕ} (s : Fin d → ℤ) (i : Fin (d+1)) : ℤ :=
  (-1 : ℤ) ^ i.val * ∏ j ∈ univ.filter (fun j : Fin d => j.val < i.val), s j

@[simp] theorem bidWt_zero {d : ℕ} (s : Fin d → ℤ) : bidWt s 0 = 1 := by simp [bidWt]

theorem bidWt_succ {d : ℕ} (s : Fin d → ℤ) (j : Fin d) :
    bidWt s j.succ = - (s j * bidWt s j.castSucc) := by
  have hset : univ.filter (fun t : Fin d => t.val < j.succ.val) =
      insert j (univ.filter (fun t : Fin d => t.val < j.castSucc.val)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Fin.val_succ, Fin.val_castSucc, mem_insert]
    constructor
    · intro h
      by_cases he : i.val = j.val
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (by omega)
    · rintro (rfl | h) <;> omega
  have hj : j ∉ univ.filter (fun t : Fin d => t.val < j.castSucc.val) := by simp
  unfold bidWt
  rw [hset, prod_insert hj, Fin.val_succ, pow_succ, Fin.val_castSucc]
  ring

theorem bidWt_vecMul {d : ℕ} (s : Fin d → ℤ) : bidWt s ᵥ* bidMat s = 0 := by
  funext j
  change (∑ i, bidWt s i * bidMat s i j) = 0
  simp only [bidMat, mul_add, mul_ite, mul_zero, mul_one, sum_add_distrib, sum_ite_eq', mem_univ,
    if_true, bidWt_succ]
  ring

theorem bidMat_tail_det {d : ℕ} (s : Fin d → ℤ) :
    ((bidMat s).submatrix Fin.succ id).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · apply prod_eq_one
    intro i _
    change (if i.succ = i.castSucc then s i else 0) + (if i.succ = i.succ then (1:ℤ) else 0) = 1
    simp [Fin.ne_of_val_ne]
  · intro i j h
    change (if i.succ = j.castSucc then s j else 0) + (if i.succ = j.succ then (1:ℤ) else 0) = 0
    have h₁ : i.succ ≠ j.castSucc := by
      intro he
      have hv : i.val + 1 = j.val := congrArg Fin.val he
      have hv' : j.val < i.val := h
      omega
    have h₂ : i.succ ≠ j.succ := fun he => h.ne (Fin.succ_injective _ he).symm
    simp [h₁,h₂]

/-- Every integral zero of `bidWt s` is an integral combination of the bidiagonal columns. -/
theorem bidWt_ker_iff {d : ℕ} (s : Fin d → ℤ) (z : Fin (d+1) → ℤ) :
    (∑ i, bidWt s i * z i) = 0 ↔ ∃ x : Fin d → ℤ, bidMat s *ᵥ x = z := by
  have horth (x : Fin d → ℤ) : (∑ i, bidWt s i * (bidMat s *ᵥ x) i) = 0 := by
    change bidWt s ⬝ᵥ (bidMat s *ᵥ x) = 0
    rw [dotProduct_mulVec, bidWt_vecMul, zero_dotProduct]
  constructor
  · intro hz
    let R := (bidMat s).submatrix Fin.succ id
    have hR : IsUnit R.det := by rw [show R.det = 1 from bidMat_tail_det s]; exact isUnit_one
    let x : Fin d → ℤ := R⁻¹ *ᵥ (z ∘ Fin.succ)
    have hx : R *ᵥ x = z ∘ Fin.succ := by
      dsimp only [x]
      rw [mulVec_mulVec, mul_nonsing_inv _ hR, one_mulVec]
    have ht (i : Fin d) : (bidMat s *ᵥ x) i.succ = z i.succ := congrFun hx i
    refine ⟨x, funext (Fin.cases ?_ ht)⟩
    have h0 := horth x
    rw [Fin.sum_univ_succ] at hz h0
    simp only [bidWt_zero, one_mul, ht] at h0 hz
    omega
  · rintro ⟨x, rfl⟩
    exact horth x

end Erdos1
