import Submission.PortIteration
import Submission.PortIntegral
import Submission.PortPrimitive
import Submission.PortScaleInt
import Submission.PortRuns

/-!
# Scalar rows from small lattice minors

A bounded perturbation makes the integer lattice primitive.  Its signed normal
is a row of the adjugate of an integral unimodular completion.  Thus every
integral relation on the normal is an integral combination of the lattice
columns; no saturation or index is lost in this step.
-/

namespace Erdos1.Port

open scoped BigOperators Matrix
open Erdos1.Radix

variable {d h : ℕ}

private theorem kernel_adjugate_last (A : Matrix (Fin (d+1)) (Fin d) ℤ)
    (W : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hu : IsUnit W.det)
    (hw : ∀ i j, W i j.castSucc = A i j) {x : Fin (d+1) → ℤ}
    (hx : (∑ i, x i * W.adjugate (Fin.last d) i) = 0) :
    ∃ z : Fin d → ℤ, A *ᵥ z = x := by
  let y := W⁻¹ *ᵥ x
  have hy : W *ᵥ y = x := by
    rw [show W *ᵥ y = (W * W⁻¹) *ᵥ x from Matrix.mulVec_mulVec .., Matrix.mul_nonsing_inv W hu, Matrix.one_mulVec]
  have hlast : y (Fin.last d) = 0 := by
    have h := congrArg (fun v : Fin (d+1) → ℤ => (W.adjugate *ᵥ v) (Fin.last d)) hy
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul] at h
    have he : (W.adjugate *ᵥ x) (Fin.last d) = 0 := by
      simpa only [Matrix.mulVec_apply_eq_sum, mul_comm] using hx
    rw [he] at h
    exact (mul_eq_zero.mp h).resolve_left hu.ne_zero
  refine ⟨fun j => y j.castSucc, ?_⟩
  funext i
  simpa only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_castSucc (fun j => W i j * y j), hw,
    hlast, mul_zero, add_zero] using congrFun hy i

private theorem row_from_completion (A : Matrix (Fin (d+1)) (Fin d) ℤ)
    (W : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hu : IsUnit W.det)
    (hw : ∀ i j, W i j.castSucc = A i j)
    (hshort : ∀ z : Fin d → ℤ, (∀ i, |(A *ᵥ z) i| < (2 : ℤ)^h) → z = 0) :
    NoSmallRelation (2^h) (fun i => (W.adjugate (Fin.last d) i).natAbs) := by
  let w := W.adjugate (Fin.last d)
  intro v hv hsum
  let x (i : Fin (d+1)) := if 0 ≤ w i then v i else -v i
  have habs (i) : |x i| = |v i| := by dsimp [x]; split <;> simp
  have hx (i) : x i * w i = v i * (w i).natAbs := by
    rw [Int.natCast_natAbs]
    by_cases h : 0 ≤ w i
    · simp [x, h, abs_of_nonneg h]
    · simp [x, h, abs_of_neg (lt_of_not_ge h)]
  have hrel : (∑ i, x i * w i) = 0 := by simpa only [hx] using hsum
  obtain ⟨z, hz⟩ := kernel_adjugate_last A W hu hw hrel
  have hz0 := hshort z fun i => by
    rw [hz, habs]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hv i
  have hx0 : x = 0 := by rw [← hz, hz0, Matrix.mulVec_zero]
  funext i
  have := habs i
  simpa [hx0, eq_comm] using this

private theorem natAbs_minor (A : Matrix (Fin (d+1)) (Fin d) ℤ)
    (W : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hw : ∀ i j, W i j.castSucc = A i j) (i) :
    (((W.adjugate (Fin.last d) i).natAbs : ℕ) : ℤ) = |(A.submatrix i.succAbove id).det| := by
  have hm : W.submatrix i.succAbove (Fin.last d).succAbove = A.submatrix i.succAbove id := by
    rw [Fin.succAbove_last]
    ext k j
    exact hw _ _
  rw [Int.natCast_natAbs, Matrix.adjugate_fin_succ_eq_det_submatrix, hm, abs_mul, abs_neg_one_pow, one_mul]

private theorem coeff_pos {q n : ℕ} {b : Fin n → ℕ} (hq : 1 < q)
    (hr : NoSmallRelation q b) (i : Fin n) : 0 < b i := by
  by_contra! he
  have hzero : b i = 0 := by omega
  let x (j : Fin n) : ℤ := if i = j then 1 else 0
  have hx : x = 0 := hr x (fun j => by
    by_cases heq : i = j <;> simp [x, heq] <;> omega) (by simp [x, ite_mul, hzero])
  have := congrFun hx i
  simp [x] at this

/-- The largest coefficient of a dyadically separated `(d+1)`-term row can be
made smaller than any prescribed positive multiple of `2^(h*d)`. -/
theorem exists_dyadic_row (m : ℚ) (hm : 0 < m) :
    ∃ (d h N : ℕ) (b : Fin (d+1) → ℕ), 0 < h ∧ N ≠ 0 ∧
      (∀ i, 0 < b i ∧ b i ≤ N) ∧ NoSmallRelation (2^h) b ∧ (N : ℚ) < m * (2 : ℚ)^(h*d) := by
  obtain ⟨d, _, B, μ, hshort, hμ, hsmall, hmin, hsum⟩ := exists_small_rect m hm
  have hd : (B.submatrix (Fin.last d).succAbove id).det ≠ 0 := by
    rw [← abs_pos, hmin]
    exact hμ
  obtain ⟨l, hl, A, hA, hsumA, hdetA⟩ := exists_integral_scale B hsum (by simpa using hd)
  obtain ⟨E, hE⟩ := exists_primitive_perturbation A hsumA hdetA
  obtain ⟨h, t, hh, hgrid, hbound⟩ := rectangular_choose_integer_scale B A E (l : ℚ) (by exact_mod_cast hl)
    hA m (fun i => (hmin i).trans_lt hsmall) hd hshort
  let T := t • A + E
  obtain ⟨W, hunit, hW⟩ := hE t
  let b (i : Fin (d+1)) := (W.adjugate (Fin.last d) i).natAbs
  have hr : NoSmallRelation (2^h) b := row_from_completion T W hunit hW hgrid
  have hq : 1 < 2^h := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  refine ⟨d, h, b k, b, hh, (coeff_pos hq hr k).ne', (fun i => ⟨coeff_pos hq hr i, hk i (Finset.mem_univ _)⟩), hr, ?_⟩
  have he : (b k : ℤ) = |(T.submatrix k.succAbove id).det| := natAbs_minor T W hW k
  have hc : (b k : ℚ) = (|(T.submatrix k.succAbove id).det| : ℤ) := by simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℚ)) he
  rw [hc]
  exact hbound k

end Erdos1.Port
