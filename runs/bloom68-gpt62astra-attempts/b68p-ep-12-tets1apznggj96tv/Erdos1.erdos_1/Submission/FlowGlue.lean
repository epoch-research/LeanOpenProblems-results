import Submission.FlowCore
import Submission.TransferDigits

/-!
# Gluing the binary-height blocks

The square chart is block diagonal. We keep one vector of coefficients across all
its blocks, so that just one extra coordinate will give the sum of their heights.
On a strictly short base output, the first `s` blocks contribute a height of
absolute value at most `2^s - 1`. This is too small to cancel an active block `s`.
-/

namespace Erdos1.TreeFlow

open Matrix Erdos1.TreeTransfer

private abbrev out {ι κ : Type*} [Fintype ι] (z : ι → ℤ) (C : Matrix ι κ ℚ) : κ → ℚ :=
  (fun i => (z i : ℚ)) ᵥ* C

/-- Invariant for the projected coordinates, before adjoining the height column. -/
private structure Glued {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ)
    (C : Matrix ι ι ℚ) (g : ι → ℚ) : Prop where
  det_le : |C.det| ≤ ((3 : ℚ) / 4)^s
  coeff_le : ∀ i, |g i| ≤ 1
  short : ∀ z : ι → ℤ, (∀ i, |out z C i| < 1) →
    |out z C ⬝ᵥ g| ≤ (2 : ℚ)^s - 1 ∧ (z ≠ 0 → 1 ≤ |out z C ⬝ᵥ g|)

private theorem Glued.relabel {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {s : ℕ} {C : Matrix ι ι ℚ} {g : ι → ℚ} (h : Glued s C g) (e : κ ≃ ι) :
    Glued s (C.submatrix e e) (g ∘ e) where
  det_le := by simpa using h.det_le
  coeff_le := fun i => h.coeff_le (e i)
  short := by
    intro z hs
    let u := z ∘ e.symm
    have he : out z (C.submatrix e e) = out u C ∘ e :=
      submatrix_vecMul_equiv C (fun i => (z i : ℚ)) e e
    rw [he] at hs ⊢
    rw [comp_equiv_dotProduct_comp_equiv]
    obtain ⟨hu, hu'⟩ := h.short u (fun i => by simpa using hs (e.symm i))
    refine ⟨hu, fun hz => hu' (fun h0 => hz ?_)⟩
    funext i
    simpa [u] using congrFun h0 (e i)

private theorem glued_charts (hb : ∀ j : ℕ, HasBlock (2^j)) (s : ℕ) :
    ∃ (d : ℕ) (C : Matrix (Fin d) (Fin d) ℚ) (g : Fin d → ℚ), Glued s C g := by
  induction s with
  | zero =>
    refine ⟨0, 1, 0, ?_⟩
    constructor
    · simp
    · intro i; exact i.elim0
    · intro z _
      simp [Subsingleton.elim z 0]
  | succ s ih =>
    obtain ⟨d, C, g, hC⟩ := ih
    obtain ⟨n, D, a, hD, ha, hlocal⟩ := hb s
    suffices h : Glued (s+1) (fromBlocks C 0 0 D) (Sum.elim g a) by
      exact ⟨d+n, _, _, h.relabel finSumFinEquiv.symm⟩
    constructor
    · rw [det_fromBlocks_zero₂₁, abs_mul, pow_succ]
      exact mul_le_mul hC.det_le hD (abs_nonneg _) (by positivity)
    · rintro (i | i)
      · exact hC.coeff_le i
      · exact ha i
    · intro z hs
      let x := z ∘ Sum.inl
      let y := z ∘ Sum.inr
      have he : out z (fromBlocks C 0 0 D) = Sum.elim (out x C) (out y D) := by
        simp [out, vecMul_fromBlocks, x, y, Function.comp_def]
      rw [he] at hs ⊢
      rw [sumElim_dotProduct_sumElim]
      obtain ⟨hx, hx'⟩ := hC.short x (fun i => hs (.inl i))
      by_cases h0 : y = 0
      · have hy : out y D = 0 := by
          funext i
          simp [out, h0, vecMul]
        rw [hy, zero_dotProduct, add_zero]
        constructor
        · rw [pow_succ]
          linarith only [hx, pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) s]
        · intro hz
          apply hx'
          intro h
          apply hz
          funext i
          cases i with
          | inl i => exact congrFun h i
          | inr i => exact congrFun h0 i
      · have hy : |out y D ⬝ᵥ a| = (2 : ℚ)^s := by
          exact_mod_cast hlocal y h0 (fun i => hs (.inr i))
        have hupper := abs_add_le (out x C ⬝ᵥ g) (out y D ⬝ᵥ a)
        have hlower := abs_sub_abs_le_abs_sub (out y D ⬝ᵥ a) (-(out x C ⬝ᵥ g))
        rw [abs_neg, sub_neg_eq_add, add_comm] at hlower
        rw [pow_succ]
        exact ⟨by linarith only [hx, hy, hupper], fun _ => by linarith only [hx, hy, hlower]⟩

/-- `[I | g]` on the right of the glued square chart keeps all projected columns
and appends their linear combination with coefficients `g`. -/
private def heightExtension {d : ℕ} (g : Fin d → ℚ) : Rect d ℚ :=
  Matrix.of fun i => Fin.snoc (α := fun _ => ℚ) ((1 : Matrix (Fin d) (Fin d) ℚ) i) (g i)

private theorem vecMul_heightExtension {d : ℕ} (g v : Fin d → ℚ) :
    v ᵥ* heightExtension g = Fin.snoc (α := fun _ => ℚ) v (v ⬝ᵥ g) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [heightExtension, vecMul]
  · simp [heightExtension, vecMul, dotProduct, one_apply, mul_ite]

private theorem minor_heightExtension_last {d : ℕ} (g : Fin d → ℚ) :
    minor (heightExtension g) (Fin.last d) = 1 := by
  have h : (heightExtension g).submatrix id (Fin.last d).succAbove = 1 := by
    ext i j
    simp [heightExtension]
  rw [minor, h, det_one]

/-- The signed minors of `[I | g]` annihilate each of its rows. The last minor
is one, so the minor from deleting column `i` has absolute value `|g i|`. -/
private theorem abs_minor_heightExtension_castSucc {d : ℕ} (g : Fin d → ℚ) (i : Fin d) :
    |minor (heightExtension g) i.castSucc| = |g i| := by
  let A := heightExtension g
  have hz : (augment (A i) A).det = 0 :=
    det_zero_of_row_eq (i := 0) (j := i.succ) i.succ_ne_zero.symm rfl
  rw [det_succ_row_zero] at hz
  change ∑ j : Fin (d+1), (-1 : ℚ)^(j : ℕ) * A i j * minor A j = 0 at hz
  rw [Fin.sum_univ_castSucc, minor_heightExtension_last] at hz
  have h : (-1 : ℚ)^(i : ℕ) * minor A i.castSucc + (-1)^d * g i = 0 := by
    simpa [A, heightExtension, one_apply, mul_ite, ite_mul] using hz
  simpa [abs_mul, abs_pow] using congrArg abs (eq_neg_of_add_eq_zero_left h)

/-- Binary-height blocks with uniformly contracting determinants give admissible
rational rectangular charts with all maximal minors arbitrarily small. -/
theorem small_matrices_of_blocks (hb : ∀ j : ℕ, HasBlock (2^j)) :
    ∀ w : ℚ, 0 < w → ∃ (d : ℕ) (B : Rect d ℚ), Admissible B ∧ ∀ j, |minor B j| ≤ w := by
  intro w hw
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one hw (by norm_num : (3 : ℚ) / 4 < 1)
  obtain ⟨d, C, g, hC⟩ := glued_charts hb s
  refine ⟨d, C * heightExtension g, ?_, ?_⟩
  · intro z hz
    by_contra! hall
    have he : out z (C * heightExtension g) =
        Fin.snoc (α := fun _ => ℚ) (out z C) (out z C ⬝ᵥ g) := by
      unfold out
      rw [← vecMul_vecMul, vecMul_heightExtension]
    change ∀ j, |out z (C * heightExtension g) j| < 1 at hall
    rw [he] at hall
    have hbase := hC.short z (fun i => by simpa using hall i.castSucc)
    exact (not_lt_of_ge (hbase.2 hz)) (by simpa using hall (Fin.last d))
  · intro j
    have hle : |minor (heightExtension g) j| ≤ 1 := by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [minor_heightExtension_last]
      · rw [abs_minor_heightExtension_castSucc]
        exact hC.coeff_le i
    calc
      |minor (C * heightExtension g) j| = |C.det| * |minor (heightExtension g) j| := by
        unfold minor
        rw [submatrix_mul C _ id id _ Function.bijective_id, submatrix_id_id, det_mul, abs_mul]
      _ ≤ |C.det| := mul_le_of_le_one_right (abs_nonneg _) hle
      _ ≤ w := hC.det_le.trans hs.le

end Erdos1.TreeFlow
