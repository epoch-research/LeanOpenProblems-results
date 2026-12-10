import Submission.Proof.LocalDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Paying for pole digits by elementary row operations

At a specified lift, one constant residue digit can be canceled in all rows
except a pivot. Multiply just the pivot by the base uniformizer. This raises
the common order threshold by one at that lift, never decreases it at another
lift, and costs at most one order in *any* determinant of the rows.
-/

namespace Audit104.DiscBudget
open Height LocalDeriv
noncomputable section
open scoped Classical WithZero
variable {k K F ι σ : Type*} [Field k] [Field K] [Field F]

section Orders
variable [Algebra k F] {P : Place k F} {x y : F} {l m : ℤ}

theorem orderGE_iff : AtLeast P l x ↔ P.valuation x ≤ WithZero.exp (-l) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [AtLeast]
  · simp only [AtLeast, hx, false_or, P.valuation_eq_exp_neg_ord hx, WithZero.exp_le_exp, neg_le_neg_iff]

private theorem ge_sub (hx : AtLeast P l x) (hy : AtLeast P l y) : AtLeast P l (x-y) :=
  orderGE_iff.2 ((P.valuation.map_sub x y).trans (max_le (orderGE_iff.1 hx) (orderGE_iff.1 hy)))

theorem ge_mul (hx : AtLeast P l x) (hy : AtLeast P m y) : AtLeast P (l+m) (x*y) := by
  rw [orderGE_iff, map_mul, neg_add, WithZero.exp_add]
  exact mul_le_mul' (orderGE_iff.mp hx) (orderGE_iff.mp hy)

private theorem ge_smul (hy : AtLeast P l y) (c : k) : AtLeast P l (c • y) := by
  rw [Algebra.smul_def, ← zero_add l]
  exact ge_mul (Or.inr (P.ord_algebraMap c).ge) hy

private theorem cancel_digit [IsAlgClosed k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FunctionField k F] (hx : AtLeast P l x) (hy : y ≠ 0) (hyl : P.ord y = l) :
    ∃ c : k, AtLeast P (l+1) (x-c • y) := by
  rcases eq_or_ne x 0 with rfl | hx₀
  · exact ⟨0, Or.inl (by simp)⟩
  have hxy : x/y ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by
    rw [P.ord_div hx₀ hy, hyl]; exact sub_nonneg.mpr (hx.resolve_left hx₀))
  obtain ⟨c,hc⟩ := exists_residue P hxy
  refine ⟨c, ?_⟩
  have he : x-c • y = (x/y - algebraMap k F c)*y := by rw [Algebra.smul_def]; field_simp
  rw [he, add_comm]
  apply ge_mul _ (Or.inr hyl.ge)
  rcases eq_or_ne (x/y - algebraMap k F c) 0 with h | h
  · exact Or.inl h
  · exact Or.inr ((P.valuation_lt_one_iff_ord_pos h).1 hc)

end Orders

section Matrix
variable [Algebra K F] [Fintype ι]

/-- Determinant of a family after applying any one linear coordinate map. -/
def rowDet (φ : F →ₗ[K] (ι → K)) (v : ι → F) : K := (Matrix.of (fun i ↦ φ (v i))).det

private theorem rowDet_cancel [Algebra k F] [Algebra k K] [IsScalarTower k K F]
    (φ : F →ₗ[K] (ι → K)) (v : ι → F) (s : ι) (c : ι → k) (hc : c s = 0) :
    rowDet φ (fun i ↦ v i - c i • v s) = rowDet φ v := by
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i ↦ -algebraMap k K (c i)) s (by simp [hc])
  intro i j
  change φ (v i - c i • v s) j = φ (v i) j + -algebraMap k K (c i) * φ (v s) j
  rw [← IsScalarTower.algebraMap_smul K (c i) (v s), map_sub, map_smul]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul, sub_eq_add_neg]

private theorem rowDet_update (φ : F →ₗ[K] (ι → K)) (v : ι → F) (s : ι) (z : K) :
    rowDet φ (Function.update v s (z • v s)) = z * rowDet φ v := by
  let M := Matrix.of (fun i ↦ φ (v i))
  have he : Matrix.of (fun i ↦ φ (Function.update v s (z • v s) i)) = M.updateRow s (z • M s) := by
    ext i j
    by_cases h : i = s <;> simp [M, h, Function.update_of_ne]
  simp only [rowDet, he, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]; rfl

end Matrix

variable [IsAlgClosed k] [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F] [Fintype ι]
local notation "K₀" => RatFunc k

private theorem raise_digit (P : σ → Place k F) (j : σ) (l : σ → ℤ) (z : K₀)
    (hz : ∀ u, 0 < (P u).ord (algebraMap K₀ F z)) (v : ι → F)
    (hv : ∀ u i, AtLeast (P u) (l u) (v i)) :
    ∃ (v' : ι → F) (m : ℕ), m ≤ 1 ∧
      (∀ u i, AtLeast (P u) (if u = j then l u + 1 else l u) (v' i)) ∧
      ∀ φ : F →ₗ[K₀] (ι → K₀), rowDet φ v' = z^m * rowDet φ v := by
  by_cases hall : ∀ i, AtLeast (P j) (l j + 1) (v i)
  · refine ⟨v, 0, by decide, fun u i ↦ ?_, by simp⟩
    split_ifs with h
    · subst u; apply hall
    · apply hv
  push Not at hall
  obtain ⟨s,hs⟩ := hall
  have hs₀ : v s ≠ 0 := fun h ↦ hs (Or.inl h)
  have hsl : (P j).ord (v s) = l j := by
    have h := (hv j s).resolve_left hs₀
    have h' : ¬l j + 1 ≤ (P j).ord (v s) := fun h ↦ hs (Or.inr h)
    omega
  choose a ha using fun i ↦ cancel_digit (hv j i) hs₀ hsl
  let c := Function.update a s 0
  let w (i : ι) := v i - c i • v s
  have hws : w s = v s := by simp [w,c]
  let v' := Function.update w s (z • w s)
  refine ⟨v', 1, by decide, fun u i ↦ ?_, fun φ ↦ ?_⟩
  · by_cases hi : i = s
    · subst i
      simp only [v', Function.update_self, hws, Algebra.smul_def]
      have h := ge_mul (Or.inr (hz u) : AtLeast (P u) 1 (algebraMap K₀ F z)) (hv u s)
      exact h.imp_right fun h ↦ by split <;> omega
    · rw [show v' i = v i - a i • v s by simp [v',w,c,Function.update_of_ne hi]]
      split_ifs with h
      · subst u; exact ha i
      · exact ge_sub (hv u i) (ge_smul (hv u s) _)
  · dsimp only [v']
    rw [rowDet_update, pow_one, rowDet_cancel φ v s c (Function.update_self ..)]

/-- Clear a list of local deficits in a single family. The same row changes
work for every downstream matrix of linear forms, with determinant factor
`z^m` and `m` at most the **sum** of the deficits (not rank times that sum). -/
theorem clear_digits [Fintype σ] (P : σ → Place k F) (z : K₀)
    (hz : ∀ u, 0 < (P u).ord (algebraMap K₀ F z)) (target : σ → ℤ) (w : σ → ℕ)
    (v : ι → F) (hv : ∀ u i, AtLeast (P u) (target u - w u) (v i)) :
    ∃ (v' : ι → F) (m : ℕ), m ≤ ∑ u, w u ∧ (∀ u i, AtLeast (P u) (target u) (v' i)) ∧
      ∀ φ : F →ₗ[K₀] (ι → K₀), rowDet φ v' = z^m * rowDet φ v := by
  induction hn : ∑ u, w u using Nat.strong_induction_on generalizing w v with
  | h n ih =>
    by_cases hall : ∀ u, w u = 0
    · exact ⟨v,0, Nat.zero_le _, fun u i ↦ by simpa [hall] using hv u i, by simp⟩
    push Not at hall
    obtain ⟨j,hj⟩ := hall
    let w' := Function.update w j (w j - 1)
    have hsum : (∑ u, w' u) + 1 = ∑ u, w u := by
      have h := Finset.sum_update_of_mem (Finset.mem_univ j) w (w j)
      rw [Function.update_eq_self] at h
      rw [Finset.sum_update_of_mem (Finset.mem_univ j) w (w j - 1), h]; omega
    obtain ⟨v', m, hm, hv', he⟩ := raise_digit P j (fun u ↦ target u - w u) z hz v hv
    have hb (u i) : AtLeast (P u) (target u - w' u) (v' i) := by
      have h := hv' u i
      by_cases hu : u = j
      · subst u
        simp only [ite_true, w', Function.update_self] at *
        convert h using 2; omega
      · simpa [w',hu,Function.update_of_ne] using h
    obtain ⟨v'',m',hm',hv'',he'⟩ := ih (∑ u, w' u) (by omega) w' v' hb rfl
    refine ⟨v'', m' + m, by omega, hv'', fun φ ↦ ?_⟩
    rw [he', he, pow_add, mul_assoc]

end
end Audit104.DiscBudget
