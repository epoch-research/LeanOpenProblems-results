import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Tactic

namespace RootPow571.Algebra
open MvPolynomial
private theorem sep {K σ : Type} [Field K] (x y : σ → K) (h : x ≠ y) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ 1 ∧ eval x p = 1 ∧ eval y p = 0 := by
  have ⟨i, hi⟩ := Function.ne_iff.mp h
  let p : MvPolynomial σ K := C (x i - y i)⁻¹ * (X i + C (-y i))
  refine ⟨p, ?_, ?_, ?_⟩
  · calc p.totalDegree ≤ _ + _ := totalDegree_mul ..
         _ ≤ _ + max _ _ := Nat.add_le_add_left (totalDegree_add ..) _
         _ ≤ 1 := by simp
  · simp [p, ← sub_eq_add_neg, sub_ne_zero.mpr hi]
  · simp [p]

/-- Arbitrary interpolation values at m distinct multivariate points, with degree ≤ m−1. -/
theorem interpolatePoints {K σ I : Type} [Field K] [Fintype I] (v : I → σ → K)
    (hv : Function.Injective v) (values : I → K) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ Fintype.card I - 1 ∧ ∀ i, eval (v i) p = values i := by
  classical
  have H (i j : I) : ∃ p : MvPolynomial σ K,
      p.totalDegree ≤ 1 ∧ eval (v i) p = 1 ∧ (i ≠ j → eval (v j) p = 0) := by
    by_cases h : i = j
    · subst j; exact ⟨1, by simp, by simp, by simp⟩
    · obtain ⟨p, hd, h1, h0⟩ := sep (v i) (v j) (hv.ne h)
      exact ⟨p, hd, h1, fun _ ↦ h0⟩
  choose P hdeg h1 h0 using H
  let L (i : I) : MvPolynomial σ K := ∏ j ∈ Finset.univ.erase i, P i j
  have hL (i : I) : (L i).totalDegree ≤ Fintype.card I - 1 := by
    calc (L i).totalDegree ≤ _ := totalDegree_finsetProd ..
         _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j _ ↦ hdeg i j
         _ = _ := by simp
  have hii (i : I) : eval (v i) (L i) = 1 := by simp [L, h1]
  have hij {i j : I} (hne : i ≠ j) : eval (v j) (L i) = 0 := by
    simp only [L, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩) (h0 i j hne)
  refine ⟨∑ i, C (values i) * L i, totalDegree_finsetSum_le fun i _ ↦ ?_, ?_⟩
  · exact (totalDegree_mul ..).trans (by simpa using hL i)
  · intro i
    rw [map_sum, Finset.sum_eq_single i] <;> simp_all

end RootPow571.Algebra
