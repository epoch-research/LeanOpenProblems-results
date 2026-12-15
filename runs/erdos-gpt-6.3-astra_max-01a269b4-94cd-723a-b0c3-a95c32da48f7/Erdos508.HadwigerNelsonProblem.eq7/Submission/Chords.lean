import FormalConjecturesUtil

/-! # Squared chords as polynomials in the cosine -/

namespace Erdos508.Average.Chords
open Polynomial Set
noncomputable section

def site (i : ℤ) (r t : ℝ) : ℂ :=
  ⟨r * Real.cos (i * Real.arccos t), r * Real.sin (i * Real.arccos t)⟩

def chord (i j : ℤ) (r q : ℝ) :=
  C (r^2+q^2) - C (2*r*q) * Chebyshev.T ℝ (i-j)

lemma norm_site (i : ℤ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖site i r t‖ = r := by
  apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
  unfold site
  rw [Complex.sq_norm,Complex.normSq_mk]
  linear_combination r^2 * Real.sin_sq_add_cos_sq (i * Real.arccos t)

lemma square (i j : ℤ) (r q : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    ‖site j q t - site i r t‖ ^ 2 = eval t (chord i j r q) := by
  have h : eval t (Chebyshev.T ℝ (i-j)) = Real.cos ((i:ℝ)*Real.arccos t - j*Real.arccos t) := by
    simpa only [Real.cos_arccos ht.1.le ht.2.le, Int.cast_sub, sub_mul] using
      Chebyshev.T_real_cos (Real.arccos t) (i-j)
  simp only [chord, eval_sub,eval_C,eval_mul,h,Real.cos_sub,site,Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  linear_combination r^2 * Real.sin_sq_add_cos_sq (i * Real.arccos t) +
    q^2 * Real.sin_sq_add_cos_sq (j * Real.arccos t)

lemma degree {i j : ℤ} (e : i ≠ j) {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    0 < (chord i j r q).natDegree := by
  have a : 0 < (C (2*r*q) * Chebyshev.T ℝ (i-j)).natDegree := by
    rw [natDegree_C_mul (by positivity), Chebyshev.natDegree_T]
    exact Int.natAbs_pos.mpr (sub_ne_zero.mpr e)
  unfold chord
  rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_C];exact a)]
  exact a

lemma good_angle (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ t ∈ Ioo (-1:ℝ) 1, ∀ i j : Fin n, i ≠ j → 0 < eval t (chord i.val j.val r r) := by
  let bad (i j : Fin n) := {t | i ≠ j ∧ IsRoot (chord i.val j.val r r) t}
  have hb (i j) : (bad i j).Finite := by
    by_cases e : i = j
    · simp [bad,e]
    · have u := degree (i := (i.val : ℤ)) (j := j.val) (by omega) hr hr
      have ne : chord i.val j.val r r ≠ 0 := fun h => by simp [h] at u
      exact (finite_setOfPred_isRoot ne).subset fun _ ht => ht.2
  obtain ⟨t,ht,avoid⟩ := (Ioo_infinite (show (-1:ℝ) < 1 by norm_num)).exists_notMem_finite
    (finite_iUnion fun i => finite_iUnion (hb i))
  refine ⟨t,ht,?_⟩
  intro i j hij
  apply lt_of_le_of_ne
  · rw [← square _ _ _ _ ht]; exact sq_nonneg _
  · exact fun h => avoid (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hij,h.symm⟩⟩)

end
end Erdos508.Average.Chords
