import Submission.HNSix.GridGeometry

/-! Evaluation of the boundary ray test. The strict inequalities are horizontal;
the vertical comparison is half-open, and so also works at the height of a vertex. -/
namespace HNSix.Degree.Grid
open Set
open scoped Classical
noncomputable section

def crossings (q a b : ℂ) : Bit := ray q a b + ray q b a

def above (q a : ℂ) : Bit := if q.im < a.im then 1 else 0

private theorem cross_between {q a b : ℂ} (ha : a.im ≤ q.im) (hb : q.im < b.im) :
    (AffineMap.lineMap a b ((q.im-a.im)/(b.im-a.im))).re ∈ Icc (min a.re b.re) (max a.re b.re) := by
  let t := (q.im-a.im)/(b.im-a.im)
  have hd : 0 < b.im - a.im := by linarith
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hd.le
  have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  change (AffineMap.lineMap a b t).re ∈ _
  simp only [AffineMap.lineMap_apply_module, Complex.add_re, Complex.smul_re, smul_eq_mul]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr (min_le_left a.re b.re)),
      mul_nonneg ht (sub_nonneg.mpr (min_le_right a.re b.re))]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr (le_max_left a.re b.re)),
      mul_nonneg ht (sub_nonneg.mpr (le_max_right a.re b.re))]

private theorem ray_left {q a b : ℂ} (ha : a.re ≤ q.re) (hb : b.re ≤ q.re) : ray q a b = 0 := by
  apply if_neg
  rintro ⟨h,h',e⟩
  exact e.not_ge ((cross_between h h').2.trans (max_le ha hb))

private theorem ray_right {q a b : ℂ} (ha : q.re < a.re) (hb : q.re < b.re) :
    ray q a b = if a.im ≤ q.im ∧ q.im < b.im then 1 else 0 := by
  by_cases h : a.im ≤ q.im ∧ q.im < b.im
  · have h' := (lt_min ha hb).trans_le (cross_between h.1 h.2).1
    simp [ray,h.1,h.2,h']
  · simp only [ray,if_neg h]; apply if_neg; exact fun e => h ⟨e.1,e.2.1⟩

theorem crossings_right {q a b : ℂ} (ha : q.re < a.re) (hb : q.re < b.re) :
    crossings q a b = above q a + above q b := by
  simp only [crossings,ray_right ha hb,ray_right hb ha,above]
  simp only [← not_lt (a := q.im) (b := a.im), ← not_lt (a := q.im) (b := b.im)]
  by_cases h : q.im < a.im <;> by_cases h' : q.im < b.im <;>
    simp [h,h',CharTwo.add_self_eq_zero]

/-- The boundary index is unchanged by arbitrary independent perturbations of the vertices
by at most 0.578, without requiring a homotopy-invariance theorem for polygonal paths. -/
theorem border_crossings {n} (hn : 0 < n) (P : Vertex n → ℂ)
    (hp : ∀ u, dist (P u) (point hn u).val ≤ (0.578 : ℝ)) {q : ℂ} (hq : q ∈ Core 8) :
    border (hor P (crossings q)) (ver P (crossings q)) = 1 := by
  have h (u : Vertex n) := coord_dist (P u) (point hn u).val
  simp only [point_re,point_im] at h
  obtain ⟨⟨q₁,q₂⟩,q₃,q₄⟩ := hq
  have bot (i : Fin (n+1)) : (P (i,0)).im ≤ q.im := by
    have e := (abs_le.mp ((h (i,0)).2.trans (hp _))).2
    simp only [coord_zero,sub_zero] at e; linarith
  have top (i : Fin (n+1)) : q.im < (P (i,Fin.last n)).im := by
    have e := (abs_le.mp ((h (i,Fin.last n)).2.trans (hp _))).1
    simp only [coord_last hn] at e; linarith
  have left (j : Fin (n+1)) : (P (0,j)).re ≤ q.re := by
    have e := (abs_le.mp ((h (0,j)).1.trans (hp _))).2
    simp only [coord_zero,sub_zero] at e; linarith
  have right (j : Fin (n+1)) : q.re < (P (Fin.last n,j)).re := by
    have e := (abs_le.mp ((h (Fin.last n,j)).1.trans (hp _))).1
    simp only [coord_last hn] at e; linarith
  have B (i : Fin n) : hor P (crossings q) i 0 = 0 := by
    simp [hor,crossings,ray,not_lt.mpr (bot _)]
  have T (i : Fin n) : hor P (crossings q) i (Fin.last n) = 0 := by
    simp [hor,crossings,ray,not_le.mpr (top _)]
  have L (j : Fin n) : ver P (crossings q) 0 j = 0 := by
    simp [ver,crossings,ray_left (left _) (left _)]
  have R (j : Fin n) : ver P (crossings q) (Fin.last n) j =
      above q (P (Fin.last n,j.castSucc)) + above q (P (Fin.last n,j.succ)) :=
    crossings_right (right _) (right _)
  simp only [border, B, T, L, R, add_zero, Finset.sum_const_zero, zero_add]
  rw [telescope (fun j => above q (P (Fin.last n,j)))]
  simp [above,not_lt.mpr (bot _),top]

end
end HNSix.Degree.Grid
