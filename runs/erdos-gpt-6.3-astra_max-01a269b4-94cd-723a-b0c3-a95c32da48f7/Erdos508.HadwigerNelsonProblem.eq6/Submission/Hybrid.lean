import Submission.Near

namespace Near508

/-- A segment slightly shorter than one can be replaced by three unit edges,
with the two intermediate vertices close to the opposite endpoints. -/
private theorem unit_detour {x y : ℂ} {r : ℝ} (hr : 0 < r) (h₀ : 0 < dist x y)
    (hl : 1 - r^2 < dist x y) (hu : dist x y < 1) :
    ∃ p q, dist x p = 1 ∧ dist p q = 1 ∧ dist q y = 1 ∧
      dist p y < r ∧ dist q x < r := by
  set d := dist x y
  let v := (y - x) / (d : ℂ)
  have nv : ‖v‖ = 1 := by
    have nd : ‖y - x‖ = d := by rw [← dist_eq_norm, dist_comm]
    unfold v
    rw [norm_div, nd, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h₀, div_self h₀.ne']
  have yv : y = x + (d : ℂ) * v := by
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast h₀.ne'
    unfold v
    rw [mul_div_cancel₀ _ hd]; ring
  let a := (d + 1) / 2
  let b := Real.sqrt (1 - a^2)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := by unfold a; linarith
  have hb : b^2 = 1 - a^2 := Real.sq_sqrt (by nlinarith)
  let w : ℂ := ⟨a, b⟩
  have ns (t : ℝ) : ‖w - (t : ℂ)‖ ^ 2 = (a - t)^2 + (1 - a^2) := by
    have e := Complex.sq_norm_sub_sq_re (w - (t : ℂ))
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero, show w.re = a from rfl, show w.im = b from rfl, hb] at e
    linarith
  have nw : ‖w‖ = 1 := by
    have e := ns 0
    rw [Complex.ofReal_zero, sub_zero] at e
    nlinarith [norm_nonneg w]
  have nw' : ‖w - 1 - (d : ℂ)‖ = 1 := by
    have e := ns (1 + d)
    rw [Complex.ofReal_add, Complex.ofReal_one, ← sub_sub] at e
    unfold a at e
    nlinarith [norm_nonneg (w - 1 - (d : ℂ))]
  have near₁ : ‖w - 1‖ < r := by
    have e := ns 1
    rw [Complex.ofReal_one] at e
    unfold a at e
    nlinarith
  have near₂ : ‖w - (d : ℂ)‖ < r := by
    have e := ns d
    unfold a at e
    nlinarith
  refine ⟨x + w * v, x + (w - 1) * v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, nv, nw, one_mul]
  · rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_mul, sub_sub_cancel, one_mul, nv]
  · rw [yv, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_mul, norm_mul, nw', nv, one_mul]
  · rw [yv, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_mul, norm_mul, nv, mul_one]
    exact near₂
  · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, nv, mul_one]
    exact near₁

/-- If four colors are selected in a proper six-coloring of the unit graph,
then one of those four colors realizes a distance arbitrarily close to one. -/
theorem mixed (f : EuclideanSpace ℝ (Fin 2) → Fin 6)
    (h : ∀ x y, dist x y = 1 → f x ≠ f y) (A : Finset (Fin 6)) (ha : A.card = 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x y, f x ∈ A ∧ f x = f y ∧ |dist x y - 1| < ε ∧ ‖x‖ ≤ 21 ∧ ‖y‖ ≤ 21 := by
  let r := min 1 (ε / 4)
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hrε : r ≤ ε / 4 := min_le_right _ _
  -- Choose a nearby representative in A whenever possible.
  have reps (x : EuclideanSpace ℝ (Fin 2)) :
      ∃ z, dist z x < r ∧ (f z ∉ A → z = x ∧ ∀ w, dist w x < r → f w ∉ A) := by
    by_cases hx : ∃ z, dist z x < r ∧ f z ∈ A
    · obtain ⟨z,hz,hA⟩ := hx
      exact ⟨z,hz,fun hn => (hn hA).elim⟩
    · exact ⟨x,by simpa using hr,fun _ => ⟨rfl,fun w hw hwA => hx ⟨w,hw,hwA⟩⟩⟩
  choose g dg uncovered using reps
  have small : (r / 2)^2 < r := by nlinarith
  obtain ⟨x,y,eq,lo,hi,bx,by'⟩ := dense_mono (fun x => f (g x))
    (show 0 < 1 - (r / 2)^2 by linarith) (show 1 - (r / 2)^2 < 1 by
      linarith [sq_pos_of_pos hr])
  by_cases hx : f (g x) ∈ A
  · refine ⟨g x,g y,hx,eq,abs_lt.mpr ?_,?_,?_⟩
    case refine_2 =>
      have h := dist_triangle (g x) x 0
      simp only [dist_zero_right] at h
      nlinarith [dg x]
    case refine_3 =>
      have h := dist_triangle (g y) y 0
      simp only [dist_zero_right] at h
      nlinarith [dg y]
    have upper := dist_triangle4 (g x) x y (g y)
    have lower := dist_triangle4 x (g x) (g y) y
    rw [dist_comm y (g y)] at upper
    rw [dist_comm x (g x)] at lower
    constructor <;> linarith [dg x, dg y]
  -- The two uncovered neighborhoods contain only the two remaining colors.
  have hy : f (g y) ∉ A := by rwa [← eq]
  obtain ⟨ex,hx'⟩ := uncovered x hx
  obtain ⟨ey,hy'⟩ := uncovered y hy
  rw [ex,ey] at eq
  let E := Complex.orthonormalBasisOneI.repr
  obtain ⟨u,rfl⟩ := E.surjective x
  obtain ⟨v,rfl⟩ := E.surjective y
  rw [E.isometry.dist_eq] at lo hi
  obtain ⟨p,q,hp,hpq,hq,dp,dq⟩ := unit_detour hr (x := u) (y := v)
    (by linarith) (by nlinarith) hi
  have ne₁ := h (E u) (E p) (by rw [E.isometry.dist_eq,hp])
  have ne₂ := h (E p) (E q) (by rw [E.isometry.dist_eq,hpq])
  have ne₃ := h (E q) (E v) (by rw [E.isometry.dist_eq,hq])
  have hc : (Finset.univ \ A).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),ha]
    simp
  obtain ⟨a,b,_,hab⟩ := Finset.card_eq_two.mp hc
  have colors (w) (hw : f w ∉ A) : f w = a ∨ f w = b := by
    have hw' : f w ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hw⟩
    simpa [hab] using hw'
  have c₁ := colors _ (hx' (E u) (by simpa using hr))
  have c₂ := colors _ (hy' (E p) (by rw [E.isometry.dist_eq]; exact dp))
  have c₃ := colors _ (hx' (E q) (by rw [E.isometry.dist_eq]; exact dq))
  exfalso
  grind only

end Near508


