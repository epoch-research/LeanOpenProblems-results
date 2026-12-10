import Submission.Radial.Lift

/-! # Constancy on each infinitesimal nonzero-radius halo

On the whole transferred plane the profile at squared radius `1+v` is a
bounded orthogonal coefficient on the additive infinitesimal group: realize it
between coordinates on perpendicular axes with squared norms `1/2+v+w` and
`1/2-w`. Polynomial averaging identifies all entries of the Boolean cube
except the diagonal and the directed unit edges. The uniform tensor test then
forces the exceptional value to equal the ordinary mean.
-/
noncomputable section
namespace Radial
open scoped InnerProductSpace
open CirclePoly

private def axRe (v : I) : Plane := ⟨hsqrt (1/2 + (v : ℝ*)), 0⟩
private def axIm (v : I) : Plane := ⟨0, hsqrt (1/2 - (v : ℝ*))⟩

private theorem Axes (v w : I) : (axRe (v+w) - axIm w).norm = 1 + (v : ℝ*) := by
  have hp : |((v+w : I) : ℝ*)| < (1:ℝ*)/2 := (v+w).property (1/2) (by norm_num)
  have hq : |(w : ℝ*)| < (1:ℝ*)/2 := w.property (1/2) (by norm_num)
  have hv : 0 ≤ 1/2 + ((v+w : I) : ℝ*) := by linarith [(abs_lt.mp hp).1]
  have hw : 0 ≤ 1/2 - (w : ℝ*) := by linarith [(abs_lt.mp hq).2]
  simp only [norm_eq_squares, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, axRe, axIm,
    sub_zero, zero_sub, neg_sq, sq_hsqrt hv, sq_hsqrt hw]
  rw [AddSubgroup.coe_add]; ring

private def stretch (s : I) : Plane := algebraMap ℝ* Plane (hsqrt (1 + (s : ℝ*)))
private theorem stretch_norm (s : I) : (stretch s).norm = 1 + (s : ℝ*) := by
  rw [stretch, QuadraticAlgebra.norm_algebraMap, sq_hsqrt (one_add_pos s).le]

private def Xpt (s : I) {m : ℕ} (t : I) (b : Cube.Vertex m) : Plane :=
  stretch s * (1 - vertexPoint b (r t))
private def Ypt (s : I) {m : ℕ} (t : I) (b : Cube.Vertex m) : Plane :=
  stretch s * (-vertexPoint b (r t))

private theorem XYnorm (s : I) {m : ℕ} (b c : Cube.Vertex m) (t : I) :
    (Xpt s t b - Ypt s t c).norm = 1 + (ps c b s).eval (t : ℝ*) := by
  rw [Xpt, Ypt, ← mul_sub, show (1 - vertexPoint b (r t) - -vertexPoint c (r t)) =
      evalW c b (r t) by rw [evalW_eq_vertices]; abel, map_mul, stretch_norm,
    ps_eval_of_unit c b s (r t) (t : ℝ*) (r_norm t) (r_re t)]
  ring

/-- Once a bounded Hilbert Gram kernel is present on the whole hyperreal plane,
the radial profile is constant on the halo of squared radius one. -/
theorem infinitesimal_constancy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : Plane → E) (f : ℝ* → ℝ) {K : ℝ} (hK : ∀ z, ‖F z‖ ≤ K)
    (hF : ∀ z w, ⟪F z, F w⟫_ℝ = f (z-w).norm) :
    ∀ s : I, f (1+(s:ℝ*)) = f 1 := by
  let g (s : I) := f (1+(s:ℝ*))
  obtain ⟨μ⟩ := existsIM I
  obtain ⟨H, _, _, _, R, a, b, hR⟩ := exists_rep_of_cross μ
    (fun s : I => F (axRe s)) (fun s : I => F (axIm s)) g
    ⟨K, fun s => hK _⟩ ⟨K, fun s => hK _⟩ (fun v w => by rw [hF, Axes])
  let common := μ.avg (fun t : I => ⟪R.U t a, b⟫_ℝ)
  have he (s : I) : g s = common := by
    apply Cube.levels_eq_of_avg_inner μ
      (fun _ t d => F (Xpt s t d)) (fun _ t d => F (Ypt s t d))
      (fun _ _ _ => hK _) (fun _ _ _ => hK _)
    intro m d e
    let P := ps e d s
    have hp : Admissible P := ps_admissible e d s
    let u (t : I) : I := ⟨P.eval (t : ℝ*), hp.1 t⟩
    have hgram (t : I) : ⟪F (Xpt s t d), F (Ypt s t e)⟫_ℝ = g (u t) := by
      rw [hF, XYnorm]
    simp_rw [hgram]
    split_ifs with h
    · have huu (t : I) : u t = s := Subtype.ext <| by
        change (ps e d s).eval (t : ℝ*) = (s : ℝ*)
        rw [ps_eq_C_of_mask e d s h, Polynomial.eval_C]
      simp only [huu, μ.const]
    · obtain ⟨hd, hl⟩ := ps_regular e d s h
      simp_rw [← hR]
      exact polynomial_killing_eq_linear R μ a b P hp hd hl
  intro s
  have e0 : g 0 = f 1 := by change f (1+(0:ℝ*)) = _; simp
  exact (he s).trans ((he 0).symm.trans e0)

/-- Infinitesimal constancy for the standard-part lift of a finite-test radial PSD kernel. -/
theorem lifted_halo {p : ℝ → ℝ} (hp : RadialGram p) (s : I) :
    lifted p (1+(s:ℝ*)) = lifted p 1 := by
  obtain ⟨E, _, _, _, F, _, hK, hF⟩ := lift_gram hp
  exact infinitesimal_constancy F (lifted p) hK hF s

end Radial
