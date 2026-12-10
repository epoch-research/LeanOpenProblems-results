import Submission.FW16Defs

/-! # Integrating the coordinate PDE for a smooth four-web field -/

namespace FW16

open scoped ContDiff Topology

private lemma smooth_D {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (a : E) :
    ContDiff ℝ ∞ (D a f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := a))

private lemma D_two {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (a b p : E) :
    D a (D b f) p = fderiv ℝ (fderiv ℝ f) p a b := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  let ev := ContinuousLinearMap.apply ℝ ℝ b
  exact congrArg (fun L : E →L[ℝ] ℝ => L a)
    ((ev.hasFDerivAt.comp p hd.hasFDerivAt).fderiv)

private lemma commute_D {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (a b : E) :
    D a (D b f) = D b (D a f) := by
  funext p
  rw [D_two hf, D_two hf]
  have h₂ : ContDiff ℝ 2 f := contDiff_infty.mp hf 2
  exact h₂.contDiffAt.isSymmSndFDerivAt (by simp) a b

/-- The `xxy` and `yxx` third derivatives agree, including the inner swap. -/
private lemma commute_xxy {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    D dx (D dx (D dy f)) = D dy (D dx (D dx f)) := by
  rw [commute_D hf dx dy, commute_D (smooth_D hf dx) dx dy]

private lemma D_congr_open {S : Set E} (ho : IsOpen S) {f g : E → ℝ}
    (hg : Set.EqOn f g S) (a : E) : Set.EqOn (D a f) (D a g) S := by
  intro p hp
  have he : f =ᶠ[𝓝 p] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨S, ho.mem_nhds hp, hg⟩
  exact congrArg (fun L : E →L[ℝ] ℝ => L a) he.fderiv_eq

private lemma D_scale {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (a p : E) :
    D a (fun x => c * f x) p = c * D a f p := by
  simp [D, fderiv_const_mul (hf.differentiable (by simp) p), smul_eq_mul]

private lemma ext_coords {L M : E →L[ℝ] ℝ} (hx : L dx = M dx) (hy : L dy = M dy) : L = M := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v.1 • dx + v.2 • dy = v := by ext <;> simp [dx, dy]
  calc L v = L (v.1 • dx + v.2 • dy) := congrArg L hv.symm
    _ = M (v.1 • dx + v.2 • dy) := by simp only [map_add, map_smul, hx, hy]
    _ = M v := congrArg M hv

private lemma const_of_zero_grad {S : Set E} (ho : IsOpen S) (hc : Convex ℝ S)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (h : ∀ p ∈ S, D dx f p = 0 ∧ D dy f p = 0) :
    ∃ k : ℝ, ∀ p ∈ S, f p = k := by
  apply ho.exists_is_const_of_fderiv_eq_zero hc.isPreconnected
    (hf.differentiable (by simp)).differentiableOn
  intro p hp
  exact ext_coords (h p hp).1 (h p hp).2

/-- Primitives of the same coordinate gradient differ by a constant on `S`. -/
private lemma add_const_of_grad_eq {S : Set E} (ho : IsOpen S) (hc : Convex ℝ S)
    {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : ∀ p ∈ S, D dx f p = D dx g p ∧ D dy f p = D dy g p) :
    ∃ k : ℝ, Set.EqOn f (fun p => g p + k) S := by
  apply ho.exists_eq_add_of_fderiv_eq hc.isPreconnected hf.differentiableOn hg.differentiableOn
  intro p hp
  exact ext_coords (h p hp).1 (h p hp).2

private lemma D_lin (u v : ℝ) (a p : E) :
    D a (fun z => u * z.1 + v * z.2) p = u * a.1 + v * a.2 := by
  simp (disch := fun_prop) [D, fderiv_fun_add, fderiv_fun_mul, fderiv_fst, fderiv_snd,
    smul_eq_mul]

private lemma affine_of_const_grad {S : Set E} (ho : IsOpen S) (hc : Convex ℝ S)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {u v : ℝ}
    (h : ∀ p ∈ S, D dx f p = u ∧ D dy f p = v) :
    ∃ k : ℝ, Set.EqOn f (fun p => u * p.1 + v * p.2 + k) S := by
  apply add_const_of_grad_eq ho hc (g := fun z => u * z.1 + v * z.2)
    (hf.differentiable (by simp)) (by fun_prop)
  intro p hp
  simpa [D_lin, dx, dy] using h p hp

private def quad (b c s t r : ℝ) (p : E) : ℝ :=
  b * p.1 + c * p.2 + s * p.1 * p.1 + t * p.1 * p.2 + r * p.2 * p.2

private lemma D_quad (b c s t r : ℝ) (a p : E) :
    D a (quad b c s t r) p =
      (2 * s * p.1 + t * p.2 + b) * a.1 + (t * p.1 + 2 * r * p.2 + c) * a.2 := by
  unfold D quad
  simp (disch := fun_prop) [fderiv_fun_add, fderiv_fun_mul, fderiv_fst, fderiv_snd, smul_eq_mul]
  ring

/-- Integrate the two rows of a constant Hessian, then integrate the resulting affine gradient. -/
private lemma quadratic_of_const_hessian {S : Set E} (ho : IsOpen S) (hc : Convex ℝ S)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {s t r : ℝ}
    (h : ∀ p ∈ S, D dx (D dx f) p = 2 * s ∧ D dx (D dy f) p = t ∧ D dy (D dy f) p = 2 * r) :
    ∃ a b c : ℝ, Set.EqOn f (fun p => quad b c s t r p + a) S := by
  obtain ⟨b, hb⟩ := affine_of_const_grad ho hc (smooth_D hf dx) (u := 2 * s) (v := t) (by
    intro p hp
    rw [commute_D hf dy dx]
    exact ⟨(h p hp).1, (h p hp).2.1⟩)
  obtain ⟨c, hc'⟩ := affine_of_const_grad ho hc (smooth_D hf dy) (u := t) (v := 2 * r)
    (fun p hp => (h p hp).2)
  have hgrad (p : E) (hp : p ∈ S) :
      D dx f p = D dx (quad b c s t r) p ∧ D dy f p = D dy (quad b c s t r) p := by
    constructor
    · rw [hb hp, D_quad]
      simp [dx]
    · rw [hc' hp, D_quad]
      simp [dy]
  obtain ⟨a, ha⟩ := add_const_of_grad_eq ho hc (hf.differentiable (by simp))
    (g := quad b c s t r) (by unfold quad; fun_prop) hgrad
  exact ⟨a, b, c, ha⟩

/-- Differentiate the PDE on the open set. For `A = Qxy` and `B = Pxy`, the pure
    equations give `Ax = By = 0`, and the coupled equations give `2 Ay = Bx`, `Ay = 2 Bx`. -/
private lemma mixed_constants {S : Set E} (ho : IsOpen S) (hc : Convex ℝ S)
    {P Q : E → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (h₁ : Set.EqOn (D dx (D dx Q)) (fun _ => 0) S)
    (h₂ : Set.EqOn (fun p => 2 * D dx (D dy Q) p) (D dx (D dx P)) S)
    (h₃ : Set.EqOn (D dy (D dy Q)) (fun p => 2 * D dx (D dy P) p) S)
    (h₄ : Set.EqOn (D dy (D dy P)) (fun _ => 0) S) :
    ∃ u v : ℝ, (∀ p ∈ S, D dx (D dy Q) p = u) ∧ (∀ p ∈ S, D dx (D dy P) p = v) := by
  let A := D dx (D dy Q)
  let B := D dx (D dy P)
  have hA : ContDiff ℝ ∞ A := smooth_D (smooth_D hQ dy) dx
  have hB : ContDiff ℝ ∞ B := smooth_D (smooth_D hP dy) dx
  have hAx (p : E) (hp : p ∈ S) : D dx A p = 0 := calc
    D dx A p = D dy (D dx (D dx Q)) p := congrFun (commute_xxy hQ) p
    _ = D dy (fun _ => 0) p := D_congr_open ho h₁ dy hp
    _ = 0 := by simp [D]
  have hBy (p : E) (hp : p ∈ S) : D dy B p = 0 := calc
    D dy B p = D dx (D dy (D dy P)) p := congrFun (commute_D (smooth_D hP dy) dy dx) p
    _ = D dx (fun _ => 0) p := D_congr_open ho h₄ dx hp
    _ = 0 := by simp [D]
  have hcross (p : E) (hp : p ∈ S) : D dy A p = 0 ∧ D dx B p = 0 := by
    have hab : 2 * D dy A p = D dx B p := calc
      2 * D dy A p = D dy (fun z => 2 * A z) p := (D_scale hA 2 dy p).symm
      _ = D dy (D dx (D dx P)) p := D_congr_open ho h₂ dy hp
      _ = D dx B p := congrFun (commute_xxy hP).symm p
    have hba : D dy A p = 2 * D dx B p := calc
      D dy A p = D dx (D dy (D dy Q)) p := congrFun (commute_D (smooth_D hQ dy) dy dx) p
      _ = D dx (fun z => 2 * B z) p := D_congr_open ho h₃ dx hp
      _ = 2 * D dx B p := D_scale hB 2 dx p
    constructor <;> linarith only [hab, hba]
  obtain ⟨u, hu⟩ := const_of_zero_grad ho hc hA (fun p hp => ⟨hAx p hp, (hcross p hp).1⟩)
  obtain ⟨v, hv⟩ := const_of_zero_grad ho hc hB (fun p hp => ⟨(hcross p hp).2, hBy p hp⟩)
  exact ⟨u, v, hu, hv⟩

theorem smooth_proj_of_coordinate_pde_infty {S : Set E} (ho : IsOpen S) (hc : Convex ℝ S)
    {P Q : E → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (h : ∀ p ∈ S, D dx (D dx Q) p = 0 ∧ 2 * D dx (D dy Q) p = D dx (D dx P) p ∧
      D dy (D dy Q) p = 2 * D dx (D dy P) p ∧ D dy (D dy P) p = 0) :
    ∃ c : PCoeff, Set.EqOn P (px c) S ∧ Set.EqOn Q (py c) S := by
  obtain ⟨u, v, hu, hv⟩ := mixed_constants ho hc hP hQ (fun {p} hp => (h p hp).1)
    (fun {p} hp => (h p hp).2.1) (fun {p} hp => (h p hp).2.2.1) (fun {p} hp => (h p hp).2.2.2)
  obtain ⟨a, b, c, hpx⟩ := quadratic_of_const_hessian ho hc hP (s := u) (t := v) (r := 0) (by
    intro p hp
    exact ⟨by rw [← hu p hp]; exact (h p hp).2.1.symm, hv p hp, by simpa using (h p hp).2.2.2⟩)
  obtain ⟨d, e, k, hpy⟩ := quadratic_of_const_hessian ho hc hQ (s := 0) (t := u) (r := v) (by
    intro p hp
    exact ⟨by simpa using (h p hp).1, hu p hp, by rw [← hv p hp]; exact (h p hp).2.2.1⟩)
  refine ⟨![a, b, c, d, e, k, u, v], ?_, ?_⟩
  · intro p hp
    change P p = a + b * p.1 + c * p.2 + (u * p.1 + v * p.2) * p.1
    rw [hpx hp]
    unfold quad
    ring
  · intro p hp
    change Q p = d + e * p.1 + k * p.2 + (u * p.1 + v * p.2) * p.2
    rw [hpy hp]
    unfold quad
    ring


end FW16
