import Submission.ArcTopology

/-! # Plane polynomial graph charts and curvature -/

namespace Erdos1083.ArcPlane

open Erdos1083.ArcTopology MvPolynomial Set Filter
open scoped Topology ContDiff

abbrev Poly := MvPolynomial (Fin 2) ℝ
noncomputable def ev (f : Poly) (z : Plane) : ℝ := eval ![z.1,z.2] f

@[simp] theorem ev_C (c : ℝ) (z : Plane) : ev (C c) z = c := by simp [ev]
@[simp] theorem ev_X0 (z : Plane) : ev (X 0) z = z.1 := by simp [ev]
@[simp] theorem ev_X1 (z : Plane) : ev (X 1) z = z.2 := by simp [ev]
@[simp] theorem ev_add (p q : Poly) (z : Plane) : ev (p+q) z = ev p z + ev q z := map_add ..
@[simp] theorem ev_mul (p q : Poly) (z : Plane) : ev (p*q) z = ev p z * ev q z := map_mul ..
@[simp] theorem ev_sub (p q : Poly) (z : Plane) : ev (p-q) z = ev p z - ev q z := map_sub ..
@[simp] theorem ev_pow (p : Poly) (n : ℕ) (z : Plane) : ev (p^n) z = ev p z ^ n := map_pow ..

theorem ev_smooth (p : Poly) {n : ℕ∞ω} : ContDiff ℝ n (ev p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [funext (ev_C c)] using (contDiff_const (c := c) (E := Plane))
  | add p q ihp ihq => simpa only [funext (ev_add p q)] using ihp.add ihq
  | mul_X p i ih =>
    fin_cases i
    · change ContDiff ℝ n (ev (p*X (0:Fin 2))); simpa only [funext (ev_mul p _),ev_X0] using ih.mul (contDiff_fst (E := ℝ) (F := ℝ))
    · change ContDiff ℝ n (ev (p*X (1:Fin 2))); simpa only [funext (ev_mul p _),ev_X1] using ih.mul (contDiff_snd (E := ℝ) (F := ℝ))

noncomputable def differential (f : Poly) (z : Plane) : Plane →L[ℝ] ℝ :=
  ev (pderiv 0 f) z • ContinuousLinearMap.fst ℝ ℝ ℝ + ev (pderiv 1 f) z • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] lemma differential_apply (p : Poly) (z v : Plane) :
    differential p z v = ev (pderiv 0 p) z*v.1 + ev (pderiv 1 p) z*v.2 := rfl

theorem ev_derivative (p : Poly) (z : Plane) : HasFDerivAt (ev p) (differential p z) z := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h : differential (C c) z = 0 := by apply ContinuousLinearMap.ext; intro x; simp [ev]
    simpa only [funext (ev_C c), h] using hasFDerivAt_const (𝕜 := ℝ) c z
  | add p q ihp ihq =>
    have h : differential (p+q) z = differential p z + differential q z := by apply ContinuousLinearMap.ext; intro x; simp; ring
    simpa only [funext (ev_add p q), h, Pi.add_def] using ihp.add ihq
  | mul_X p i ih =>
    fin_cases i
    · change HasFDerivAt (ev (p * X (0:Fin 2))) (differential (p * X (0:Fin 2)) z) z
      rw [show ev (p * X (0:Fin 2)) = ev p * Prod.fst from funext fun x ↦ by simp]
      rw [show differential (p*X (0:Fin 2)) z = ev p z • ContinuousLinearMap.fst ℝ ℝ ℝ + z.1 • differential p z by
        apply ContinuousLinearMap.ext; intro x; simp [pderiv_X,ev]; ring]
      exact ih.mul hasFDerivAt_fst
    · change HasFDerivAt (ev (p * X (1:Fin 2))) (differential (p * X (1:Fin 2)) z) z
      rw [show ev (p * X (1:Fin 2)) = ev p * Prod.snd from funext fun x ↦ by simp]
      rw [show differential (p*X (1:Fin 2)) z = ev p z • ContinuousLinearMap.snd ℝ ℝ ℝ + z.2 • differential p z by
        apply ContinuousLinearMap.ext; intro x; simp [pderiv_X,ev]; ring]
      exact ih.mul hasFDerivAt_snd

private lemma inv_partial {p : Poly} {z : Plane} (hy : ev (pderiv 1 p) z ≠ 0) :
    (fderiv ℝ (ev p) z ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  rw [(ev_derivative p z).fderiv]
  let L := differential p z ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hL (r : ℝ) : L r = ev (pderiv 1 p) z*r := by simp [L]
  have hk : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr (by intro x y hxy; simpa [hL,hy] using hxy)
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr (fun y ↦ ⟨y / ev (pderiv 1 p) z,by change L _ = _; rw [hL]; field_simp⟩)
  exact ⟨ContinuousLinearEquiv.ofBijective L hk hr,rfl⟩

def Z (p : Poly) := {z : Plane | ev p z = 0}

/-- The actual atlas at every polynomially `y`-regular real site. -/
theorem polynomial_charted (p : Poly) (K : Set Plane) (hk : ∀ z ∈ K,
    ev p z = 0 ∧ ev (pderiv 1 p) z ≠ 0) : ChartedOn (Z p) K := by
  intro z hz
  obtain ⟨he,hy⟩ := hk z hz
  let h := (ev_smooth p (n := 2)).contDiffAt (x := z)
  let f := h.implicitFunction (by decide : (2 : ℕ∞ω) ≠ 0) (inv_partial hy)
  have hff : ContDiffAt ℝ 2 f z.1 := h.contDiffAt_implicitFunction (by decide) (inv_partial hy)
  have hu : ∀ᶠ v : Plane in 𝓝 z, ev p v = 0 ↔ f v.1 = v.2 := by
    rw [← he]; exact h.eventually_apply_eq_iff_implicitFunction ..
  obtain ⟨I,J,hi,hzI,hj,hzJ,hIJ⟩ := mem_nhds_prod_iff'.1 hu
  obtain ⟨A,hA,ha⟩ := contDiffAt_zero.mp (hff.of_le (by decide))
  have ht : ∀ᶠ x in 𝓝 z.1, ev p (x,f x) = 0 := by rw [← he]; exact h.eventually_apply_implicitFunction ..
  obtain ⟨B,hB,hob,hzB⟩ := mem_nhds_iff.1 (ht.and (mem_of_superset hA (fun _ hx ↦ hx)))
  let c : Chart (Z p) := ⟨B ∩ I, J, hob.inter hi, hj, f,
    ha.mono (fun x hx ↦ (hB hx.1).2), fun x hx ↦ (hB hx.1).1,
    fun x hx hI hJ ↦ (hIJ ⟨hI.2,hJ⟩).mp hx⟩
  exact ⟨c,⟨hzB,hzI⟩,hzJ⟩

noncomputable abbrev dx (P : Poly) : Poly := pderiv 0 P
noncomputable abbrev dy (P : Poly) : Poly := pderiv 1 P

/-- Unnormalized implicit curvature (the formula does not require mixed-partial symmetry). -/
noncomputable def curvature (P : Poly) : Poly :=
  dx (dx P) * (dy P)^2 - (dy (dx P)+dx (dy P)) * dx P * dy P + dy (dy P) * (dx P)^2

private theorem d_on_graph (P : Poly) {f : ℝ → ℝ} {x v : ℝ} (dv : HasDerivAt f v x) :
    HasDerivAt (fun t ↦ ev P (t,f t)) (ev (dx P) (x,f x) + ev (dy P) (x,f x)*v) x := by
  have d := (ev_derivative P (x,f x)).comp_hasDerivAt x ((hasDerivAt_id x).prodMk dv)
  simpa only [Function.comp_def, differential_apply, id_eq, mul_one] using d

/-- The first derivative at an interior site of any continuous graph section. -/
theorem on_graph_deriv (P : Poly) {f : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt f x)
    (hZ : ∀ᶠ t in 𝓝 x, ev P (t,f t) = 0) (hy : ev (dy P) (x,f x) ≠ 0) :
    HasDerivAt f (-ev (dx P) (x,f x) / ev (dy P) (x,f x)) x := by
  let z : Plane := (x,f x)
  let smooth := (ev_smooth P (n := 2)).contDiffAt (x := z)
  let ft := smooth.implicitFunction (by decide : (2 : ℕ∞ω) ≠ 0) (inv_partial hy)
  have hft : ContDiffAt ℝ 2 ft x := smooth.contDiffAt_implicitFunction (by decide) (inv_partial hy)
  have eqt : f =ᶠ[𝓝 x] ft := by
    have hT := (continuousAt_id.prodMk hc).tendsto
    have local_iff : ∀ᶠ q in 𝓝 z, ev P q = ev P z ↔ ft q.1 = q.2 :=
      smooth.eventually_apply_eq_iff_implicitFunction (by decide) (inv_partial hy)
    filter_upwards [hT.eventually local_iff,hZ] with u hu hz
    exact (hu.mp (hz.trans hZ.self_of_nhds.symm)).symm
  have d₀ := (hft.differentiableAt (by decide)).hasDerivAt.congr_of_eventuallyEq eqt
  have d := d_on_graph P d₀
  have e₀ := (d.congr_of_eventuallyEq (show (fun _ ↦ (0:ℝ)) =ᶠ[𝓝 x] (fun t ↦ ev P (t,f t)) from hZ.mono (fun _ ht ↦ ht.symm))).deriv
  rw [deriv_const] at e₀
  rw [show -ev (dx P) (x,f x) / ev (dy P) (x,f x) = deriv ft x from (div_eq_iff hy).2 (by linarith)]
  exact d₀

/-- The algebraic formula for the second derivative of every branch; in particular,
nonvanishing of one signed polynomial implies strict convexity or concavity. -/
theorem on_graph_deriv2 (P : Poly) {f : ℝ → ℝ} {I : Set ℝ} (hi : IsOpen I)
    (hc : ContinuousOn f I) (hZ : ∀ t ∈ I, ev P (t,f t) = 0)
    {x : ℝ} (hx : x ∈ I) (hy : ev (dy P) (x,f x) ≠ 0) :
    HasDerivAt (deriv f) (-ev (curvature P) (x,f x) / (ev (dy P) (x,f x))^3) x := by
  let G (Q : Poly) (t : ℝ) := ev Q (t,f t)
  have d1 (t) (ht : t ∈ I) (h : G (dy P) t ≠ 0) : HasDerivAt f (-G (dx P) t / G (dy P) t) t :=
    on_graph_deriv _ (hc.continuousAt (hi.mem_nhds ht)) ((hi.eventually_mem ht).mono hZ) h
  have d0 := d1 x hx hy
  have hcy : ContinuousAt (G (dy P)) x := (ev_smooth _ (n := 1)).continuous.continuousAt.comp
    (continuousAt_id.prodMk (hc.continuousAt (hi.mem_nhds hx)))
  have heq : deriv f =ᶠ[𝓝 x] fun t ↦ -G (dx P) t / G (dy P) t := by
    filter_upwards [hi.eventually_mem hx, hcy.eventually_ne hy] with t ht hd
    exact (d1 t ht hd).deriv
  have du := ((d_on_graph (dx P) d0).neg.div (d_on_graph (dy P) d0) hy).congr_of_eventuallyEq heq
  apply du.congr_deriv
  dsimp [G,curvature]; simp only [ev_add,ev_sub,ev_mul,ev_pow]
  field_simp; ring

/-- No three sites with increasing abscissas on a regular curvature strip can lie on
one affine line. Only points in the interior need to be polynomially regular. -/
theorem no_three_on_line (P : Poly) {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hZ : ∀ t ∈ Icc a b, ev P (t,f t) = 0)
    (hy : ∀ t ∈ Ioo a b, ev (dy P) (t,f t) ≠ 0)
    (hκ : ∀ t ∈ Ioo a b, ev (curvature P) (t,f t) ≠ 0)
    {u v w : ℝ} (hu : a ≤ u) (hv : u < v) (hw : v < w) (hb : w ≤ b) (m k : ℝ)
    (h1 : f u = m*u+k) (h2 : f v = m*v+k) (h3 : f w = m*w+k) : False := by
  let J := Ioo a b
  let g t := f t - m*t
  let dg t := deriv f t - m
  let d2 t := -ev (curvature P) (t,f t) / (ev (dy P) (t,f t))^3
  have hd2 t (ht : t ∈ J) : HasDerivAt (deriv f) (d2 t) t :=
    on_graph_deriv2 P isOpen_Ioo (hc.mono Ioo_subset_Icc_self) (fun t hh ↦ hZ t (Ioo_subset_Icc_self hh)) ht (hy t ht)
  have hd t (ht : t ∈ J) : HasDerivAt g (dg t) t := by
    have hft := on_graph_deriv P ((hc.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht))
      ((isOpen_Ioo.eventually_mem ht).mono (fun t hh ↦ hZ t (Ioo_subset_Icc_self hh))) (hy t ht)
    simpa only [g,dg,hft.deriv,Pi.sub_def,id_eq,mul_one] using hft.sub ((hasDerivAt_id t).const_mul m)
  have hdc t (ht : t ∈ J) : HasDerivAt dg (d2 t) t := (hd2 t ht).sub_const m
  have hgc : ContinuousOn g (Icc a b) := hc.sub (continuous_const.mul continuous_id).continuousOn
  obtain ⟨c,hc',hzero⟩ := exists_hasDerivAt_eq_zero hv
    (hgc.mono (Icc_subset_Icc hu (hw.le.trans hb))) (show g u = g v by dsimp [g]; rw [h1,h2]; ring)
    (fun t ht ↦ hd t ⟨hu.trans_lt ht.1,ht.2.trans_le (hw.le.trans hb)⟩)
  obtain ⟨d,hd',hzero'⟩ := exists_hasDerivAt_eq_zero hw
    (hgc.mono (Icc_subset_Icc (hu.trans hv.le) hb)) (show g v = g w by dsimp [g]; rw [h2,h3]; ring)
    (fun t ht ↦ hd t ⟨(hu.trans hv.le).trans_lt ht.1,ht.2.trans_le hb⟩)
  have hcd : c < d := hc'.2.trans hd'.1
  have incl : Icc c d ⊆ J := fun t ht ↦ ⟨(hu.trans_lt hc'.1).trans_le ht.1,ht.2.trans_lt (hd'.2.trans_le hb)⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_zero hcd (fun t ht ↦ (hdc t (incl ht)).continuousAt.continuousWithinAt)
    (hzero.trans hzero'.symm) (fun t ht ↦ hdc t (incl (Ioo_subset_Icc_self ht)))
  exact (div_ne_zero (neg_ne_zero.mpr (hκ _ (incl (Ioo_subset_Icc_self hz))))
    (pow_ne_zero _ (hy _ (incl (Ioo_subset_Icc_self hz))))) he

/-- For degree estimates the coarse inequality with no derivative saving suffices. -/
theorem totalDegree_partial_le (P : Poly) (j : Fin 2) : (pderiv j P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_le
  intro m hm
  have hn : coeff m (pderiv j P) ≠ 0 := mem_support_iff.mp hm
  rw [coeff_pderiv] at hn
  have := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hn))
  rw [Finsupp.sum_add_index] at this
  · exact Nat.le_trans (Nat.le_add_right ..) this
  · simp
  · simp

/-- Coarse linear-degree curvature cut, including both mixed partials. -/
theorem curvature_degree (P : Poly) : (curvature P).totalDegree ≤ 3 * P.totalDegree := by
  let d := P.totalDegree
  have dyD : (dy P).totalDegree ≤ d := totalDegree_partial_le ..
  have dxD : (dx P).totalDegree ≤ d := totalDegree_partial_le ..
  have dxx : (dx (dx P)).totalDegree ≤ d := (totalDegree_partial_le (dx P) 0).trans dxD
  have dyx : (dy (dx P)).totalDegree ≤ d := (totalDegree_partial_le (dx P) 1).trans dxD
  have dxy : (dx (dy P)).totalDegree ≤ d := (totalDegree_partial_le (dy P) 0).trans dyD
  have dyy : (dy (dy P)).totalDegree ≤ d := (totalDegree_partial_le (dy P) 1).trans dyD
  unfold curvature; apply (totalDegree_add ..).trans; apply max_le
  · apply (totalDegree_sub ..).trans; apply max_le
    · apply (totalDegree_mul ..).trans; have := totalDegree_pow (dy P) 2; omega
    · apply (totalDegree_mul ..).trans; have := totalDegree_mul (dy (dx P) + dx (dy P)) (dx P)
      have := totalDegree_add (dy (dx P)) (dx (dy P)); omega
  · apply (totalDegree_mul ..).trans; have := totalDegree_pow (dx P) 2; omega

noncomputable def test (P : Poly) : Poly := dy P * curvature P

theorem test_degree (P : Poly) : (test P).totalDegree ≤ 4*P.totalDegree := by
  apply (totalDegree_mul ..).trans
  have : (dy P).totalDegree ≤ P.totalDegree := totalDegree_partial_le ..
  have := curvature_degree P; omega

/-- If the nonlinear real locus has one ordinary regular point, then the curvature
cut cannot be identically zero on the locus. This uses no algebraic Hessian theorem. -/
theorem exists_bent (P : Poly) {z : Plane} (hz : z ∈ Z P) (hy : ev (dy P) z ≠ 0)
    (hnl : ∀ m k : ℝ, {t | ev P (t,m*t+k) = 0}.Finite) :
    ∃ v ∈ Z P, ev (test P) v ≠ 0 := by
  let Q := {q : Plane | ev P q = 0 ∧ ev (dy P) q ≠ 0}
  obtain ⟨C,hi,hj⟩ := polynomial_charted P Q (fun _ h ↦ h) z ⟨hz,hy⟩
  have hsv : C.f z.1 = z.2 := C.unique _ hz hi hj
  have hd : ContinuousAt (fun t ↦ ev (dy P) (t,C.f t)) z.1 := (ev_smooth _ (n:=1)).continuous.continuousAt.comp
    (continuousAt_id.prodMk (C.cont.continuousAt (C.openI.mem_nhds hi)))
  have hsite : ev (dy P) (z.1,C.f z.1) ≠ 0 := by simpa only [hsv] using hy
  obtain ⟨a,b,hab,HI⟩ := ((C.openI.eventually_mem hi).and (hd.eventually_ne hsite)).exists_Ioo_subset
  have hI : Ioo a b ⊆ C.I := fun t ht ↦ (HI ht).1
  have hY t (ht : t ∈ Ioo a b) : ev (dy P) (t,C.f t) ≠ 0 := (HI ht).2
  have hZ t (ht : t ∈ Ioo a b) : ev P (t,C.f t) = 0 := C.trace _ (hI ht)
  have hC := C.cont.mono hI
  by_contra! h
  have hκ t (ht : t ∈ Ioo a b) : ev (curvature P) (t,C.f t) = 0 := by
    have d := h _ (hZ t ht); rw [test,ev_mul] at d; exact (mul_eq_zero.mp d).resolve_left (hY t ht)
  have D₁ t (ht : t ∈ Ioo a b) := on_graph_deriv P (C.cont.continuousAt (C.openI.mem_nhds (hI ht)))
    ((isOpen_Ioo.eventually_mem ht).mono hZ) (hY t ht)
  have D₂ t (ht : t ∈ Ioo a b) : HasDerivAt (deriv C.f) 0 t := by
    simpa [hκ t ht] using on_graph_deriv2 P isOpen_Ioo hC hZ ht (hY t ht)
  obtain ⟨m,hm⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo
    (fun t ht ↦ (D₂ t ht).differentiableAt.differentiableWithinAt)
    (differentiableOn_const (c := (0:ℝ))) (fun t ht ↦ by simp [(D₂ t ht).deriv])
  have hm' t (ht : t ∈ Ioo a b) : deriv C.f t = m := by simpa using hm ht
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo
    (fun t ht ↦ (D₁ t ht).differentiableAt.differentiableWithinAt)
    (show DifferentiableOn ℝ (fun t : ℝ ↦ m*t) (Ioo a b) by fun_prop)
    (fun t ht ↦ by rw [hm' t ht]; simp)
  apply (Set.Ioo_infinite (lt_trans hab.1 hab.2))
  exact (hnl m c).subset (fun t ht ↦ show ev P (t,m*t+c) = 0 by rw [← show C.f t = m*t+c from hc ht]; exact hZ t ht)

/-- One-variable degree argument after normalization: the physical curve's AG input
is exactly a reduced finite zero bound. Singular or exceptional projected points can
be removed before this argument. Here the zero bound is only required when the
polynomial is distinguished by a nonvanishing actual real site. -/
def ZeroBudget (P : Poly) (e : ℕ) : Prop := ∀ (T : Poly), (∃ z ∈ Z P, ev T z ≠ 0) →
  ∀ Y : Finset Plane, (∀ z ∈ Y, z ∈ Z P ∧ ev T z = 0) → Y.card ≤ e*T.totalDegree

/-- Plane graphs supporting a finite family of sites, excluding a specified bad set. -/
structure Family (P : Poly) (S : Finset Plane) where
  bad : Finset Plane
  walls : Finset Plane
  point : walls → Plane
  graph : walls → ℝ → ℝ
  cont : ∀ w, ContinuousOn (graph w) (Icc w.val.1 (point w).1)
  trace : ∀ w t, t ∈ Icc w.val.1 (point w).1 → (t,graph w t) ∈ Z P
  regular : ∀ w t, t ∈ Icc w.val.1 (point w).1 → ev (dy P) (t,graph w t) ≠ 0
  cover : ∀ v ∈ S, v ∉ bad → ∃ w, v.1 ∈ Ioc w.val.1 (point w).1 ∧ graph w v.1 = v.2
  disjoint : ∀ (v w : walls) (t : ℝ), t ∈ Icc v.val.1 (point v).1 → t ∈ Icc w.val.1 (point w).1 →
    graph v t = graph w t → v = w
  noncollinear : ∀ w u v t m k, w.val.1 ≤ u → u < v → v < t → t ≤ (point w).1 →
    graph w u = m*u+k → graph w v = m*v+k → graph w t ≠ m*t+k

/-- Geometrically normalized regular plane-model points decompose into `O(e^2)` strict
convex/concave strips and exceptional points, using only reduced intersection control. -/
theorem exists_family {P : Poly} {e : ℕ} (budget : ZeroBudget P e)
    (H : ∃ v ∈ Z P, ev (test P) v ≠ 0)
    (S : Finset Plane) (hS : ∀ z ∈ S, z ∈ Z P) :
    ∃ C : Family P S, C.bad.card ≤ 4*e*P.totalDegree ∧
      C.walls.card ≤ e*(8*P.totalDegree+2) := by
  classical
  let B := S.filter (fun z ↦ ev (test P) z = 0)
  have hb : B.card ≤ 4*e*P.totalDegree := calc
    _ ≤ _ := budget _ H _ (fun z hz ↦ ⟨hS _ (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩)
    _ ≤ e*(4*P.totalDegree) := Nat.mul_le_mul_left _ (test_degree P)
    _ = _ := by ring
  let T := S \ B
  by_cases hne : T.Nonempty
  swap
  · let f : Family P S := { bad:=B, walls:=∅, point:=fun w ↦ w, graph:=fun _ _ ↦ 0
                            cont:=fun w ↦ False.elim (Finset.notMem_empty w.val w.2)
                            trace:=fun w ↦ False.elim (Finset.notMem_empty w.val w.2)
                            regular:=fun w ↦ False.elim (Finset.notMem_empty w.val w.2)
                            cover:=fun v hv h ↦ (hne ⟨v,Finset.mem_sdiff.mpr ⟨hv,h⟩⟩).elim
                            disjoint:=fun w ↦ False.elim (Finset.notMem_empty w.val w.2)
                            noncollinear:=fun w ↦ False.elim (Finset.notMem_empty w.val w.2) }
    exact ⟨f,hb, Nat.zero_le _⟩
  let r2 (z : Plane) := z.1^2+z.2^2
  obtain ⟨z,hz,hR⟩ := T.exists_max_image r2 hne
  let R := r2 z+1
  let guard (p : Plane) := max 0 (R-r2 p)*(ev (test P) p)^2
  have hc : Continuous guard := by unfold guard r2; exact (continuous_const.max (continuous_const.sub
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).mul ((ev_smooth _ (n:=1)).continuous.pow 2)
  have hpos (p : Plane) (hp : p ∈ T) : 0 < guard p := by
    have h : ev (test P) p ≠ 0 := fun he ↦ (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,he⟩)
    apply mul_pos (lt_of_lt_of_le _ (le_max_right _ _)) (sq_pos_of_ne_zero h)
    dsimp [R]; linarith [hR p hp]
  obtain ⟨v,hv,hlo⟩ := T.exists_min_image guard hne
  let δ := guard v / 2
  have hδ : 0 < δ := by unfold δ; exact half_pos (hpos v hv)
  have Hge (v : Plane) (hv : δ ≤ guard v) : 0 < R-r2 v ∧ ev (test P) v ≠ 0 := by
    have hp := hδ.trans_le hv
    constructor
    · by_contra! h; simp [guard,max_eq_left h] at hp
    · intro h; simp [guard,h] at hp
  let K := {p | p ∈ Z P ∧ δ ≤ guard p}
  have hgyn (p : Plane) (hp : p ∈ K) : ev (dy P) p ≠ 0 := by
    have m := (Hge p hp.2).2; rw [test,ev_mul] at m; exact left_ne_zero_of_mul m
  have hcl : IsClosed K := (isClosed_singleton.preimage (ev_smooth P (n:=1)).continuous).inter (isClosed_le continuous_const hc)
  have hcmp : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl (s := Icc (-(R+1)) (R+1) ×ˢ Icc (-(R+1)) (R+1)) ?_
    intro p hp
    have t := (Hge p hp.2).1
    dsimp [r2] at t
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [sq_nonneg (p.1),sq_nonneg (p.2),sq_nonneg (p.1+1/2),sq_nonneg (p.1-1/2),sq_nonneg (p.2+1/2),sq_nonneg (p.2-1/2)]
  have atlas := polynomial_charted P K fun z hz ↦ ⟨hz.1,hgyn z hz⟩
  have ht (t : Plane) (ht : t ∈ T) : t ∈ Z P ∧ δ < guard t := ⟨hS t (Finset.mem_sdiff.mp ht).1,
    lt_of_lt_of_le (half_lt_self (hpos v hv)) (hlo t ht)⟩
  obtain ⟨W,hw,p,s,hs,hcover⟩ := finite_cover atlas hcmp hc.continuousOn T ht
  have hleft (w : W) : (s w).left = w.val.1 := congrArg Prod.fst (hs w)
  have hK (w : W) (t) (ht : t ∈ Icc (s w).left (p w).1) : (t,(s w).f t) ∈ K :=
    ⟨(s w).trace t ht, (s w).in_guard ht⟩
  let F : Family P S := {
    bad := B
    walls := W
    point := p
    graph := fun w ↦ (s w).f
    cont := fun w ↦ hleft w ▸ (s w).cont
    trace := fun w t ht ↦ (s w).trace t (hleft w ▸ ht)
    regular := fun w t ht ↦ hgyn _ (hK w t (hleft w ▸ ht))
    cover := fun v hv h ↦ by simpa only [hleft] using hcover v (Finset.mem_sdiff.mpr ⟨hv,h⟩)
    disjoint := fun w u t htw htu he ↦ Subtype.ext ((hs w).symm.trans (((s w).witness_eq_of_meet atlas
      (hleft w ▸ htw) (hleft u ▸ htu) he).trans (hs u)))
    noncollinear := fun w u v t m k hu hv ht hbu h1 h2 h3 ↦
      no_three_on_line P (s w).cont (s w).trace (fun z hz ↦ hgyn _ (hK _ z (Ioo_subset_Icc_self hz)))
        (fun z hz ↦ right_ne_zero_of_mul ((by simpa only [test,ev_mul] using (Hge _ (hK w z (Ioo_subset_Icc_self hz)).2).2)))
        (hleft w ▸ hu) hv ht hbu m k h1 h2 h3 }
  refine ⟨F,hb,?_⟩
  let L : Poly := C R - X 0 ^ 2 - X 1 ^ 2
  let q : Poly := L * (test P)^2 - C δ
  have hq (z : Plane) (h : δ ≤ guard z) : ev q z = guard z-δ := by
    simp only [q,L,ev_sub,ev_mul,ev_pow,ev_C,ev_X0,ev_X1,guard,max_eq_right (Hge z h).1.le,r2]; ring
  have hL : L.totalDegree ≤ 2 := by
    apply (totalDegree_sub ..).trans; apply max_le
    · apply (totalDegree_sub ..).trans; simp
    · simp
  have hqd : q.totalDegree ≤ 8*P.totalDegree+2 := by
    apply (totalDegree_sub ..).trans; apply max_le _ (by simp)
    apply (totalDegree_mul ..).trans; have := totalDegree_pow (test P) 2; have := test_degree P; omega
  have hqn : ∃z ∈ Z P, ev q z ≠ 0 := ⟨v,(ht v hv).1,by rw [hq v (ht v hv).2.le]; exact sub_ne_zero.mpr (ht v hv).2.ne'⟩
  exact (budget _ hqn _ (fun w hu ↦ ⟨(hw w hu).1,by rw [hq w (hw w hu).2.ge,(hw w hu).2, sub_self]⟩)).trans (Nat.mul_le_mul_left _ hqd)

/-- Curve-model interface for a generically nonlinear plane projection.  `χ` tests
whether a plane polynomial vanishes on the generic point (or on the entire component).
In geometric applications, instantiate it with `fun f ↦ φ f = 0`. -/
theorem exists_family_of_model {P : Poly} {e : ℕ} (χ : Poly → Prop)
    (hz : ∀ q, χ q → ∀ z ∈ Z P, ev q z = 0)
    (budget : ∀ q, ¬χ q → ∀ Y : Finset Plane, (∀ z ∈ Y, z ∈ Z P ∧ ev q z = 0) →
      Y.card ≤ e*q.totalDegree)
    (hfy : ¬χ (dy P)) (hnl : ∀ (m k : ℝ), ¬χ (X 1-(C m*X 0+C k)))
    (S : Finset Plane) (hS : ∀ z ∈ S, z ∈ Z P) :
    ∃ C : Family P S, C.bad.card ≤ 4*e*P.totalDegree ∧ C.walls.card ≤ e*(8*P.totalDegree+2) := by
  classical
  by_cases h : ∃ z ∈ S, ev (dy P) z ≠ 0
  swap
  · push Not at h
    let f : Family P S := { bad:=S, walls:=∅, point:=fun w ↦ w, graph:=fun _ _ ↦ 0
                            cont:=fun w ↦ (Finset.notMem_empty w.val w.2).elim
                            trace:=fun w ↦ (Finset.notMem_empty w.val w.2).elim
                            regular:=fun w ↦ (Finset.notMem_empty w.val w.2).elim
                            cover:=fun _ hv hn ↦ (hn hv).elim
                            disjoint:=fun w ↦ (Finset.notMem_empty w.val w.2).elim
                            noncollinear:=fun w ↦ (Finset.notMem_empty w.val w.2).elim }
    refine ⟨f, (budget _ hfy S (fun z hz ↦ ⟨hS z hz,h z hz⟩)).trans ?_,Nat.zero_le _⟩
    exact (Nat.mul_le_mul_left e (totalDegree_partial_le P 1)).trans
      (Nat.mul_le_mul_right _ (by omega : e ≤ 4*e))
  obtain ⟨v,hv,hg⟩ := h
  apply exists_family (fun q hq ↦ budget q (fun hχ ↦ hq.elim fun w hw ↦ hw.2 (hz q hχ w hw.1)))
    (exists_bent P (hS _ hv) hg ?_) S hS
  intro m k
  let T : Poly := X 1 - (C m*X 0+C k)
  by_contra H
  obtain ⟨U,hU,hcard⟩ := Set.Infinite.exists_subset_card_eq H (e*T.totalDegree+1)
  let f (t : ℝ) : Plane := (t,m*t+k)
  have B := budget T (hnl m k) (U.image f) (by
    intro z hz; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨hU ht, by simp [T,f]⟩)
  rw [Finset.card_image_of_injective _ (fun _ _ heq ↦ congrArg Prod.fst heq),hcard] at B
  omega

end Erdos1083.ArcPlane
