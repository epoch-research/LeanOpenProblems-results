import Submission.HN.ResearchDense4.Base

/-! Circle-intersection continuation in complex coordinates.  No implicit function theorem
is used.  The real part in coordinates on the line of centres is forced by subtraction of
the two squared radius equations.  The imaginary part is a signed square root. -/
namespace HN4
open Set Filter
open scoped Topology
noncomputable section

private def branchRe (w : Plane) (k : ℝ) := (1 - k) / 2 + k * w.re
private def branchRad (w : Plane) (k : ℝ) := k * Complex.normSq w - branchRe w k ^ 2
/-- Coordinates on the new line of centres, with prescribed handedness; `⟨r,h⟩ = r + h I`. -/
private def branchCoord (w : Plane) (k : ℝ) : Plane :=
  ⟨branchRe w k, if w.im < 0 then -Real.sqrt (branchRad w k) else Real.sqrt (branchRad w k)⟩

private lemma branchRad_one (w : Plane) : branchRad w 1 = w.im ^ 2 := by
  simp [branchRad, branchRe, Complex.normSq_apply]; ring

private lemma branchCoord_one (w : Plane) : branchCoord w 1 = w := by
  apply Complex.ext
  · simp [branchCoord, branchRe]
  · simp only [branchCoord, branchRad_one, Real.sqrt_sq_eq_abs]
    split_ifs with h
    · simp [abs_of_neg h]
    · simp [abs_of_nonneg (le_of_not_gt h)]

private lemma continuous_branchRad (w : Plane) : Continuous (branchRad w) := by
  unfold branchRad branchRe; fun_prop

private lemma continuous_branchCoord (w : Plane) : Continuous (branchCoord w) := by
  unfold branchCoord
  simp only [Complex.mk_eq_add_mul_I]
  split_ifs <;> unfold branchRad branchRe <;> fun_prop

private lemma normSq_sub_one_coord (w : Plane) :
    Complex.normSq (w - 1) = Complex.normSq w + 1 - 2 * w.re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]; ring

private lemma branchCoord_norms (w : Plane) (k : ℝ) (h : 0 ≤ branchRad w k) :
    Complex.normSq (branchCoord w k) = k * Complex.normSq w ∧
    Complex.normSq (branchCoord w k - 1) = k * Complex.normSq (w - 1) := by
  have he : Complex.normSq (branchCoord w k) = k * Complex.normSq w := by
    simp only [branchCoord, Complex.normSq_mk, ← sq]
    split_ifs <;> simp only [neg_sq, Real.sq_sqrt h] <;> unfold branchRad <;> ring
  refine ⟨he, ?_⟩
  rw [normSq_sub_one_coord, he, normSq_sub_one_coord]
  change _ + 1 - 2 * branchRe w k = _
  unfold branchRe; ring

/-- A transverse intersection of two circles continues when their centres are perturbed
independently.  The two radii need not be equal. `((x-a)/(b-a)).im ≠ 0` says the three
points are not collinear.  The branch has the two prescribed radii **exactly**. -/
theorem circle_intersection_continuation {a b x : Plane} (hab : b ≠ a)
    (htr : ((x - a) / (b - a)).im ≠ 0) :
    ∃ f : Plane × Plane → Plane, ContinuousAt f (a, b) ∧ f (a, b) = x ∧
      ∀ᶠ c in 𝓝 (a, b), dist (f c) c.1 = dist x a ∧ dist (f c) c.2 = dist x b := by
  let w := (x - a) / (b - a)
  let d (c : Plane × Plane) := c.2 - c.1
  let k (c : Plane × Plane) := Complex.normSq (b - a) / Complex.normSq (d c)
  let f (c : Plane × Plane) := c.1 + d c * branchCoord w (k c)
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab
  have hd0 : Complex.normSq (b - a) ≠ 0 := (Complex.normSq_pos.mpr hd).ne'
  have hdc : Continuous d := by unfold d; fun_prop
  have hkc : ContinuousAt k (a,b) :=
    continuousAt_const.div (Complex.continuous_normSq.comp hdc).continuousAt hd0
  have hk : k (a,b) = 1 := div_self hd0
  have hw : (b-a)*w = x-a := by dsimp [w]; field_simp
  have hw' : (b-a)*(w-1) = x-b := by rw [mul_sub, hw, mul_one]; abel
  have hf : ContinuousAt f (a,b) := continuous_fst.continuousAt.add
    (hdc.continuousAt.mul ((continuous_branchCoord w).continuousAt.comp hkc))
  have hf0 : f (a,b) = x := by
    change a + (b-a) * branchCoord w (k (a,b)) = x
    rw [hk, branchCoord_one, hw]; abel
  refine ⟨f, hf, hf0, ?_⟩
  have hpos : ∀ᶠ c in 𝓝 (a,b), 0 < branchRad w (k c) := by
    have h0 : 0 < branchRad w (k (a,b)) := by
      rw [hk,branchRad_one]; exact sq_pos_of_ne_zero htr
    exact ((continuous_branchRad w).continuousAt.comp hkc).eventually (eventually_gt_nhds h0)
  have hdne : ∀ᶠ c in 𝓝 (a,b), Complex.normSq (d c) ≠ 0 :=
    (Complex.continuous_normSq.comp hdc).continuousAt.eventually_ne hd0
  filter_upwards [hpos, hdne] with c hc hne
  have hr := branchCoord_norms w (k c) hc.le
  have hscale : Complex.normSq (d c) * k c = Complex.normSq (b-a) := by
    dsimp [k]; field_simp
  have h2f : f c - c.2 = d c * (branchCoord w (k c) - 1) := by
    dsimp [f]; rw [mul_sub, mul_one]; dsimp [d]; ring
  constructor
  · apply (sq_eq_sq₀ (dist_nonneg) (dist_nonneg)).mp
    rw [Complex.dist_eq, Complex.dist_eq, Complex.sq_norm, Complex.sq_norm,
      show f c - c.1 = d c * branchCoord w (k c) by dsimp [f]; abel,
      Complex.normSq_mul, hr.1, ← mul_assoc, hscale, ← Complex.normSq_mul, hw]
  · apply (sq_eq_sq₀ (dist_nonneg) (dist_nonneg)).mp
    rw [Complex.dist_eq, Complex.dist_eq, Complex.sq_norm, Complex.sq_norm,
      h2f, Complex.normSq_mul, hr.2, ← mul_assoc, hscale, ← Complex.normSq_mul, hw']

/-- Neighborhood form of circle continuation. -/
theorem eventually_circle_intersection {a b x : Plane} (hab : b ≠ a)
    (htr : ((x - a) / (b - a)).im ≠ 0) {N : Set Plane} (hN : N ∈ 𝓝 x) :
    ∀ᶠ c in 𝓝 (a,b), ∃ u ∈ N, dist u c.1 = dist x a ∧ dist u c.2 = dist x b := by
  obtain ⟨f,hf,hfx,h⟩ := circle_intersection_continuation hab htr
  rw [← hfx] at hN
  filter_upwards [hf.preimage_mem_nhds hN, h] with c hNc hc using ⟨_,hNc,hc⟩

/-- For two unit neighbours, separation strictly between zero and two guarantees
transversality. -/
theorem unit_triangle_transverse {a b x : Plane} (ha : dist x a = 1) (hb : dist x b = 1)
    (hab : a ≠ b) (hlt : dist a b < 2) : ((x-a)/(b-a)).im ≠ 0 := by
  let w := (x-a)/(b-a)
  have hd : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hw : (b-a)*w = x-a := by dsimp [w]; field_simp
  have hw' : (b-a)*(w-1) = x-b := by rw [mul_sub, hw, mul_one]; abel
  have hA : ‖b-a‖ * ‖w‖ = 1 := by rw [← norm_mul,hw]; simpa [Complex.dist_eq] using ha
  have hB : ‖b-a‖ * ‖w-1‖ = 1 := by rw [← norm_mul,hw']; simpa [Complex.dist_eq] using hb
  have he : ‖w‖ = ‖w-1‖ := mul_left_cancel₀ (norm_ne_zero_iff.mpr hd) (hA.trans hB.symm)
  have he' : Complex.normSq w = Complex.normSq (w-1) := by simp only [Complex.normSq_eq_norm_sq,he]
  rw [normSq_sub_one_coord] at he'
  have hr : w.re = 1/2 := by linarith
  intro hi
  have hi' : w.im = 0 := hi
  have hn : ‖w‖ = 1/2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
    rw [Complex.sq_norm,Complex.normSq_apply,hr,hi']; norm_num
  rw [hn] at hA
  rw [dist_comm,Complex.dist_eq] at hlt
  linarith

/-- Nearby pairs of centres still see a common unit neighbour close to the specified
intersection.  The hypotheses exclude coincident centres and the diameter case. -/
theorem eventually_common_unit_neighbor {a b x : Plane} (ha : dist x a = 1) (hb : dist x b = 1)
    (hab : a ≠ b) (hlt : dist a b < 2) {N : Set Plane} (hN : N ∈ 𝓝 x) :
    ∀ᶠ c in 𝓝 (a,b), ∃ u ∈ N, dist u c.1 = 1 ∧ dist u c.2 = 1 := by
  simpa only [ha, hb] using eventually_circle_intersection hab.symm
    (unit_triangle_transverse ha hb hab hlt) hN

/-- Oriented area of the parallelogram spanned by complex plane vectors. -/
def planeCross (u v : Plane) : ℝ := u.re * v.im - u.im * v.re

@[simp] theorem planeCross_self (u : Plane) : planeCross u u = 0 := by simp [planeCross,mul_comm]
theorem planeCross_swap (u v : Plane) : planeCross v u = -planeCross u v := by
  unfold planeCross; ring

/-- Real-coordinate transversality is equivalent to a nonreal normalized coordinate. -/
theorem div_im_ne_zero_of_planeCross {u v : Plane} (h : planeCross u v ≠ 0) :
    (u/v).im ≠ 0 := by
  have hv : v ≠ 0 := fun e => h (by simp [e,planeCross])
  rw [Complex.div_im, ← sub_div]
  apply div_ne_zero _ (Complex.normSq_pos.mpr hv).ne'
  intro he; apply h; unfold planeCross; linarith

/-- A nonzero vector cannot be parallel to both axes of a nondegenerate pair. -/
theorem nonparallel_at_least_one {u v w : Plane} (h : planeCross u v ≠ 0) (hw : w ≠ 0) :
    planeCross u w ≠ 0 ∨ planeCross v w ≠ 0 := by
  by_contra! hs
  obtain ⟨hu,hv⟩ := hs
  have hre : planeCross u v * w.re = 0 := by
    unfold planeCross at *; linear_combination v.re*hu - u.re*hv
  have him : planeCross u v * w.im = 0 := by
    unfold planeCross at *; linear_combination v.im*hu - u.im*hv
  exact hw (Complex.ext ((mul_eq_zero.mp hre).resolve_left h) ((mul_eq_zero.mp him).resolve_left h))

/-- Every unit-circle site has arbitrarily close different sites on the same circle, and
one may require their separation to be strictly less than two. -/
theorem unit_neighbor_perturb {x y : Plane} (hxy : dist x y = 1)
    {N : Set Plane} (hN : N ∈ 𝓝 y) : ∃ z ∈ N, dist x z = 1 ∧ y ≠ z ∧ dist y z < 2 := by
  let v (t : ℝ) : Plane := ⟨Real.sqrt (1-t^2),t⟩
  have hv0 : v 0 = 1 := by simp [v, Complex.mk_eq_add_mul_I]
  have hvc : Continuous v := by unfold v; simp only [Complex.mk_eq_add_mul_I]; fun_prop
  let f (t : ℝ) := x + (y-x)*v t
  have hf : Continuous f := continuous_const.add (continuous_const.mul hvc)
  have hf0 : f 0 = y := by dsimp [f]; rw [hv0]; ring
  have hn : ‖y-x‖ = 1 := by rwa [dist_comm,Complex.dist_eq] at hxy
  have hd : y-x ≠ 0 := fun h => by simp [h] at hn
  have hN' : N ∩ Metric.ball y 2 ∈ 𝓝 (f 0) := by
    rw [hf0]; exact inter_mem hN (Metric.ball_mem_nhds _ (by norm_num))
  have hP : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ N ∩ Metric.ball y 2 :=
    nhdsWithin_le_nhds (hf.continuousAt.preimage_mem_nhds hN')
  have ht0 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have ht1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨hNt,hball⟩, ht, ht'⟩ := (hP.and (ht0.and ht1)).exists
  have hsa : 0 ≤ 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht') (show 0 < 1+t by linarith)]
  have hnv : ‖v t‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [Complex.sq_norm,v,Complex.normSq_mk, ← sq, Real.sq_sqrt hsa]
  refine ⟨f t,hNt,?_,?_,by rwa [dist_comm]⟩
  · rw [dist_comm,Complex.dist_eq,show f t-x = (y-x)*v t by dsimp [f]; abel,
        norm_mul,hn,hnv,one_mul]
  · intro he
    have he' : (y-x)*v t = (y-x)*1 := by dsimp [f] at he; linear_combination -he
    have he'' := congrArg Complex.im (mul_left_cancel₀ hd he')
    exact ht.ne' he''

/-- Every relative neighbourhood on a positive-radius circle contains a nontrivial
preconnected piece through its centre of observation. -/
theorem exists_preconnected_circle_germ {p x : Plane} (hxp : x ≠ p) {S : Set Plane}
    (hS : S ∈ 𝓝[Metric.sphere p (dist x p)] x) :
    ∃ K : Set Plane, IsPreconnected K ∧ K ⊆ S ∧ x ∈ K ∧ ∃ y ∈ K, x ≠ y := by
  obtain ⟨N,hN,hNS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hS
  let v (t : ℝ) : Plane := ⟨Real.sqrt (1-t^2),t⟩
  have hv0 : v 0 = 1 := by simp [v,Complex.mk_eq_add_mul_I]
  have hvc : Continuous v := by unfold v; simp only [Complex.mk_eq_add_mul_I]; fun_prop
  let f (t : ℝ) := p+(x-p)*v t
  have hfc : Continuous f := continuous_const.add (continuous_const.mul hvc)
  have hf0 : f 0 = x := by dsimp [f]; rw [hv0]; ring
  rw [← hf0] at hN
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hfc.continuousAt.preimage_mem_nhds hN)
  let r := min (ε/2) (1/2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrε : r < ε := (min_le_left ..).trans_lt (by linarith)
  have hr1 : r < 1 := (min_le_right ..).trans_lt (by norm_num)
  let K := f '' Icc 0 r
  refine ⟨K,isPreconnected_Icc.image f hfc.continuousOn,?_,hf0 ▸ mem_image_of_mem f (left_mem_Icc.mpr hr.le),
    f r,mem_image_of_mem f (right_mem_Icc.mpr hr.le),?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    have H : 0 ≤ 1-t^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (ht.2.trans hr1.le)) (show 0≤1+t by linarith [ht.1])]
    have hn : ‖v t‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      simp [Complex.sq_norm,v,Complex.normSq_mk, ← sq,Real.sq_sqrt H]
    apply hNS
    constructor
    · apply he; simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] using ht.2.trans_lt hrε
    · rw [Metric.mem_sphere,Complex.dist_eq,Complex.dist_eq,
        show f t-p = (x-p)*v t by dsimp [f]; abel,norm_mul,hn,mul_one]
  · intro h
    have h' : (x-p)*v r = (x-p)*1 := by dsimp [f] at h; linear_combination -h
    exact hr.ne' (congrArg Complex.im (mul_left_cancel₀ (sub_ne_zero.mpr hxp) h'))

/-- The local even-walk geometry behind two-name transport, independently of any chart.
Two endpoints can vary independently near `x`. The three interior vertices of an exact
four-unit-edge walk lie in the prescribed neighbourhoods, alternately on the two sides.
This follows by perturbing two non-antipodal unit rim sites and continuing their chosen
common neighbour `x`. -/
theorem nearby_unit_four_walk {x y : Plane} (hxy : dist x y = 1)
    {N M : Set Plane} (hN : N ∈ 𝓝 x) (hM : M ∈ 𝓝 y) :
    ∀ᶠ e : Plane × Plane in 𝓝 (x,x),
      ∃ v ∈ M, ∃ z ∈ N, ∃ w ∈ M, dist e.1 v = 1 ∧ dist v z = 1 ∧
        dist z w = 1 ∧ dist w e.2 = 1 := by
  obtain ⟨b,hb,hxb,hyb,hlt⟩ := unit_neighbor_perturb hxy (interior_mem_nhds.mpr hM)
  let v (e : Plane × Plane) := e.1 + (y-x)
  let w (e : Plane × Plane) := e.2 + (b-x)
  have hv : v (x,x) = y := by dsimp [v]; abel
  have hw : w (x,x) = b := by dsimp [w]; abel
  have hvc : ContinuousAt v (x,x) := by unfold v; fun_prop
  have hwc : ContinuousAt w (x,x) := by unfold w; fun_prop
  have hp : Tendsto (fun e => (v e,w e)) (𝓝 (x,x)) (𝓝 (y,b)) := by
    rw [← hv, ← hw]; exact hvc.tendsto.prodMk_nhds hwc.tendsto
  have hvM : ∀ᶠ e in 𝓝 (x,x), v e ∈ M := hvc.preimage_mem_nhds (hv ▸ hM)
  have hwM : ∀ᶠ e in 𝓝 (x,x), w e ∈ M := hwc.preimage_mem_nhds (hw ▸ mem_interior_iff_mem_nhds.mp hb)
  filter_upwards [hvM,hwM,hp.eventually (eventually_common_unit_neighbor hxy hxb hyb hlt hN)]
    with e he₁ he₂ hez
  obtain ⟨z,hz,hzv,hzw⟩ := hez
  refine ⟨v e,he₁,z,hz,w e,he₂,?_,(dist_comm ..).trans hzv,hzw,?_⟩
  · rw [dist_comm,Complex.dist_eq,show v e-e.1 = y-x by dsimp [v]; abel]
    simpa only [dist_comm x y,Complex.dist_eq] using hxy
  · rw [Complex.dist_eq,show w e-e.2 = b-x by dsimp [w]; abel]
    simpa only [dist_comm x b,Complex.dist_eq] using hxb

end
end HN4
