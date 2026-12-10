import Mathlib
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.UnitDistancePlaneGraph
import Submission.P6Aux.CurveWeak

/-! An order-preserving real motion drifting across a fixed-point gap realizes a
prescribed translation strictly shorter than the gap, even on deleting any finite set
of forbidden positions. All forward iterates of the starting point can avoid the set. -/
namespace R16Circles
open Set Function Filter Topology

private theorem tailGap {a b : ℝ} (hab : a < b) {K : Set ℝ} (hK : K.Finite) :
    ∃ v, a ≤ v ∧ v < b ∧ ∀ z ∈ Ioo v b, z ∉ K := by
  induction K, hK using Set.Finite.induction_on with
  | empty => exact ⟨a, le_rfl, hab, by simp⟩
  | @insert w K _ _ ih =>
    obtain ⟨v, hv, hvb, H⟩ := ih
    by_cases hw : w < b
    · refine ⟨max v w, hv.trans (le_max_left ..), max_lt hvb hw, ?_⟩
      intro z hz
      exact fun h ↦ (mem_insert_iff.mp h).elim
        (ne_of_gt ((le_max_right ..).trans_lt hz.1)) (H z ⟨(le_max_left ..).trans_lt hz.1,hz.2⟩)
    · refine ⟨v,hv,hvb,?_⟩
      intro z hz h
      exact (mem_insert_iff.mp h).elim (fun e ↦ hw (e ▸ hz.2)) (H z hz)

private theorem iterate_mem_gap {f : ℝ → ℝ} (hi : StrictMono f) {a b : ℝ}
    (ha : f a = a) (hb : f b = b) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo a b) :
    f^[n] x ∈ Ioo a b := by
  exact MapsTo.iterate (f := f) (s := Ioo a b) (fun z hz ↦
    ⟨ha ▸ hi hz.1, hb ▸ hi hz.2⟩) n hx

/-- Monotone iterates converge to the right end of a strict right-drift gap. -/
theorem tendsto_iterate_gap {f : ℝ → ℝ} (hc : Continuous f) (hi : StrictMono f)
    {a b : ℝ} (ha : f a = a) (hb : f b = b) (hf : ∀ x ∈ Ioo a b, x < f x)
    {x : ℝ} (hx : x ∈ Ioo a b) : Tendsto (fun n => f^[n] x) atTop (𝓝 b) := by
  have hm := fun n ↦ iterate_mem_gap hi ha hb n hx
  have hmono : Monotone (fun n => f^[n] x) := monotone_nat_of_le_succ fun n ↦ by
    rw [iterate_succ_apply']; exact (hf _ (hm n)).le
  have hbdd : BddAbove (range fun n => f^[n] x) := ⟨b, forall_mem_range.mpr fun n ↦ (hm n).2.le⟩
  let y := ⨆ n : ℕ, f^[n] x
  have ht : Tendsto (fun n => f^[n] x) atTop (𝓝 y) := tendsto_atTop_ciSup hmono hbdd
  suffices y = b by rwa [this] at ht
  have hyb : y ≤ b := ciSup_le fun n ↦ (hm n).2.le
  have hxy : x ≤ y := le_ciSup (f := fun n => f^[n] x) hbdd 0
  apply eq_of_le_of_not_lt hyb
  intro h
  exact (hf y ⟨hx.1.trans_le hxy,h⟩).ne' (isFixedPt_of_tendsto_iterate ht hc.continuousAt)

/-- Realizes exactly one displacement of length `ρ` by finitely many iterates, with
no forbidden position even in the entire forward orbit. -/
theorem exists_iterate_eq_add_avoiding {f : ℝ → ℝ} (hc : Continuous f) (hi : StrictMono f)
    {a b ρ : ℝ} (ha : f a = a) (hb : f b = b) (hf : ∀ x ∈ Ioo a b, x < f x)
    (hρ : 0 < ρ) (hwide : a + ρ < b) {K : Set ℝ} (hK : K.Finite) :
    ∃ s ∈ Ioo a b, ∃ n : ℕ, f^[n] s = s + ρ ∧
      ∀ j : ℕ, f^[j] s ∈ Ioo a b ∧ f^[j] s ∉ K := by
  let r := b - ρ
  obtain ⟨l,hal,hlr⟩ := exists_between (show a < r by dsimp [r]; linarith)
  have hr : r ∈ Ioo a b := ⟨hal.trans hlr, sub_lt_self _ hρ⟩
  have htl := tendsto_iterate_gap hc hi ha hb hf (x := l) ⟨hal, hlr.trans hr.2⟩
  -- Only finitely many points above `l` in the gap can ever reach a forbidden point.
  let D (w : ℝ) := {s | l ≤ s ∧ s ∈ Ioo a b ∧ ∃ n : ℕ, f^[n] s = w}
  have hD (w : ℝ) : (D w).Finite := by
    by_cases hw : w < b
    · obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp htl).1 w hw)
      apply ((finite_Iio N).biUnion (t := fun n => f^[n] ⁻¹' ({w} : Set ℝ))
        fun n _ ↦ (finite_singleton _).preimage (hi.injective.iterate n).injOn).subset
      rintro s ⟨hls,_,n,hn⟩
      have hnN : n < N := by
        by_contra! h
        exact (hN n h).not_ge (((hi.monotone.iterate n) hls).trans hn.le)
      exact mem_iUnion₂.mpr ⟨n,hnN,hn⟩
    · apply finite_empty.subset
      rintro s ⟨_,hs,n,hn⟩
      exact hw (hn ▸ (iterate_mem_gap hi ha hb n hs).2)
  obtain ⟨v,hlv,hvr,hv⟩ := tailGap hlr (hK.biUnion (fun w _ ↦ hD w))
  have htv := tendsto_iterate_gap hc hi ha hb hf (x := v) ⟨hal.trans_le hlv, hvr.trans hr.2⟩
  obtain ⟨n, hn⟩ := ((tendsto_order.mp htv).1 (v+ρ) (by dsimp [r] at hvr; linarith)).exists
  have hrn := (iterate_mem_gap hi ha hb n hr).2
  obtain ⟨s,hs,heq⟩ := intermediate_value_Ioo' hvr.le (f := fun s ↦ f^[n] s - s)
    ((hc.iterate n).sub continuous_id).continuousOn (a := v) (b := r)
    (show ρ ∈ Ioo (f^[n] r - r) (f^[n] v - v) by dsimp [r] at *; constructor <;> linarith)
  have hsg : s ∈ Ioo a b := ⟨hal.trans (hlv.trans_lt hs.1),hs.2.trans hr.2⟩
  refine ⟨s,hsg,n,by dsimp at heq; linarith,fun j ↦ ⟨iterate_mem_gap hi ha hb j hsg,?_⟩⟩
  intro h
  exact hv s hs (mem_iUnion₂.mpr ⟨f^[j] s,h,hlv.trans hs.1.le,hsg,j,rfl⟩)

end R16Circles

/-! Scalar geometry of a unit circle centered at `d` on the real axis, in polar
coordinates based at the origin. The monotone angular variables `start` and `finish`
have an outward separation on a gap of width more than `π/3`. -/
namespace R16Circles
open Set Function Real
noncomputable section

def Small (d : ℝ) : Prop := 0 < d ∧ d < 1 / 8

def rho : ℝ := π / 3
def beta (d : ℝ) : ℝ := arccos (d / 2)
def q (d m : ℝ) : ℝ := √(1 - (d * sin m)^2)
def rad (d m : ℝ) : ℝ := d * cos m + q d m
def gamma (d m : ℝ) : ℝ := arccos (rad d m / 2)
def delta (d m : ℝ) : ℝ := rho - gamma d m

lemma rho_pos : 0 < rho := by dsimp [rho]; positivity

lemma arccos_half : arccos (1/2 : ℝ) = rho := by
  rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]; rfl

lemma beta_bounds {d : ℝ} (hd : Small d) : rho < beta d ∧ beta d < π / 2 := by
  rcases hd with ⟨h₁,h₂⟩
  exact ⟨arccos_half ▸ arccos_lt_arccos (by linarith) (by linarith : d/2 < 1/2) (by norm_num),
    arccos_lt_pi_div_two.mpr (by positivity)⟩

private lemma comp_bounds {d : ℝ} (hd : Small d) (m : ℝ) :
    |d * sin m| ≤ 1/8 ∧ |d * cos m| ≤ 1/8 := by
  rcases hd with ⟨h₁,h₂⟩
  simp only [abs_mul,abs_of_pos h₁]
  constructor
  · exact le_trans (mul_le_of_le_one_right h₁.le (abs_sin_le_one _)) h₂.le
  · exact le_trans (mul_le_of_le_one_right h₁.le (abs_cos_le_one _)) h₂.le

private lemma root_bounds {d : ℝ} (hd : Small d) (m : ℝ) :
    0 < 1-(d*sin m)^2 ∧ 1/2 ≤ q d m ∧ q d m ≤ 1 := by
  have hu := abs_le.mp (comp_bounds hd m).1
  have hu2 := sq_le_sq' hu.1 hu.2
  have hpos : 0 < 1 - (d*sin m)^2 := by linarith
  exact ⟨hpos,(le_sqrt (by norm_num) hpos.le).mpr (by linarith),
    sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [sq_nonneg (d*sin m)]⟩⟩

lemma rad_bounds {d : ℝ} (hd : Small d) (m : ℝ) : 0 < rad d m ∧ rad d m ≤ 9 / 8 := by
  have hc := abs_le.mp (comp_bounds hd m).2
  have hq := root_bounds hd m
  dsimp [rad]; constructor <;> linarith

lemma rad_quad {d : ℝ} (hd : Small d) (m : ℝ) :
    rad d m ^ 2 - 2 * (d * cos m) * rad d m + d^2 = 1 := by
  have hq : q d m ^ 2 = 1 - (d*sin m)^2 := sq_sqrt (root_bounds hd m).1.le
  unfold rad
  nlinarith [(show d^2*(sin m^2+cos m^2)=d^2 by rw [sin_sq_add_cos_sq,mul_one])]

lemma cos_gamma {d : ℝ} (hd : Small d) (m : ℝ) : cos (gamma d m) = rad d m / 2 :=
  cos_arccos (by linarith [(rad_bounds hd m).1]) (by linarith [(rad_bounds hd m).2])

private lemma rad_factor {d : ℝ} (hd : Small d) (m : ℝ) :
    (rad d m - 1)*(rad d m + 1-2*(d*cos m)) = d*(2*cos m-d) ∧
      0 < rad d m + 1-2*(d*cos m) := by
  constructor
  · nlinarith [rad_quad hd m]
  · linarith [(rad_bounds hd m).1, (abs_le.mp (comp_bounds hd m).2).2]

lemma delta_eq_zero {d m : ℝ} (hd : Small d) (hm : cos m = d/2) : delta d m = 0 := by
  have H := rad_factor hd m
  have he : (rad d m - 1)*(rad d m + 1 - 2*(d*cos m)) = 0 := by rw [H.1,hm]; ring
  have hr : rad d m = 1 := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right H.2.ne')
  rw [delta,gamma,hr,arccos_half,sub_self]

lemma delta_pos {d m : ℝ} (hd : Small d) (hm : m ∈ Ioo (-beta d) (beta d)) : 0 < delta d m := by
  have hb : cos (beta d) = d / 2 := cos_arccos (by linarith [hd.1]) (by linarith [hd.2])
  have hh := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg m)
    (show beta d ≤ π by linarith [(beta_bounds hd).2,pi_pos]) (abs_lt.mpr hm)
  rw [hb,cos_abs] at hh
  have H := rad_factor hd m
  have hpos : 0 < (rad d m - 1)*(rad d m + 1 - 2*(d*cos m)) := by
    rw [H.1]; exact mul_pos hd.1 (by linarith)
  have hr := pos_of_mul_pos_left hpos H.2.le
  unfold delta gamma
  rw [← arccos_half]
  exact sub_pos.mpr (arccos_lt_arccos (by norm_num) (by linarith) (by linarith [(rad_bounds hd m).2]))

private lemma delta_deriv {d : ℝ} (hd : Small d) (m : ℝ) :
    ∃ z : ℝ, HasDerivAt (delta d) z m ∧ |z| < 1 := by
  let u := d*sin m
  let c := d*cos m
  let r := rad d m
  let v := (-u) + (-(2*u*c))/(2*q d m)
  have hu : |u| ≤ 1/8 := (comp_bounds hd m).1
  have hc : |c| ≤ 1/8 := (comp_bounds hd m).2
  have hq := (root_bounds hd m).2.1
  have hq' : 0 < q d m := by linarith
  have hc' : HasDerivAt (fun t ↦ d*cos t) (-u) m := by
    simpa [u] using (hasDerivAt_cos m).const_mul d
  have hu' : HasDerivAt (fun t ↦ d*sin t) c m := (hasDerivAt_sin m).const_mul d
  have hs' : HasDerivAt (fun t ↦ 1-(d*sin t)^2) (-(2*u*c)) m := by
    simpa [u] using (hu'.pow 2).const_sub (1 : ℝ)
  have hr' : HasDerivAt (rad d) v m := hc'.add (hs'.sqrt (root_bounds hd m).1.ne')
  have h2 : |(-(2*u*c))/(2*q d m)| ≤ 1/8 := by
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num),
      abs_of_pos (show 0 < 2*q d m by positivity),div_le_iff₀ (by positivity)]
    calc 2 * |u| * |c| ≤ 2 * (1/8) * (1/8 : ℝ) := by gcongr
         _ ≤ 1 / 8 * (2 * q d m) := by linarith
  have hv : |v| ≤ 1/4 := calc
    _ ≤ |-u| + |(-(2*u*c))/(2*q d m)| := abs_add_le ..
    _ ≤ 1/4 := by rw [abs_neg]; linarith
  have rb : 0 < r ∧ r ≤ 9/8 := rad_bounds hd m
  have rb2 : (r/2)^2 ≤ (9/16 : ℝ)^2 := sq_le_sq' (by linarith) (by linarith)
  let z := √(1-(r/2)^2)
  have hz : 1/2 ≤ z := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hz' : 0 < z := by linarith
  have hg : HasDerivAt (gamma d) (-(1/z)*(v/2)) m :=
    (hasDerivAt_arccos (x := r/2) (by linarith) (by linarith)).comp m (hr'.div_const 2)
  refine ⟨_, hg.const_sub rho, ?_⟩
  rw [abs_neg,abs_mul,abs_neg,abs_div,abs_one,abs_of_pos hz',abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [show 1/z*(|v|/2) = |v| / (2*z) by ring, div_lt_one (by positivity)]
  linarith

private def leg (d e m : ℝ) : ℝ := m + e * delta d m

private lemma leg_iso_data {d e : ℝ} (hd : Small d) (he : |e| ≤ 1) :
    StrictMono (leg d e) ∧ Surjective (leg d e) := by
  have H (m : ℝ) : ∃ z, HasDerivAt (leg d e) z m ∧ 0 < z := by
    obtain ⟨z,hz,hz'⟩ := delta_deriv hd m
    refine ⟨_,(hasDerivAt_id m).add (hz.const_mul e),?_⟩
    have h : |e*z| < 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg z) he).trans_lt hz'
    linarith [(abs_lt.mp h).1]
  have hcont : Continuous (leg d e) := continuous_iff_continuousAt.mpr fun m ↦
    (H m).choose_spec.1.continuousAt
  refine ⟨strictMono_of_deriv_pos fun m ↦ (H m).choose_spec.1.deriv ▸ (H m).choose_spec.2,?_⟩
  have hbound (m : ℝ) : |e * delta d m| ≤ π := by
    rw [abs_mul]; apply (mul_le_of_le_one_left (abs_nonneg _) he).trans
    exact abs_le.mpr ⟨by dsimp [delta,rho,gamma]; linarith [arccos_le_pi (rad d m/2),pi_pos],
      by dsimp [delta,rho,gamma]; linarith [arccos_nonneg (rad d m/2),pi_pos]⟩
  intro y
  have hab : y - π ≤ y + π := by linarith [pi_pos]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc hab hcont.continuousOn (show y ∈ Icc _ _ from
    ⟨by dsimp [leg]; linarith [(abs_le.mp (hbound (y-π))).2],
     by dsimp [leg]; linarith [(abs_le.mp (hbound (y+π))).1]⟩)
  exact ⟨x,hx⟩

def start (d : ℝ) (hd : Small d) : ℝ ≃o ℝ :=
  let H := leg_iso_data hd (show |(-1:ℝ)| ≤ 1 by norm_num)
  H.1.orderIsoOfSurjective _ H.2

def finish (d : ℝ) (hd : Small d) : ℝ ≃o ℝ :=
  let H := leg_iso_data hd (show |(1:ℝ)| ≤ 1 by norm_num)
  H.1.orderIsoOfSurjective _ H.2

lemma start_apply {d : ℝ} (hd : Small d) (m : ℝ) : start d hd m = m - delta d m := by
  change m + (-1) * _ = _; ring
lemma finish_apply {d : ℝ} (hd : Small d) (m : ℝ) : finish d hd m = m + delta d m := by
  change m + 1 * _ = _; ring

lemma delta_endpoints {d : ℝ} (hd : Small d) : delta d (-beta d) = 0 ∧ delta d (beta d) = 0 := by
  have h : cos (beta d) = d/2 := cos_arccos (by linarith [hd.1]) (by linarith [hd.2])
  exact ⟨delta_eq_zero hd (by rwa [cos_neg]),delta_eq_zero hd h⟩

end
end R16Circles

/-! Geometric realization of one rightward move by four unit-distance edges. -/
namespace R16Circles
open Set Function Real
noncomputable section

def ray (t : ℝ) : ℂ := Circle.exp t

def upper (d m : ℝ) : ℂ := (rad d m : ℂ) * ray m

def mid (d : ℝ) (hd : Small d) : ℝ ≃o ℝ := (start d hd).symm

def move (d : ℝ) (hd : Small d) : ℝ ≃o ℝ := (mid d hd).trans (finish d hd)

def gap (d : ℝ) : Set ℝ := Ioo (-beta d) (beta d)

@[simp] lemma norm_ray (m : ℝ) : ‖ray m‖ = 1 := Circle.norm_coe _
lemma ray_ne_zero (m : ℝ) : ray m ≠ 0 := by intro he; have := norm_ray m; simp [he] at this
lemma ray_re (m : ℝ) : (ray m).re = cos m := Complex.exp_ofReal_mul_I_re _
lemma ray_im (m : ℝ) : (ray m).im = sin m := Complex.exp_ofReal_mul_I_im _
lemma ray_add (s t : ℝ) : ray (s+t) = ray s * ray t := by rw [ray, Circle.exp_add, Circle.coe_mul]; rfl

lemma ray_chord (s : ℝ) : dist (ray s) (ray (s+rho)) = 1 := by
  have hr : ‖ray rho - 1‖ = 1 := by
    rw [ray,Circle.coe_exp,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
      show rho / 2 = π/6 by dsimp [rho]; ring, sin_pi_div_six]
    norm_num
  rw [dist_comm,Complex.dist_eq,ray_add,← mul_sub_one,Complex.norm_mul,norm_ray,hr,one_mul]

lemma norm_upper {d : ℝ} (hd : Small d) (m : ℝ) : ‖upper d m‖ = rad d m := by
  simp [upper, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rad_bounds hd m).1]

lemma dist_upper {d : ℝ} (hd : Small d) (m : ℝ) : dist (upper d m) (d : ℂ) = 1 := by
  rw [Complex.dist_eq]
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [upper,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul, sub_zero, ray_re, Complex.sub_im, Complex.mul_im, ray_im, add_zero]
  nlinarith [rad_quad hd m, show (rad d m)^2*(sin m^2+cos m^2)=(rad d m)^2 by
    rw [sin_sq_add_cos_sq,mul_one]]

lemma upper_sum {d : ℝ} (hd : Small d) (m : ℝ) :
    ray (m+gamma d m) + ray (m-gamma d m) = upper d m := by
  rw [sub_eq_add_neg,ray_add,ray_add,← mul_add,upper,mul_comm (ray m)]
  congr 1
  apply Complex.ext
  · simp only [Complex.add_re,ray_re,cos_neg,Complex.ofReal_re,cos_gamma hd]; ring
  · simp [ray_im]

lemma start_mid {d : ℝ} (hd : Small d) (t : ℝ) : start d hd (mid d hd t) = t :=
  (start d hd).apply_symm_apply _

lemma move_upper_sum {d : ℝ} (hd : Small d) (t : ℝ) :
    ray (t + rho) + ray (move d hd t - rho) = upper d (mid d hd t) := by
  have ht := start_mid hd t
  rw [start_apply] at ht
  change ray (t + rho) + ray (finish d hd (mid d hd t) - rho) = _
  rw [finish_apply,delta] at *
  convert upper_sum hd (mid d hd t) using 2 <;> congr 1 <;> linarith

lemma motion_gap {d : ℝ} (hd : Small d) :
    move d hd (-beta d) = -beta d ∧ move d hd (beta d) = beta d ∧
    MapsTo (mid d hd) (gap d) (gap d) ∧ MapsTo (move d hd) (gap d) (gap d) ∧
    ∀ t ∈ gap d, t < move d hd t := by
  have hδ := delta_endpoints hd
  have hmid {x} (hx : delta d x = 0) : mid d hd x = x := by
    apply (start d hd).injective
    rw [start_mid,start_apply,hx,sub_zero]
  have hmv {x} (hx : delta d x = 0) : move d hd x = x := by
    change finish d hd (mid d hd x) = x
    rw [hmid hx,finish_apply,hx,add_zero]
  have preserves (f : ℝ ≃o ℝ) (ha : f (-beta d) = -beta d) (hb : f (beta d) = beta d) :
      MapsTo f (gap d) (gap d) := fun _ h ↦ ⟨ha ▸ f.strictMono h.1,hb ▸ f.strictMono h.2⟩
  have hm := preserves _ (hmid hδ.1) (hmid hδ.2)
  refine ⟨hmv hδ.1,hmv hδ.2,hm,preserves _ (hmv hδ.1) (hmv hδ.2),?_⟩
  intro t ht
  have h := start_mid hd t
  rw [start_apply] at h
  change t < finish d hd (mid d hd t)
  rw [finish_apply]; linarith [delta_pos hd (hm ht)]

lemma ray_inj_gap {d : ℝ} (hd : Small d) : InjOn ray (gap d) := by
  intro t ht s hs h
  apply Circle.exp_injOn_Icc (a := -beta d) (b := beta d) _ ⟨ht.1.le,ht.2.le⟩ ⟨hs.1.le,hs.2.le⟩
    (Subtype.ext h)
  linarith [(beta_bounds hd).2,pi_pos]

lemma upper_inj_gap {d : ℝ} (hd : Small d) : InjOn (upper d) (gap d) := by
  intro t ht s hs h
  have he := congrArg norm h
  simp_rw [norm_upper hd] at he
  change (rad d t : ℂ) * ray t = (rad d s : ℂ) * ray s at h
  rw [he] at h
  exact ray_inj_gap hd ht hs (mul_left_cancel₀ (by exact_mod_cast (rad_bounds hd s).1.ne') h)

end
end R16Circles

/-! A fixed finite obstruction for the punctured union of the two normalized circles,
independent of the coloring. -/
namespace R16Circles
open Set Function Real
noncomputable section

def doubleRim {X : Type*} [PseudoMetricSpace X] (x y : X) : Set X :=
  Metric.sphere x 1 ∪ Metric.sphere y 1

def ProperOn₂ {X : Type*} [PseudoMetricSpace X] (c : X → Fin 2) (W : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ W → ∀ ⦃y⦄, y ∈ W → dist x y = 1 → c x ≠ c y

private def site (d : ℝ) (hd : Small d) (k : Fin 5) (s : ℝ) : ℂ :=
  ![ray s,ray (s+rho),upper d (mid d hd s),ray (move d hd s-rho),ray (move d hd s)] k

private lemma site_inj {d : ℝ} (hd : Small d) (k : Fin 5) :
    InjOn (site d hd k) (gap d) := by
  have shift (v : ℝ) : InjOn (fun t ↦ ray (t+v)) (gap d) := by
    intro a ha b hb hh
    simp only [ray_add] at hh
    exact ray_inj_gap hd ha hb (mul_right_cancel₀ (ray_ne_zero v) hh)
  have H := motion_gap hd
  fin_cases k
  · exact ray_inj_gap hd
  · exact shift _
  · exact (upper_inj_gap hd).comp (mid d hd).injective.injOn H.2.2.1
  · change InjOn (fun t ↦ ray (move d hd t - rho)) (gap d)
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (shift (-rho)).comp (move d hd).injective.injOn H.2.2.2.1
  · exact (ray_inj_gap hd).comp (move d hd).injective.injOn H.2.2.2.1

private lemma site_mem {d : ℝ} (hd : Small d) (k : Fin 5) (s : ℝ) :
    site d hd k s ∈ doubleRim 0 (d : ℂ) := by
  have base (t : ℝ) : ray t ∈ doubleRim 0 (d:ℂ) :=
    Or.inl (Metric.mem_sphere.mpr (by rw [dist_zero_right,norm_ray]))
  fin_cases k
  · exact base _
  · exact base _
  · exact Or.inr (Metric.mem_sphere.mpr (dist_upper hd _))
  · exact base _
  · exact base _

private lemma four_step {d : ℝ} (hd : Small d) (s : ℝ) (c : ℂ → Fin 2) {W : Set ℂ}
    (hc : ProperOn₂ c W) (hm : ∀ k, site d hd k s ∈ W) : c (ray s) = c (ray (move d hd s)) := by
  have h₁ : c (ray s) ≠ c (ray (s+rho)) := hc (hm 0) (hm 1) (ray_chord _)
  have h₂ : c (ray (s+rho)) ≠ c (upper d (mid d hd s)) := hc (hm 1) (hm 2) (by
    change dist (ray (s+rho)) (upper d (mid d hd s)) = 1
    rw [← move_upper_sum hd s, dist_self_add_right,norm_ray])
  have h₃ : c (upper d (mid d hd s)) ≠ c (ray (move d hd s-rho)) := hc (hm 2) (hm 3) (by
    change dist (upper d (mid d hd s)) (ray (move d hd s-rho)) = 1
    rw [← move_upper_sum hd s,dist_add_self_left,norm_ray])
  have h₄ : c (ray (move d hd s-rho)) ≠ c (ray (move d hd s)) := hc (hm 3) (hm 4) (by
    change dist (ray (move d hd s-rho)) (ray (move d hd s)) = 1
    simpa using ray_chord (move d hd s-rho))
  omega

private lemma finite_bad {α β : Type*} {f : α → β} {G : Set α} {P : Set β}
    (hi : InjOn f G) (hP : P.Finite) : (G ∩ f ⁻¹' P).Finite :=
  (hP.subset (image_subset_iff.mpr inter_subset_right)).of_finite_image (hi.mono inter_subset_left)

/-- On the normalized horizontal pair of circles there is a finite surviving vertex
set uncolorable with two colors. The same set works for all (not necessarily
measurable) colorings. -/
theorem finite_obstruction_normalized {d : ℝ} (hd : Small d) {P : Set ℂ} (hP : P.Finite) :
    ∃ W : Set ℂ, W.Finite ∧ W ⊆ doubleRim 0 (d : ℂ) \ P ∧ ∀ c : ℂ → Fin 2, ¬ ProperOn₂ c W := by
  let K := ⋃ k : Fin 5, gap d ∩ site d hd k ⁻¹' P
  have hK : K.Finite := finite_iUnion fun k ↦ finite_bad (site_inj hd k) hP
  obtain ⟨h₁,h₂,_,_,hinc⟩ := motion_gap hd
  have hw : -beta d + rho < beta d := by linarith [(beta_bounds hd).1,rho_pos]
  obtain ⟨s,_,n,hn,hclean⟩ := exists_iterate_eq_add_avoiding (move d hd).continuous (move d hd).strictMono
    h₁ h₂ hinc rho_pos hw hK
  let t (j : ℕ) := (move d hd)^[j] s
  let W := ⋃ j ∈ Iic n, range (fun k ↦ site d hd k (t j))
  have hv {j : ℕ} (hj : j ≤ n) (k : Fin 5) : site d hd k (t j) ∈ W :=
    mem_iUnion₂.mpr ⟨j,hj,k,rfl⟩
  refine ⟨W,(finite_Iic n).biUnion (fun j _ ↦ finite_range _),?_,?_⟩
  · intro x hx
    rcases mem_iUnion₂.mp hx with ⟨j,_,k,rfl⟩
    exact ⟨site_mem hd k (t j),fun hp ↦ (hclean j).2 (mem_iUnion.mpr ⟨k,(hclean j).1,hp⟩)⟩
  · intro c hc
    have H (j : ℕ) (hj : j ≤ n) : c (ray s) = c (ray (t j)) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have hj' := Nat.le_of_succ_le hj
        exact (ih hj').trans (by simpa only [t,iterate_succ_apply'] using four_step hd (t j) c hc (hv hj'))
    have hend : dist (ray s) (ray (t n)) = 1 := by dsimp [t]; rw [hn]; exact ray_chord _
    exact hc (hv (j:=0) (Nat.zero_le n) 0) (hv (j:=n) le_rfl 0) hend (H n le_rfl)

end
end R16Circles

/-! # Two close, arbitrarily finitely punctured unit circles are not bipartite

Explicit range: `0 < dist a b < 1 / 8`.  A fixed finite subset of the punctured
union is already not bipartite. No regularity of the coloring is needed. -/
namespace R16Circles
open Set Function
noncomputable section

private lemma map_obstruction {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {a b : X} {f : X → Y} (hi : Isometry f)
    (H : ∀ {Q : Set X}, Q.Finite → ∃ W : Set X, W.Finite ∧ W ⊆ doubleRim a b \ Q ∧
      ∀ c : X → Fin 2, ¬ ProperOn₂ c W) {P : Set Y} (hP : P.Finite) :
    ∃ W : Set Y, W.Finite ∧ W ⊆ doubleRim (f a) (f b) \ P ∧ ∀ c : Y → Fin 2, ¬ ProperOn₂ c W := by
  obtain ⟨W,hfin,hsub,h⟩ := H (Q := f ⁻¹' P) (hP.preimage hi.injective.injOn)
  refine ⟨f '' W,hfin.image _,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hh := hsub hx
    refine ⟨?_,hh.2⟩
    rcases hh.1 with hxa|hxb
    · exact Or.inl ((hi.dist_eq x a).trans hxa)
    · exact Or.inr ((hi.dist_eq x b).trans hxb)
  · intro c hc
    apply h (c ∘ f)
    intro x hx y hy hxy
    exact hc (mem_image_of_mem f hx) (mem_image_of_mem f hy) ((hi.dist_eq _ _).trans hxy)

/-- Any pair in the complex plane at positive separation `< 1/8` has a fixed finite
obstruction after arbitrary finite deletion. -/
theorem finite_obstruction_complex {a b : ℂ} (hd : Small (dist a b)) {P : Set ℂ} (hP : P.Finite) :
    ∃ W : Set ℂ, W.Finite ∧ W ⊆ doubleRim a b \ P ∧ ∀ c : ℂ → Fin 2, ¬ ProperOn₂ c W := by
  let d := dist a b
  let u : ℂ := (b-a)/(d : ℂ)
  have hd0 : 0 < d := hd.1
  have hu : ‖u‖ = 1 := by
    rw [show ‖u‖ = ‖b-a‖ / ‖(d:ℂ)‖ by exact norm_div .., ← Complex.dist_eq, dist_comm b a,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd0,div_self hd0.ne']
  let f (z : ℂ) := a + u*z
  have hi : Isometry f := isometry_iff_dist_eq.mpr fun x y ↦ by
    dsimp [f]; rw [dist_add_left,Complex.dist_eq,←mul_sub,Complex.norm_mul,hu,one_mul,Complex.dist_eq]
  have fz : f 0 = a := by simp [f]
  have fd : f (d:ℂ) = b := by
    dsimp [f,u]; rw [div_mul_cancel₀ _ (by exact_mod_cast hd0.ne')]; abel
  simpa only [fz,fd] using map_obstruction (a:=0) (b:=(d:ℂ)) hi (finite_obstruction_normalized hd) hP

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Finite universal two-color obstruction in the usual Euclidean-space representation. -/
theorem finite_obstruction_plane {a b : Plane} (hd : Small (dist a b)) {P : Set Plane} (hP : P.Finite) :
    ∃ W : Set Plane, W.Finite ∧ W ⊆ doubleRim a b \ P ∧ ∀ c : Plane → Fin 2, ¬ ProperOn₂ c W := by
  let e := Complex.orthonormalBasisOneI.repr
  have hp : Small (dist (e.symm a) (e.symm b)) := by rwa [e.symm.dist_map]
  simpa only [e.apply_symm_apply] using map_obstruction (a := e.symm a) (b := e.symm b) e.isometry
    (finite_obstruction_complex hp) hP

private lemma not_bipartite_of_no_two_color {V : Set Plane} (H : ∀ c : Plane → Fin 2, ¬ ProperOn₂ c V) :
    ¬ (SimpleGraph.UnitDistancePlaneGraph V).IsBipartite := by
  classical
  rintro ⟨C⟩
  let c (x : Plane) := if hx : x ∈ V then C ⟨x,hx⟩ else 0
  apply H c
  intro x hx y hy hxy
  simpa only [c,dif_pos hx,dif_pos hy] using
    (C.valid (v := ⟨x,hx⟩) (w := ⟨y,hy⟩) (show dist x y = 1 from hxy))

/-- Even a finite induced unit-distance subgraph of the survivors is not bipartite. -/
theorem exists_finite_nonbipartite_two_circles {a b : Plane} (hpos : 0 < dist a b)
    (hclose : dist a b < 1 / 8) {P : Set Plane} (hP : P.Finite) :
    ∃ W : Set Plane, W.Finite ∧ W ⊆ (Metric.sphere a 1 ∪ Metric.sphere b 1) \ P ∧
      ¬ (SimpleGraph.UnitDistancePlaneGraph W).IsBipartite := by
  obtain ⟨W,hf,hs,h⟩ := finite_obstruction_plane ⟨hpos,hclose⟩ hP
  exact ⟨W,hf,hs,not_bipartite_of_no_two_color h⟩

/-- Two sufficiently close unit circles still have non-bipartite unit graph after
arbitrary finite deletion. Quantified over all (possibly nonmeasurable) two-colorings. -/
theorem not_isBipartite_punctured_two_circles {a b : Plane} (hpos : 0 < dist a b)
    (hclose : dist a b < 1 / 8) {P : Set Plane} (hP : P.Finite) :
    ¬ (SimpleGraph.UnitDistancePlaneGraph ((Metric.sphere a 1 ∪ Metric.sphere b 1) \ P)).IsBipartite := by
  obtain ⟨_,_,hs,h⟩ := finite_obstruction_plane ⟨hpos,hclose⟩ hP
  apply not_bipartite_of_no_two_color
  intro c hc
  exact h c (fun {_} hx {_} hy hxy ↦ hc (hs hx) (hs hy) hxy)

end
end R16Circles
