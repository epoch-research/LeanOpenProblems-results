import Submission.HNSix.Defs

/-! # A real 60-degree chart and transverse transport

`only F s` is a planar open set, while `arc F x i` is a relative interior
in the angular variable. In particular an arc in `F i` need not meet its
planar interior. The transport theorem uses the latter interior only at
perturbations of the *target*, not on the source arc.
-/
namespace HNSix.MatchGeom
open Set Filter Metric Complex
open scoped Topology
noncomputable section

def rate : ℝ := Real.pi / 3
lemma rate_pos : 0 < rate := by unfold rate; positivity

def dir (t : ℝ) : ℂ := Complex.exp (↑(t * rate) * I)
@[simp] lemma dir_re (t : ℝ) : (dir t).re = Real.cos (t * rate) := Complex.exp_ofReal_mul_I_re _
@[simp] lemma dir_im (t : ℝ) : (dir t).im = Real.sin (t * rate) := Complex.exp_ofReal_mul_I_im _
@[simp] lemma norm_dir (t : ℝ) : ‖dir t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma dir_ne_zero (t : ℝ) : dir t ≠ 0 := Complex.exp_ne_zero _
@[fun_prop] lemma continuous_dir : Continuous dir := by unfold dir; fun_prop
lemma dir_add (s t : ℝ) : dir (s+t) = dir s * dir t := by simp [dir, add_mul, Complex.exp_add]
lemma dir_three : dir 3 = -1 := by simp [dir, rate, show 3*(Real.pi/3) = Real.pi by ring]
lemma dir_add_three (t : ℝ) : dir (t+3) = -dir t := by simp [dir_add, dir_three]
lemma dir_add_six (t : ℝ) : dir (t+6) = dir t := by
  rw [show t+6 = t+3+3 by ring, dir_add_three, dir_add_three, neg_neg]
lemma exists_dir {v : ℂ} (hv : ‖v‖ = 1) : ∃ t, dir t = v := by
  obtain ⟨s,hs⟩ := (Complex.norm_eq_one_iff v).1 hv
  exact ⟨s/rate, by simpa [dir, rate_pos.ne'] using hs⟩

def dot (u v : ℂ) : ℝ := u.re*v.re + u.im*v.im
def det (u v : ℂ) : ℝ := u.re*v.im - u.im*v.re

theorem dot_self (u : ℂ) : dot u u = ‖u‖^2 := by rw [Complex.sq_norm]; rfl
lemma det_swap (u v : ℂ) : det v u = -det u v := by simp only [det]; ring
lemma dot_det_sq (u v : ℂ) : dot u v ^ 2 + det u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [dot,det,Complex.sq_norm,Complex.normSq_apply]; ring
lemma dot_turn (s t : ℝ) : dot (dir s) (dir t * I) = Real.sin ((s-t)*rate) := by
  simp [dot, sub_mul, Real.sin_sub]; ring
lemma dot_turn_pos {s t : ℝ} (h : t < s) (h' : s < t+3) : 0 < dot (dir s) (dir t * I) := by
  rw [dot_turn]; apply Real.sin_pos_of_pos_of_lt_pi (mul_pos (sub_pos.mpr h) rate_pos)
  have := mul_lt_mul_of_pos_right (show s-t < 3 by linarith) rate_pos
  simpa only [rate, show 3*(Real.pi/3) = Real.pi by ring] using this
lemma dot_turn_neg {s t : ℝ} (h : s < t) (h' : t < s+3) : dot (dir s) (dir t * I) < 0 := by
  have hh := dot_turn_pos h h'
  rw [dot_turn, show (s-t)*rate = -((t-s)*rate) by ring, Real.sin_neg]; linarith [dot_turn t s]

/-- Each open arc contains a direction not parallel to any specified nonzero vector. -/
theorem dense_skew {v : ℂ} (hv : v ≠ 0) : Dense {t : ℝ | det (dir t) v ≠ 0} := by
  intro t
  by_contra ht
  have h : ∀ᶠ s in 𝓝 t, det (dir s) v = 0 := by
    simpa [mem_closure_iff_frequently] using ht
  have ht0 := h.self_of_nhds
  have hc := (Real.hasDerivAt_cos (t*rate)).comp t ((hasDerivAt_id t).mul_const rate)
  have hs := (Real.hasDerivAt_sin (t*rate)).comp t ((hasDerivAt_id t).mul_const rate)
  have hd : HasDerivAt (fun s => det (dir s) v) (-rate * dot (dir t) v) t := by
    convert! (hc.mul_const v.im).sub (hs.mul_const v.re) using 1
    · funext s; simp [det]
    · simp [dot]; ring
  have hd' : HasDerivAt (fun s : ℝ => det (dir s) v) 0 t := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h
  have hz := hd.unique hd'
  rcases mul_eq_zero.mp hz with hz | hz
  · exact rate_pos.ne' (neg_eq_zero.mp hz)
  · have he := dot_det_sq (dir t) v
    rw [ht0,hz,norm_dir] at he
    nlinarith [norm_pos_iff.mpr hv, sq_pos_of_pos (norm_pos_iff.mpr hv)]

def trace (F : Hue → Set ℂ) (x : ℂ) (i : Hue) : Set ℝ := {t | x + dir t ∈ F i}
def arc (F : Hue → Set ℂ) (x : ℂ) (i : Hue) : Set ℝ := interior (trace F x i)
def only (F : Hue → Set ℂ) (s : Set Hue) : Set ℂ := {z | ∀ i, z ∈ F i → i ∈ s}

variable {F : Hue → Set ℂ}
lemma closed_phase (hF : IsFiveCover F) (i : Hue) : IsClosed (F i) := hF.1 i ▸ isClosed_closure
lemma closed_trace (hF : IsFiveCover F) (x : ℂ) (i : Hue) : IsClosed (trace F x i) :=
  (closed_phase hF i).preimage (continuous_const.add continuous_dir)
lemma open_only (hF : IsFiveCover F) (s : Set Hue) : IsOpen (only F s) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  change (∀ᶠ z in 𝓝 y, ∀ i, z ∈ F i → i ∈ s)
  apply eventually_all.mpr; intro i
  by_cases hi : i ∈ s
  · exact .of_forall fun _ _ => hi
  · filter_upwards [(closed_phase hF i).isOpen_compl.mem_nhds (show y ∉ F i from fun h => hi (hy i h))] with z hz h using (hz h).elim
lemma unique_interior (hF : IsFiveCover F) {y : ℂ} {i : Hue} (h : ∀ j, y ∈ F j → j = i) :
    y ∈ interior (F i) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(open_only hF {i}).mem_nhds (show y ∈ only F {i} from h)] with z hz
  obtain ⟨j,hj⟩ := hF.2.1 z
  simpa only [show j = i from hz j hj] using hj
lemma only_subset_interior_pair (hF : IsFiveCover F) (a b : Hue) : only F {a,b} ⊆ interior (F a ∪ F b) := by
  apply interior_maximal _ (open_only hF _)
  intro z hz
  obtain ⟨i,hi⟩ := hF.2.1 z
  rcases hz i hi with rfl | rfl
  · exact Or.inl hi
  · exact Or.inr hi

lemma pair_other (hF : IsFiveCover F) {p z : ℂ} {a b : Hue} (hp : p ∈ F a)
    (hz : z ∈ only F {a,b}) (hu : dist z p = 1) : z ∈ F b := by
  by_contra h
  apply hF.2.2 a z (unique_interior hF ?_) p hp hu
  intro j hj; rcases hz j hj with hj' | rfl
  · exact hj'
  · exact (h hj).elim

/-- Transverse arc transport: even the *closed support* is absent at the
    target of a unit edge whose direction is not parallel to the arc's radius. -/
theorem transverse (hF : IsFiveCover F) {x : ℂ} {i : Hue} {t : ℝ}
    (ht : t ∈ arc F x i) {v : ℂ} (hv : ‖v‖ = 1) (htr : det (dir t) v ≠ 0) :
    x + dir t + v ∉ F i := by
  let y := x + dir t + v
  let f := fun s : ℝ => Complex.normSq (y-(x+dir s))
  have hft : f t = 1 := by simp [f,y,Complex.normSq_eq_norm_sq,hv]
  have hc := (Real.hasDerivAt_cos (t*rate)).comp t ((hasDerivAt_id t).mul_const rate)
  have hs := (Real.hasDerivAt_sin (t*rate)).comp t ((hasDerivAt_id t).mul_const rate)
  have hc' := (hc.const_sub (y.re-x.re))
  have hs' := (hs.const_sub (y.im-x.im))
  have hd : HasDerivAt f (-2 * rate * det (dir t) v) t := by
    convert! (hc'.mul hc').add (hs'.mul hs') using 1
    · funext s; simp [f,Complex.normSq_apply]; ring
    · simp [y, det]; ring
  have hne : -2 * rate * det (dir t) v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) rate_pos.ne') htr
  obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp ht)
  have hI := isOpen_Ioo.mem_nhds hlr
  obtain ⟨a, ha,ha'⟩ : ∃ a ∈ Ioo l r, f a < f t := by
    by_contra! h
    exact hne (IsLocalMin.hasDerivAt_eq_zero (Filter.mem_of_superset hI h) hd)
  obtain ⟨b, hb,hb'⟩ : ∃ b ∈ Ioo l r, f t < f b := by
    by_contra! h
    exact hne (IsLocalMax.hasDerivAt_eq_zero (Filter.mem_of_superset hI h) hd)
  rw [hft] at ha' hb'
  intro hy
  have hy' : y ∈ closure (interior (F i)) := by rwa [hF.1]
  have hca : Continuous (fun z : ℂ => Complex.normSq (z-(x+dir a))) := by fun_prop
  have hcb : Continuous (fun z : ℂ => Complex.normSq (z-(x+dir b))) := by fun_prop
  obtain ⟨z,hz,h₁,h₂⟩ := ((mem_closure_iff_frequently.mp hy').and_eventually
    ((hca.continuousAt.eventually_lt continuousAt_const ha').and (continuousAt_const.eventually_lt hcb.continuousAt hb'))).exists
  have hcv : Continuous (fun s : ℝ => Complex.normSq (z-(x+dir s))) := by fun_prop
  obtain ⟨s, hsl,he⟩ := isPreconnected_Ioo.intermediate_value ha hb hcv.continuousOn ⟨h₁.le,h₂.le⟩
  apply hF.2.2 i z hz (x+dir s) (hsub hsl)
  rw [dist_eq_norm]
  change Complex.normSq (z-(x+dir s)) = 1 at he
  rw [Complex.normSq_eq_norm_sq] at he
  nlinarith [norm_nonneg (z-(x+dir s))]

end
end HNSix.MatchGeom
