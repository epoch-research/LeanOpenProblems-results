import Submission.Sel.Seam
import Submission.Sel.Sharp

/-! Normalize at a **right** endpoint in a good patch. No reflected coordinates
are needed. If the fragment were isolated, the previously certified isolated
switch theorem would already contradict the assumed proper coloring. -/
namespace HNSel.Seam
open Sharp Set Filter Metric
open scoped Topology
noncomputable section

lemma mixed_often {s : Pure} {x : ℝ} (hx : x ∈ s.border)
    (h₁ : x+sharpKappa ∉ s.border) (h₂ : x+2*sharpKappa ∉ s.border)
    {col : ℂ → Fin 3} (hc : ProperThree s.mask col) : ∃ᶠ z in 𝓝 x, z ∈ s.border ∧ z≠x := by
  by_contra hn; rw [not_frequently] at hn
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp hn
  exact no_three_sharp s x hx ⟨r,hr,fun z hz hm => not_not.mp fun he => h z hz ⟨hm,he⟩⟩ h₁ h₂ col hc

lemma border_of_two_closures {s : Pure} {b : Bool} {x : ℝ}
    (ha : x ∈ closure (arc s b)) (hb : x ∈ closure (arc s (!b))) : x ∈ s.border := by
  have A : x ∉ arc s (!b) := by rw [arc_compl]; exact not_not.mpr ha
  have B : x ∉ arc s b := by rw [← Bool.not_not b,arc_compl]; exact not_not.mpr hb
  cases b <;> rintro (h|h) <;> first | exact A h | exact B h

/-- Pick a gap of the chosen sign with its right endpoint between bracketing
bounds. Minimize distance to the closed opposite support *on the right*. -/
lemma right_gap {s : Pure} (b : Bool) {L H p r : ℝ} (hl : L<p) (hp : p<r) (hr : r<H)
    (hm : p ∈ s.border) (hn : r ∈ s.border) :
    ∃ v c : ℝ, L<v ∧ v<c ∧ c<H ∧ c ∈ s.border ∧ Ioo v c ⊆ arc s b := by
  obtain ⟨v,hv,hb⟩ := mem_closure_iff_nhds.mp (border_closure hm b) _ (Ioo_mem_nhds hl hp)
  let K := closure (arc s (!b)) ∩ Ici v
  have hK : IsClosed K := isClosed_closure.inter isClosed_Ici
  have hrK : r ∈ K := ⟨border_closure hn _,hv.2.le⟩
  obtain ⟨c,hc,hmin⟩ := hK.exists_infDist_eq_dist ⟨r,hrK⟩ v
  have least (z : ℝ) (hz : z ∈ K) : c≤z := by
    have d : dist v c ≤ dist v z := hmin ▸ infDist_le_dist_of_mem hz
    rwa [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hc.2),abs_of_nonpos (sub_nonpos.mpr hz.2),neg_sub,neg_sub,sub_le_sub_iff_right] at d
  have hreg : arc s b = (closure (arc s (!b)))ᶜ := by simpa using arc_compl s (!b)
  have hvc : v<c := lt_of_le_of_ne hc.2 fun he => (hreg ▸ hb) (he ▸ hc.1)
  have gap : Ioo v c ⊆ arc s b := by
    intro z hz; rw [hreg]; exact fun he => hz.2.not_ge (least z ⟨he,hz.1.le⟩)
  have hcl := closure_mono gap; rw [closure_Ioo hvc.ne] at hcl
  exact ⟨v,c,hv.1,hvc,(least r hrK).trans_lt hr,border_of_two_closures (hcl (right_mem_Icc.mpr hvc.le)) hc.1,gap⟩

lemma not_border_of_arc {s : Pure} {x : ℝ} {b : Bool} (h : x ∈ arc s b) : x ∉ s.border := fun hx => border_not_arc hx b h
lemma shift_arc (s : Pure) (c u : ℝ) (b : Bool) : u ∈ arc (shifted s c) b ↔ c+u ∈ arc s b := by cases b <;> rfl

/-- Input to the separate expanding dynamics. With `B=arc s b`, `A=arc s (!b)`,
`B` fills a left interval, and both open sets meet *every* right interval. -/
structure DynamicsPatch (s : Pure) (b : Bool) (δ : ℝ) : Prop where
  radius : 0 < δ
  center : (0:ℝ) ∈ s.border
  translates : ∀ y, |y|<δ → y+sharpKappa ∈ arc s b ∧ y+2*sharpKappa ∈ arc s b
  left : Ioo (-δ) 0 ⊆ arc s b
  right : ∀ r : ℝ, 0<r → ∀ d : Bool, (Ioo 0 r ∩ arc s d).Nonempty
  transfer : ∀ y u : ℝ, |y|<δ → |u-y|<δ → y ∈ s.border → u ∈ arc s (!b) →
    y+J (u-y) ∈ arc s b → y+G (u-y) ∈ arc s (!b)

/-- At the normalized endpoint, both the open A sign and its local closed
support are forward-invariant on the right. No linearization is used here. -/
theorem DynamicsPatch.forward {s : Pure} {b : Bool} {δ : ℝ} (P : DynamicsPatch s b δ) :
    ∃ r : ℝ, 0<r ∧ ∀ u ∈ Ioo 0 r,
      (u ∈ arc s (!b) → G u ∈ arc s (!b)) ∧
      (u ∈ closure (arc s (!b)) → G u ∈ closure (arc s (!b))) := by
  have hlim : Tendsto J (𝓝 0) (𝓝 0) := by simpa only [J_zero] using J_smooth.continuousAt.tendsto
  have gc : ∀ᶠ u in 𝓝 (0:ℝ), ContinuousAt G u := (G_smooth.eventually (by decide)).mono fun _ h => h.continuousAt
  have fo : ∀ᶠ u in 𝓝 (0:ℝ), 0<u → u ∈ arc s (!b) → G u ∈ arc s (!b) := by
    filter_upwards [signed_slope J_deriv.hasDerivAt J_zero,hlim.eventually (lt_mem_nhds (neg_lt_zero.mpr P.radius)),
      gt_mem_nhds P.radius] with u ⟨a,ha,_,hn⟩ hJ hu hpos hA
    have hneg : J u < 0 := ha ▸ mul_neg_of_pos_of_neg hpos (hn (by norm_num))
    simpa using P.transfer 0 u (by simpa using P.radius) (by simpa [abs_of_pos hpos] using hu) P.center hA
      (by simpa using P.left ⟨hJ,hneg⟩)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp (gc.and fo)
  have hh (z : ℝ) (hz : z ∈ Ioo 0 r) := h z (show z ∈ ball 0 r by simpa [Real.dist_eq,abs_of_pos hz.1] using hz.2)
  refine ⟨r,hr,fun u hu => ⟨(hh u hu).2 hu.1,fun hm => ?_⟩⟩
  apply mem_closure_iff_frequently.mpr; apply (hh u hu).1.tendsto.frequently
  exact ((mem_closure_iff_frequently.mp hm).and_eventually (isOpen_Ioo.mem_nhds hu)).mono fun z ⟨hz,hi⟩ =>
    (hh z hi).2 hi.1 hz

/-- The radius and the gap endpoint are produced, not assumptions on a putative
selector. This concludes the seam construction before any expansion argument. -/
theorem normalized_patch (s : Pure) (x : ℝ) (hx : x ∈ s.border)
    (h₁ : x+sharpKappa ∉ s.border) (h₂ : x+2*sharpKappa ∉ s.border)
    {col : ℂ → Fin 3} (hc : ProperThree s.mask col) :
    ∃ (c : ℝ) (b : Bool) (δ : ℝ), DynamicsPatch (shifted s c) b δ := by
  obtain ⟨b,D,hD,hd₁,hd₂,rule⟩ := local_transfer s x hx h₁ h₂ hc
  have T (k : ℝ) (h : x+k ∈ arc s b) : ∀ᶠ z in 𝓝 x, z+k ∈ arc s b :=
    (continuous_id.add_const k).continuousAt.eventually_mem ((arc_open s b).mem_nhds h)
  obtain ⟨r,hr,good⟩ := Metric.eventually_nhds_iff_ball.mp ((T _ hd₁).and (T _ hd₂))
  let R := min D r
  have hR : 0<R := lt_min hD hr
  obtain ⟨z,⟨hz,hzx⟩,hzB⟩ := ((mixed_often hx h₁ h₂ hc).and_eventually (show ∀ᶠ z in 𝓝 x, z∈ball x R from ball_mem_nhds _ hR)).exists
  rw [Real.ball_eq_Ioo] at hzB
  have bracket : ∃ v c : ℝ, x-R<v ∧ v<c ∧ c<x+R ∧ c ∈ s.border ∧ Ioo v c ⊆ arc s b := by
    rcases lt_or_gt_of_ne hzx with h|h
    · exact right_gap b hzB.1 h (by linarith) hz hx
    · exact right_gap b (by linarith) h hzB.2 hx hz
  obtain ⟨v,c,hv,hvc,hcR,hm,gap⟩ := bracket
  have hball : |c-x|<R := abs_lt.mpr ⟨by linarith,by linarith⟩
  let δ := min (c-v) (R-|c-x|)
  have hδ : 0<δ := lt_min (sub_pos.mpr hvc) (sub_pos.mpr hball)
  have narrow : δ ≤ R-|c-x| := min_le_right ..
  have hDδ : δ≤D := by linarith [show R≤D from min_le_left ..,abs_nonneg (c-x)]
  have close (y : ℝ) (hy : |y|<δ) : |c+y-x| < R := by
    rw [show c+y-x=c-x+y by ring]; linarith [abs_add_le (c-x) y]
  have hg (y : ℝ) (hy : |y|<δ) : c+y+sharpKappa ∈ arc s b ∧ c+y+2*sharpKappa ∈ arc s b :=
    good _ (show dist (c+y) x < r by rw [Real.dist_eq]; exact (close y hy).trans_le (min_le_right ..))
  have hg0 := hg 0 (by simpa using hδ); simp only [add_zero] at hg0
  have often := mixed_often hm (not_border_of_arc hg0.1) (not_border_of_arc hg0.2) hc
  refine ⟨c,b,δ,hδ,(shifted_border ..).mpr (by simpa),?_,?_,?_,?_⟩
  · intro y hy; simpa only [shift_arc,← add_assoc] using hg y hy
  · intro y hy; apply (shift_arc ..).mpr; exact gap ⟨by linarith [show δ ≤ c-v from min_le_left ..,hy.1],by linarith [hy.2]⟩
  · intro a ha d
    obtain ⟨z,⟨hz,hzc⟩,hz'⟩ := (often.and_eventually (show ∀ᶠ z in 𝓝 c, z ∈ Ioo v (c+a) from Ioo_mem_nhds hvc (by linarith))).exists
    have hcz : c<z := lt_of_le_of_ne (le_of_not_gt fun h => border_not_arc hz b (gap ⟨hz'.1,h⟩)) hzc.symm
    obtain ⟨w,hw,hwA⟩ := mem_closure_iff_nhds.mp (border_closure hz d) _ (Ioo_mem_nhds hcz hz'.2)
    exact ⟨w-c,⟨by linarith [hw.1],by linarith [hw.2]⟩,(shift_arc ..).mpr (by simpa using hwA)⟩
  · intro y u hy hu hF ha hj
    have hyD := (close y hy).trans_le (show R≤D from min_le_left ..)
    have dd : (c+u)-(c+y)=u-y := by abel
    apply (shift_arc ..).mpr
    simpa only [← add_assoc,dd] using rule (c+y) (c+u) hyD (by rw [dd]; exact hu.trans_le hDδ)
      ((shifted_border ..).mp hF) ((shift_arc ..).mp ha) (by simpa only [dd,add_assoc] using (shift_arc ..).mp hj)

end
end HNSel.Seam
