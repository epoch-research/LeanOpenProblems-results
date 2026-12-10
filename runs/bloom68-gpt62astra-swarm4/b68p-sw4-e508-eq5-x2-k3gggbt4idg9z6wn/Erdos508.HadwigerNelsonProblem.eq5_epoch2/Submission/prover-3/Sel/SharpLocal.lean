import Submission.Sel.Basic

/-! Local tools for a sharp angular switch. All angles are real lifts. -/
namespace HNSel.Sharp
open Set Filter Metric
open scoped Topology
noncomputable section

@[simp] theorem ph_zero : phase 0 = 1 := by simp [phase]
@[simp] theorem ph_norm (a : ℝ) : ‖phase a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem ph_sq (a : ℝ) : Complex.normSq (phase a) = 1 := by rw [← Complex.sq_norm,ph_norm,one_pow]
theorem ph_add (a b : ℝ) : phase (a+b) = phase a * phase b := by simp [phase, add_mul, Complex.exp_add]
@[fun_prop] theorem ph_cont : Continuous phase := by unfold phase; fun_prop
@[simp] theorem ph_re (a : ℝ) : (phase a).re = Real.cos a := Complex.exp_ofReal_mul_I_re _
@[simp] theorem ph_im (a : ℝ) : (phase a).im = Real.sin a := Complex.exp_ofReal_mul_I_im _

def dot (a b : ℂ) : ℝ := a.re*b.re + a.im*b.im
def det (a b : ℂ) : ℝ := a.re*b.im - a.im*b.re
def gap (a z : ℂ) : ℝ := Complex.normSq (z-a) - 1
@[fun_prop] lemma dot_cont : Continuous (fun p : ℂ × ℂ => dot p.1 p.2) := by unfold dot; fun_prop
@[fun_prop] lemma gap_cont (a : ℂ) : Continuous (gap a) := by unfold gap; fun_prop
lemma dot_I (a b : ℂ) : dot (Complex.I*a) b = det a b := by simp [det,dot,Complex.mul_re, Complex.mul_im]; ring
lemma det_swap (a b : ℂ) : det b a = -det a b := by unfold det; ring
lemma sq_add_scaled (v w : ℂ) (t : ℝ) : Complex.normSq (v + (t : ℂ)*w) =
    Complex.normSq v + t*(2*dot w v + t*Complex.normSq w) := by
  simp [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,dot]; ring
lemma gap_add (a d h : ℂ) (hd : Complex.normSq d = 1) :
    gap a (a+d+h) = 2*dot h d + Complex.normSq h := by
  have H := sq_add_scaled d h 1
  simp [hd] at H; simp [gap,add_assoc,H]

theorem ph_strict (a : ℝ) : HasStrictDerivAt phase (Complex.I*phase a) a := by
  have h := (((hasStrictDerivAt_id (a : ℂ)).mul_const Complex.I).cexp.hasStrictFDerivAt.restrictScalars ℝ).comp a Complex.ofRealCLM.hasStrictFDerivAt
  unfold phase; simpa [mul_comm, Function.comp_def] using h.hasStrictDerivAt

/-- The ordinary angle-sum chart is open at any transverse endpoint pair. -/
theorem sum_chart (a b : ℝ) (hd : det (phase a) (phase b) ≠ 0) :
    map (fun p : ℝ × ℝ => phase p.1 + phase p.2) (𝓝 (a,b)) = 𝓝 (phase a+phase b) := by
  let A := Complex.I * phase a
  let B := Complex.I * phase b
  have h := ((ph_strict a).hasStrictFDerivAt.comp (a,b) (hasStrictFDerivAt_fst (𝕜 := ℝ))).add
    ((ph_strict b).hasStrictFDerivAt.comp (a,b) (hasStrictFDerivAt_snd (𝕜 := ℝ)))
  apply h.map_nhds_eq_of_surj
  rw [LinearMap.range_eq_top]
  intro z
  have H : det A B ≠ 0 := by simpa [A,B,det,Complex.mul_re,Complex.mul_im,sub_eq_add_neg,add_comm] using hd
  refine ⟨(det z B / det A B, det A z / det A B), ?_⟩
  change (det z B / det A B) • A + (det A z / det A B) • B = z
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  all_goals field_simp; unfold det; ring

/-- Strict orientation of a nearby endpoint is read by the power to its nominal unit circle.
The factorization (as opposed to a first-order error bound on both angles jointly) still
works for points arbitrarily close to the circle. -/
theorem gap_orient (a b : ℝ) (hd : det (phase a) (phase b) ≠ 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), ∀ e : ℝ,
    0 < e*gap (phase a) (phase p.1+phase p.2) ↔
    0 < e*(p.1-a)*det (phase a) (phase b) := by
  let D := dslope phase a
  have hD : ContinuousAt D a := continuousAt_dslope_same.mpr (ph_strict a).hasDerivAt.differentiableAt
  have h₀ : D a = Complex.I*phase a := (dslope_same ..).trans (ph_strict a).hasDerivAt.deriv
  let f (p : ℝ × ℝ) := 2*dot (D p.1) (phase p.2) + (p.1-a)*Complex.normSq (D p.1)
  have hcont : ContinuousAt f (a,b) := by
    dsimp [f,dot]; fun_prop (disch := assumption)
  have h : 0 < f (a,b) * det (phase a) (phase b) := by simp [f,h₀,dot_I]; nlinarith [sq_pos_of_ne_zero hd]
  filter_upwards [(hcont.mul continuousAt_const).eventually (lt_mem_nhds h)] with p hp e
  have hw : phase p.1 + phase p.2 - phase a = phase p.2 + ((p.1-a : ℝ):ℂ)*D p.1 := by
    rw [← Complex.real_smul, show (p.1-a) • D p.1 = _ from sub_smul_dslope ..]; abel
  unfold gap; rw [hw,sq_add_scaled,ph_sq]; change 0 < e*(1+(p.1-a)*f p-1) ↔ _
  rw [show e*(1+(p.1-a)*f p-1) = (e*(p.1-a))*f p by ring]
  rcases mul_pos_iff.mp hp with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · simp [h₁,h₂]
  · simp [mul_pos_iff,h₁,h₂,h₁.not_gt,h₂.not_gt]

def arc (s : Pure) (b : Bool) : Set ℝ := if b then s.pos else s.neg
lemma arc_open (s : Pure) (b : Bool) : IsOpen (arc s b) := by cases b <;> first | exact s.neg_open | exact s.pos_open
lemma arc_step (s : Pure) (b : Bool) (x : ℝ) : x+sixth ∈ arc s (!b) ↔ x ∈ arc s b := by
  cases b <;> first | exact s.flip_pos x | exact s.flip_neg x
lemma pure_of_good {s : Pure} {d : ℝ} (h : d ∉ s.border) : ∃ b : Bool, d ∈ arc s b := by
  have : d ∈ s.pos ∪ s.neg := not_not.mp h
  rcases this with h|h; exact ⟨true,h⟩; exact ⟨false,h⟩
lemma mask_of_arc {s : Pure} {b : Bool} {x y : ℝ} (hx : x ∈ arc s b) (hy : y ∈ arc s (!b)) :
    phase x+phase y ∈ s.mask := by
  cases b
  · exact ⟨y,hy,x,hx,add_comm ..⟩
  · exact ⟨x,hx,y,hy,rfl⟩

/-- `b` is the sign on the right of a sharp switch. -/
def Switch (s : Pure) (a : ℝ) (b : Bool) := ∀ᶠ u in 𝓝 a,
    (a < u → u ∈ arc s b) ∧ (u < a → u ∈ arc s (!b))

theorem switch_of_isolated {s : Pure} {x : ℝ} (hx : x ∈ s.border)
    (hi : ∃ r > 0, ∀ y ∈ ball x r, y ∈ s.border → y=x) : ∃ b, Switch s x b := by
  obtain ⟨r,hr,hi⟩ := hi
  have H (y) (hy : y ∈ ball x r) (hne : y ≠ x) : y ∈ s.pos ∪ s.neg := by
    by_contra hn; exact hne (hi y hy hn)
  have R := isPreconnected_Ioo.subset_or_subset s.pos_open s.neg_open s.disjoint_sets
    (s := Ioo x (x+r)) (fun y hy => H y (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hy.1],hy.2⟩) hy.1.ne')
  have L := isPreconnected_Ioo.subset_or_subset s.pos_open s.neg_open s.disjoint_sets
    (s := Ioo (x-r) x) (fun y hy => H y (by rw [Real.ball_eq_Ioo]; exact ⟨hy.1,by linarith [hy.2]⟩) hy.2.ne)
  have excl (b : Bool) (hR : Ioo x (x+r) ⊆ arc s b) (hL : Ioo (x-r) x ⊆ arc s b) : False := by
    have hnot : x ∉ arc s (!b) := by cases b <;> exact fun h => hx (by first | exact Or.inl h | exact Or.inr h)
    have disj : Disjoint (arc s b) (arc s (!b)) := by cases b <;> first | exact s.disjoint_sets | exact s.disjoint_sets.symm
    have hball : ball x r ⊆ (arc s (!b))ᶜ := by
      intro y hy; rw [Real.ball_eq_Ioo] at hy
      rcases lt_trichotomy y x with h|rfl|h
      · exact disjoint_left.mp disj (hL ⟨hy.1,h⟩)
      · exact hnot
      · exact disjoint_left.mp disj (hR ⟨h,hy.2⟩)
    have hn : x ∈ (closure (arc s (!b)))ᶜ := by
      rw [← interior_compl,mem_interior_iff_mem_nhds]; exact mem_of_superset (ball_mem_nhds x hr) hball
    cases b
    · exact hx (Or.inr (s.neg_eq ▸ hn))
    · exact hx (Or.inl (s.pos_eq ▸ hn))
  have doneR (b : Bool) (hR : Ioo x (x+r) ⊆ arc s b) (hL : Ioo (x-r) x ⊆ arc s (!b)) : Switch s x b := by
    filter_upwards [Ioo_mem_nhds (show x-r<x by linarith) (show x<x+r by linarith)] with y hy using
      ⟨fun h => hR ⟨h,hy.2⟩, fun h => hL ⟨hy.1,h⟩⟩
  rcases R with R|R <;> rcases L with L|L
  · exact (excl true R L).elim
  · exact ⟨true,doneR true R L⟩
  · exact ⟨false,doneR false R L⟩
  · exact (excl false R L).elim

lemma switch_next {s : Pure} {a : ℝ} {b : Bool} (hs : Switch s a b) : Switch s (a+sixth) (!b) := by
  have ht : Tendsto (fun u : ℝ => u-sixth) (𝓝 (a+sixth)) (𝓝 a) := by
    have h : Continuous (fun u : ℝ => u-sixth) := by fun_prop
    simpa using h.tendsto (a+sixth)
  filter_upwards [ht.eventually hs] with u hu
  constructor
  · intro h; simpa using (arc_step s b (u-sixth)).mpr (hu.1 (by linarith))
  · intro h; simpa using (arc_step s (!b) (u-sixth)).mpr (hu.2 (by linarith))

lemma inner_regular {s : Pure} {b : Bool} {u v : ℝ} (hu : u ∈ arc s b) (hv : v ∈ arc s (!b))
    (hd : det (phase u) (phase v) ≠ 0) : phase u+phase v ∈ interior s.mask := by
  rw [mem_interior_iff_mem_nhds, ← sum_chart u v hd, mem_map]
  filter_upwards [(continuous_fst.tendsto (u,v)).eventually ((arc_open s b).mem_nhds hu),
    (continuous_snd.tendsto (u,v)).eventually ((arc_open s (!b)).mem_nhds hv)] with p hp hq
  exact mask_of_arc hp hq

/-- Circle test when only the first endpoint is at a switch. The sign of `e` specifies
which side gives the opposite color to the second endpoint. -/
theorem one_circle {s : Pure} {b : Bool} {a d e : ℝ} (hd : d ∈ arc s (!b))
    (hw : ∀ᶠ u in 𝓝 a, 0 < e*(u-a)*det (phase a) (phase d) → u ∈ arc s b)
    (htr : det (phase a) (phase d) ≠ 0) :
    ∀ᶠ z in 𝓝 (phase a+phase d), 0 < e*gap (phase a) z → z ∈ interior s.mask := by
  rw [← sum_chart a d htr, eventually_map]
  have H : Continuous (fun p : ℝ × ℝ => det (phase p.1) (phase p.2)) := by unfold det; fun_prop
  filter_upwards [gap_orient a d htr, continuous_fst.continuousAt.tendsto.eventually hw,
    continuous_snd.continuousAt.tendsto.eventually ((arc_open s _).mem_nhds hd),
    (H.continuousAt (x := (a,d))).eventually_ne htr] with p hp hu hv ht hgap
  exact inner_regular (hu ((hp e).mp hgap)) hv ht

lemma one_circle_choice {s : Pure} {b : Bool} {a d : ℝ} (hs : Switch s a b)
    (hg : d ∉ s.border) (ht : det (phase a) (phase d) ≠ 0) :
    ∃ e : ℝ, e ≠ 0 ∧ ∀ᶠ z in 𝓝 (phase a+phase d), 0 < e*gap (phase a) z → z ∈ interior s.mask := by
  obtain ⟨v,hv⟩ := pure_of_good hg
  let D := det (phase a) (phase d)
  by_cases he : v = !b
  · subst v; refine ⟨D,ht,one_circle hv ?_ ht⟩
    filter_upwards [hs] with u hu h
    apply hu.1; change 0 < D*(u-a)*D at h
    by_contra! h'; nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (sq_nonneg D)]
  · have he' : v = b := by cases v <;> cases b <;> simp_all
    subst v; refine ⟨-D,neg_ne_zero.mpr ht,one_circle (b := !b) (by simpa using hv) ?_ ht⟩
    filter_upwards [hs] with u hu h
    apply hu.2; change 0 < -D*(u-a)*D at h
    by_contra! h'; nlinarith [mul_nonneg (sub_nonneg.mpr h') (sq_nonneg D)]

/-- Two switches with the same orientation (e.g. the nominal summands at a hexagon
vertex). The two exterior sectors and the two interior sectors are selected in pairs. -/
theorem two_circles {s : Pure} {b : Bool} {a d : ℝ} (ha : Switch s a b) (hd : Switch s d b)
    (ht : det (phase a) (phase d) ≠ 0) :
    ∀ᶠ z in 𝓝 (phase a+phase d), 0 < gap (phase a) z * gap (phase d) z → z ∈ interior s.mask := by
  rw [← sum_chart a d ht, eventually_map]
  have ht' : det (phase d) (phase a) ≠ 0 := by rw [det_swap]; exact neg_ne_zero.mpr ht
  have H : Continuous (fun p : ℝ × ℝ => det (phase p.1) (phase p.2)) := by unfold det; fun_prop
  filter_upwards [gap_orient a d ht,
      (continuous_swap.tendsto (a,d)).eventually (gap_orient d a ht'),
      continuous_fst.continuousAt.tendsto.eventually ha, continuous_snd.continuousAt.tendsto.eventually hd,
      (H.continuousAt (x := (a,d))).eventually_ne ht] with p hg hj hu hv hn hm
  have h₁ := hg (gap (phase d) (phase p.1+phase p.2))
  have h₂ := hj ((p.1-a)*det (phase a) (phase d))
  change (0 < _ * gap (phase d) (phase p.2+phase p.1) ↔ 0 < _*(p.2-d)*_) at h₂
  rw [add_comm (phase p.2),show det (phase d) (phase a) = -det (phase a) (phase d) from det_swap ..] at h₂
  have h3 := h₁.mp (by nlinarith only [hm])
  have h4 := h₂.mp (by nlinarith only [h3])
  have hp : (p.1-a)*(p.2-d) < 0 := by
    by_contra! hh; nlinarith [mul_nonneg hh (sq_nonneg (det (phase a) (phase d)))]
  rcases mul_neg_iff.mp hp with ⟨hp,hq⟩|⟨hp,hq⟩
  · exact inner_regular (hu.1 (by linarith)) (hv.2 (by linarith)) hn
  · exact inner_regular (hu.2 (by linarith)) (by simpa using hv.1 (show d<p.2 by linarith)) hn

end
end HNSel.Sharp
