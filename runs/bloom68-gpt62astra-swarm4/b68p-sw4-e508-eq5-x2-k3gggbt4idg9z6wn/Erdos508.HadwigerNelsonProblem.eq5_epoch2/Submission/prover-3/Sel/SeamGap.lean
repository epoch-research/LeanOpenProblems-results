import Submission.Sel.SeamChart

/-! Pure-gap endpoints can be sampled at every mixed center; pinning an exterior
angle uses local openness, not an estimate on the widths of the pure intervals. -/
namespace HNSel.Seam
open Sharp Set Filter Metric
open scoped Topology
noncomputable section

lemma arc_compl (s : Pure) (b : Bool) : arc s (!b) = (closure (arc s b))ᶜ := by
  cases b <;> first | exact s.pos_eq | exact s.neg_eq
lemma disj_arc (s : Pure) (b : Bool) : Disjoint (arc s b) (arc s (!b)) := by
  cases b <;> first | exact s.disjoint_sets | exact s.disjoint_sets.symm
lemma border_not_arc {s : Pure} {x : ℝ} (hx : x ∈ s.border) (b : Bool) : x ∉ arc s b := by
  cases b <;> intro h <;> apply hx <;> first | exact Or.inl h | exact Or.inr h
lemma border_closure {s : Pure} {x : ℝ} (hx : x ∈ s.border) (b : Bool) : x ∈ closure (arc s b) := by
  by_contra hn; exact border_not_arc hx (!b) (arc_compl s b ▸ hn)

/-- `e` points towards the exterior of a gap of sign `!b`. -/
structure Gap (s : Pure) (b : Bool) (c e : ℝ) : Prop where
  mixed : c ∈ s.border
  sign : e = 1 ∨ e = -1
  inside : ∀ᶠ u in 𝓝 c, e*(u-c)<0 → u ∈ arc s (!b)
  outside : ∀ᶠ u in 𝓝 c, u ∈ arc s b → 0 < e*(u-c)

/-- In every prescribed neighborhood of a mixed point there is a suitable
endpoint for either prescribed exterior sign. No null-boundary hypothesis. -/
theorem gap_near {s : Pure} {y : ℝ} (hy : y ∈ s.border) (b : Bool)
    {W : Set ℝ} (hW : W ∈ 𝓝 y) : ∃ c ∈ W, ∃ e, Gap s b c e := by
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨v,hv,hvA⟩ := mem_closure_iff_nhds.mp (border_closure hy (!b)) _ (ball_mem_nhds y (half_pos hr))
  let K := closure (arc s b)
  have hyK : y ∈ K := border_closure hy b
  obtain ⟨c,hc,hmin⟩ := (isClosed_closure (s := arc s b)).exists_infDist_eq_dist ⟨y,hyK⟩ v
  have mind (u) (hu : u ∈ K) : dist v c ≤ dist v u := hmin ▸ infDist_le_dist_of_mem hu
  have hcW : c ∈ W := hrW (show dist c y < r by
    have hd := dist_triangle c v y; rw [dist_comm c v] at hd
    linarith [mind y hyK,show dist v y < r/2 from hv])
  have hvK : v ∉ K := by rwa [arc_compl] at hvA
  have hne : v ≠ c := fun he => hvK (he ▸ hc)
  have ballA (u : ℝ) (hu : dist v u < dist v c) : u ∈ arc s (!b) := by
    rw [arc_compl]; exact fun h => (mind u h).not_gt hu
  have mixed (h : c ∈ closure (arc s (!b))) : c ∈ s.border := by
    have h₁ : c ∉ arc s (!b) := by rw [arc_compl]; exact not_not.mpr hc
    have h₂ : c ∉ arc s b := by rw [← Bool.not_not b,arc_compl]; exact not_not.mpr h
    cases b <;> rintro (hp|hn) <;> first | exact h₁ hp | exact h₁ hn | exact h₂ hp | exact h₂ hn
  refine ⟨c,hcW,?_⟩
  rcases lt_or_gt_of_ne hne with hvc|hcv
  · have hI : Ioo v c ⊆ arc s (!b) := fun u ⟨h₁,h₂⟩ => ballA _ (by rw [Real.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr h₁),abs_of_neg (sub_neg.mpr hvc)]; linarith)
    have hcl := closure_mono hI; rw [closure_Ioo hvc.ne] at hcl
    have hm := mixed (hcl (right_mem_Icc.mpr hvc.le))
    refine ⟨1,hm,Or.inl rfl,?_,?_⟩
    · filter_upwards [lt_mem_nhds hvc] with u hu hh; exact hI ⟨hu,by linarith⟩
    · filter_upwards [lt_mem_nhds hvc] with u hu hub
      rcases lt_trichotomy u c with h|rfl|h
      · exact (disjoint_left.mp (disj_arc s b) hub (hI ⟨hu,h⟩)).elim
      · exact (border_not_arc hm b hub).elim
      · linarith
  · have hI : Ioo c v ⊆ arc s (!b) := fun u ⟨h₁,h₂⟩ => ballA _ (by rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr h₂),abs_of_pos (sub_pos.mpr hcv)]; linarith)
    have hcl := closure_mono hI; rw [closure_Ioo hcv.ne] at hcl
    have hm := mixed (hcl (left_mem_Icc.mpr hcv.le))
    refine ⟨-1,hm,Or.inr rfl,?_,?_⟩
    · filter_upwards [gt_mem_nhds hcv] with u hu hh; exact hI ⟨by linarith,hu⟩
    · filter_upwards [gt_mem_nhds hcv] with u hu hub
      rcases lt_trichotomy u c with h|rfl|h
      · linarith
      · exact (border_not_arc hm b hub).elim
      · exact (disjoint_left.mp (disj_arc s b) hub (hI ⟨h,hu⟩)).elim

/-- For a germ vanishing at zero the normalized slope is continuous through zero. -/
lemma signed_slope {f : ℝ → ℝ} {v : ℝ} (hf : HasDerivAt f v 0) (hz : f 0=0) :
    ∀ᶠ u in 𝓝 (0:ℝ), ∃ a : ℝ, f u = u*a ∧ (0<v → 0<a) ∧ (v<0 → a<0) := by
  have ht := continuousAt_dslope_same.mpr hf.differentiableAt
  have h₀ : dslope f 0 0 = v := (dslope_same ..).trans hf.deriv
  have hn : ∀ᶠ u in 𝓝 (0:ℝ), v<0 → dslope f 0 u < 0 := by
    by_cases h : v<0
    · exact (ht.eventually_lt continuousAt_const (h₀ ▸ h)).mono fun u hu _ => hu
    · exact .of_forall fun _ hu => (h hu).elim
  have hp : ∀ᶠ u in 𝓝 (0:ℝ), 0<v → 0 < dslope f 0 u := by
    by_cases h : 0<v
    · exact (continuousAt_const.eventually_lt ht (h₀ ▸ h)).mono fun u hu _ => hu
    · exact .of_forall fun _ hu => (h hu).elim
  filter_upwards [hp,hn] with u hp hn
  exact ⟨dslope f 0 u,by simpa [hz,smul_eq_mul] using (sub_smul_dslope f 0 u).symm,hp,hn⟩

/-- Abstract pinning step. The three marks at H,P,Q have negative, positive,
positive velocities. With one coordinate held at the endpoint, the other and
both tip phases enter the actual gap, while the marked H angle hits the open
exterior sign. This holds in *every* neighborhood of the coarse pose. -/
theorem pin {s : Pure} {b : Bool} {c e : ℝ} (hg : Gap s b c e) (f : Fin 3 → ℝ → ℝ)
    (v : Fin 3 → ℝ) (hz : ∀ i, f i 0=0) (hd : ∀ i, HasStrictDerivAt (f i) (v i) 0)
    (hH : v 0 < 0) (hP : 0 < v 1) (hQ : 0 < v 2) :
    ∃ᶠ u in 𝓝 (0:ℝ), c+f 0 u ∈ arc s b ∧ c+u ∈ arc s (!b) ∧
      c+f 1 u ∈ arc s (!b) ∧ c+f 2 u ∈ arc s (!b) := by
  let W (u : ℝ) := c+f 0 u
  have hW : HasStrictDerivAt W (v 0) 0 := (hd 0).const_add c
  have mapW : map W (𝓝 0) = 𝓝 c := by simpa [W,hz] using hW.map_nhds_eq hH.ne
  have freq : ∃ᶠ u in 𝓝 (0:ℝ), W u ∈ arc s b := by
    rw [← frequently_map,mapW]; exact mem_closure_iff_frequently.mp (border_closure hg.mixed b)
  have tend (i) : Tendsto (fun u => c+f i u) (𝓝 0) (𝓝 c) := by simpa [hz] using ((hd i).const_add c).hasDerivAt.continuousAt.tendsto
  have hh : Tendsto (fun u : ℝ => c+u) (𝓝 0) (𝓝 c) := by simpa using (show Continuous (fun u : ℝ => c+u) by fun_prop).tendsto (0:ℝ)
  apply freq.mp
  filter_upwards [(tend 0).eventually hg.outside,hh.eventually hg.inside,(tend 1).eventually hg.inside,
    (tend 2).eventually hg.inside,signed_slope (hd 0).hasDerivAt (hz 0),signed_slope (hd 1).hasDerivAt (hz 1),
    signed_slope (hd 2).hasDerivAt (hz 2)] with u he hi hp hq ⟨a,ha,_,ha'⟩ ⟨b',hb,hb',_⟩ ⟨d,hd',hd'',_⟩ hw
  have h := he hw; rw [add_sub_cancel_left,ha,← mul_assoc] at h
  have hneg := (neg_of_mul_pos_left h (ha' hH).le)
  refine ⟨hw,hi (by simpa),hp ?_,hq ?_⟩
  · simpa [hb,mul_assoc] using mul_neg_of_neg_of_pos hneg (hb' hP)
  · simpa [hd',mul_assoc] using mul_neg_of_neg_of_pos hneg (hd'' hQ)

end
end HNSel.Seam
