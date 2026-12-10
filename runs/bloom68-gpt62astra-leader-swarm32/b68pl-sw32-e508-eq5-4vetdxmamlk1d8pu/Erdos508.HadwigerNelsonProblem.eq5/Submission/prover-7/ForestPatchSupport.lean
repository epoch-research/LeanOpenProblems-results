import Submission.ForestFill

namespace HN.ForestPatch
open Set Metric Filter SimpleGraph
open scoped Topology
open HN.ForestFill (Δ Carried)
noncomputable section
variable {V W X : Type*} [Fintype V] [Fintype W]

lemma map_tag {x : Δ V} {f : V → W} {w : W} (h : stdSimplex.map f x w ≠ 0) :
    ∃ v, f v = w ∧ x v ≠ 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ f (⇑x) w ≠ 0 at h
  rw [FunOnFinite.linearMap_apply_apply] at h
  by_contra! he
  apply h
  exact Finset.sum_eq_zero (fun i hi => he _ (Finset.mem_filter.mp hi).2)

lemma map_agrees_on_support {x : Δ V} {f g : V → W} (h : ∀ v, x v ≠ 0 → f v = g v) :
    stdSimplex.map f x = stdSimplex.map g x := by
  classical
  apply Subtype.ext
  funext w
  change FunOnFinite.linearMap ℝ ℝ f (⇑x) w = FunOnFinite.linearMap ℝ ℝ g (⇑x) w
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : x i = 0
  · simp [he]
  · rw [h _ he]

/-- Retract the ambient simplex to a one-skeletal map supported on a nonempty
prescribed face. It fixes clique-carried inputs already lying in the face. -/
theorem forest_face (S : Set V) (hs : S.Nonempty) (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ r : Δ V → Δ V, Continuous r ∧ (∀ x i, r x i ≠ 0 → i ∈ S) ∧
      (∀ x, ∃ a b : V, ∀ j, r x j ≠ 0 → j = a ∨ j = b) ∧
      ∀ x, (∀ i, x i ≠ 0 → i ∈ S) → Carried G x → r x = x := by
  classical
  let : Fintype S := Fintype.ofFinite _
  let : Nonempty S := hs.to_subtype
  let p : S := ⟨hs.choose,hs.choose_spec⟩
  let F (v : V) : S := if h : v ∈ S then ⟨v,h⟩ else p
  let C : Δ V → Δ S := stdSimplex.map F
  let I : Δ S → Δ V := stdSimplex.map Subtype.val
  obtain ⟨f,hf,htag,hfix⟩ := HN.ForestFill.forest_fill _ (hG.induce S)
  have hC : Continuous C := stdSimplex.continuous_map F
  have hI : Continuous I := stdSimplex.continuous_map _
  refine ⟨fun x => I (f (C x)), hI.comp (hf.comp hC),?_,?_,?_⟩
  · intro x i hi
    obtain ⟨a,h,-⟩ := map_tag (f:=Subtype.val) hi
    exact h ▸ a.property
  · intro x
    obtain ⟨a,b,hab⟩ := htag (C x)
    refine ⟨a.val,b.val,fun j hj => ?_⟩
    obtain ⟨k,hk,h'⟩ := map_tag (f:=Subtype.val) hj
    rcases hab _ h' with rfl | rfl <;> simp [← hk]
  · intro x hx hcar
    have H {v : V} (hv : x v ≠ 0) : (F v).val = v := by simp [F,hx _ hv]
    have h : Carried (G.induce S) (C x) := by
      intro i j hne hi hj
      obtain ⟨a,ha,haa⟩ := map_tag hi
      obtain ⟨b,hb,hbb⟩ := map_tag hj
      have hai : i.val = a := ha ▸ H haa
      have hbj : j.val = b := hb ▸ H hbb
      change G.Adj i.val j.val
      rw [hai,hbj]; exact hcar (fun e => hne (Subtype.ext (hai.trans (e.trans hbj.symm)))) haa hbb
    change I (f (C x)) = x
    rw [hfix _ h]
    change stdSimplex.map Subtype.val (stdSimplex.map F x) = x
    rw [stdSimplex.map_comp_apply, map_agrees_on_support (f:=Subtype.val ∘ F) (g:=id) (fun v hv => H hv),stdSimplex.map_id_apply]

variable [MetricSpace X]

/-- On a compact subset, every near-overlap of closed tags is included in a
true overlap some place on that same compact subset. -/
theorem uniform_cap {C : Set X} (hC : IsCompact C) (F : V → Set X) (hF : ∀ v, IsClosed (F v)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y ∈ C, ∃ w ∈ C, ∀ i, y ∈ thickening r (F i) → w ∈ F i := by
  classical
  have hBall (w : X) : ∃ s : ℝ, 0 < s ∧ ∀ i, ∀ z ∈ F i, dist w z < 2*s → w ∈ F i := by
    have hev (i : V) : ∀ᶠ z in 𝓝 w, z ∈ F i → w ∈ F i := by
      by_cases h : w ∈ F i
      · exact Eventually.of_forall (fun _ _ => h)
      · filter_upwards [(hF i).isOpen_compl.mem_nhds h] with z hz h'
        exact (hz h').elim
    obtain ⟨s,hs,hs'⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr hev)
    refine ⟨s/2,half_pos hs,fun i z hz hdist => hs' (y:=z) ?_ i hz⟩
    rw [_root_.dist_comm] at hdist
    exact lt_of_lt_of_le hdist (by linarith)
  choose r hr hrad using hBall
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover (fun w : C => ball w.val (r w.val)) (fun _ => isOpen_ball) (by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (hr y)⟩)
  have ha : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ w ∈ s, t < r w.val :=
    (Filter.eventually_all_finset _).mpr (fun w _ => (eventually_lt_nhds (hr w.val)).filter_mono nhdsWithin_le_nhds)
  filter_upwards [ha] with t ht
  intro y hy
  obtain ⟨w,hw,hyw⟩ := mem_iUnion₂.mp (hs hy)
  refine ⟨w.val,w.property,fun i hi => ?_⟩
  obtain ⟨z,hz,hyz⟩ := Metric.mem_thickening_iff.mp hi
  apply hrad w.val i z hz
  have hyw' : dist w.val y < r w.val := (_root_.dist_comm y w.val) ▸ Metric.mem_ball.mp hyw
  linarith [dist_triangle w.val y z,ht w hw]

/-- Initial global subordinate barycentric map over positive thickenings. -/
theorem approx_simplex [CompactSpace X] (F : V → Set X) (hcover : ∀ x, ∃ i, x ∈ F i)
    {r : ℝ} (hr : 0 < r) :
    ∃ g : X → Δ V, Continuous g ∧ ∀ y i, g y i ≠ 0 → y ∈ thickening r (F i) := by
  classical
  obtain ⟨a,ha⟩ := PartitionOfUnity.exists_isSubordinate (X:=X) (ι:=V) (s:=univ) isClosed_univ
    (fun i => thickening r (F i)) (fun _ => isOpen_thickening) (by
      intro x _
      obtain ⟨i,hi⟩ := hcover x
      exact mem_iUnion.mpr ⟨i,self_subset_thickening hr _ hi⟩)
  let g (x : X) : Δ V := ⟨fun i => a i x, fun i => a.nonneg _ _, by
    simpa only [finsum_eq_sum_of_fintype] using a.sum_eq_one (x:=x) (mem_univ _)⟩
  refine ⟨g,Continuous.subtype_mk (continuous_pi (fun i => (a i).continuous)) _,?_⟩
  intro y i hi
  exact ha _ (subset_closure hi)

end
end HN.ForestPatch
