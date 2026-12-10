import Submission.HN.ResearchDense4.AngularCases
import Submission.HN.ResearchDense4.AngularTriple


namespace HN4.Angular
open Set Filter Metric
open scoped Topology


theorem unit_fan {w : Plane} (hw : ‖w‖=1) {δ : ℝ} (hδ : 0<δ) :
    ∃ K : Set Plane, IsPreconnected K ∧ (∀ k ∈ K, ‖k‖=1 ∧ dist k w < δ) ∧
      w ∈ K ∧ ∃ k ∈ K, planeCross w k ≠ 0 := by
  have hd : dist w 0=1 := by simpa using hw
  have h := exists_preconnected_circle_germ (p := 0) (x := w) (norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero))
    (inter_mem (s := sphere 0 (dist w 0)) self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w (lt_min hδ zero_lt_one))))
  obtain ⟨K,hK,hsub,hwK,k,hk,hne⟩ := h
  have prop (y) (hy : y ∈ K) : ‖y‖=1 ∧ dist y w < min δ 1 := by
    obtain ⟨hy₁,hy₂⟩ := hsub hy
    exact ⟨by simpa [hd] using hy₁,hy₂⟩
  refine ⟨K,hK,(fun y hy => ⟨(prop y hy).1,lt_of_lt_of_le (prop y hy).2 (min_le_left ..)⟩),hwK,k,hk,?_⟩
  have htr := unit_triangle_transverse (x := 0) (a := w) (b := k) (by simpa using hw)
    (by simpa using (prop k hk).1) hne (by rw [dist_comm]; have := (prop k hk).2.trans_le (min_le_right ..); linarith)
  intro hc; apply htr
  rw [Complex.div_im,← sub_div]
  suffices he : (0-w).im*(k-w).re - (0-w).re*(k-w).im = 0 by rw [he,zero_div]
  simp only [zero_sub,Complex.neg_im,Complex.neg_re,Complex.sub_re,Complex.sub_im]
  unfold planeCross at hc; linear_combination hc
end HN4.Angular

namespace HN4.Chart
open Set Filter Metric Angular
open scoped Topology
noncomputable section
variable (C : Chart)


def OpenRay (p w : Plane) (σ : ℝ) (i : Label) := ∃ ρ > (0:ℝ), ∀ t ∈ Ioo 0 ρ, p+((σ*t:ℝ):ℂ)*w ∈ C.U i

private lemma near_translate_subset {p v : Plane} {D : Finset Label} (h : C.L (p+v) ⊆ D) :
    ∀ᶠ x in 𝓝 p, C.L (x+v) ⊆ D := by
  have ht : Tendsto (fun x : Plane => x+v) (𝓝 p) (𝓝 (p+v)) := (continuous_id.add continuous_const).continuousAt
  have H := ht.eventually (p := fun z => C.L z ⊆ C.L (p+v)) (C.angular_list_upper (p+v))
  exact H.mono fun _ hx _ hi => h (hx hi)

set_option maxHeartbeats 800000 in

theorem complementary_open_rays {p : Plane} {u v : Circle} {a b c d : Label}
    (hc : C.L p={a,b} ∪ {c,d}) (hu : C.rimList p u ⊆ {a,b})
    (hv : C.rimList p v ⊆ {c,d}) (all : C.AllContact p) :
    ∀ i ∈ ({c,d}:Finset Label), ∃ σ : ℝ, |σ|=1 ∧ C.OpenRay p (Complex.I*(u:ℂ)) σ i := by
  have cp (i) (hi : i ∈ ({a,b} ∪ {c,d} : Finset Label)) : i ∈ C.L p := hc ▸ hi
  let w := Complex.I*(u:ℂ)
  have hw : ‖w‖=1 := by simp [w,Circle.norm_coe]
  obtain ⟨δ,hδ,hex⟩ := C.rim_pair_excludes_double_cone hu (C.mem_L.mp (cp a (by simp))) (C.mem_L.mp (cp b (by simp)))
  obtain ⟨K,hK,hdir,hwK,k,hkK,hcross⟩ := unit_fan hw hδ
  have near := (C.angular_list_upper p).and (C.near_translate_subset (p := p) (v := (v:ℂ)) hv)
  obtain ⟨ε,hε,hnear⟩ := Metric.mem_nhds_iff.mp near
  let ρ := min ε δ
  have hρ : 0<ρ := lt_min hε hδ
  let f (σ : ℝ) (e : ℝ × Plane) := p+((σ*e.1:ℝ):ℂ)*e.2
  let F (σ : ℝ) := f σ '' (Ioo 0 ρ ×ˢ K)
  have monoFan (σ : ℝ) (hσ : |σ|=1) : F σ ⊆ C.U c ∨ F σ ⊆ C.U d := by
    have link {x} (hx : x ∈ F σ) : C.L x ⊆ {c,d} ∧ C.L (x+(v:ℂ)) ⊆ {c,d} := by
      obtain ⟨⟨t,y⟩,⟨⟨ht0,htρ⟩,hy⟩,rfl⟩ := hx
      have Habs : |σ*t|=t := by rw [abs_mul,hσ,one_mul,abs_of_pos ht0]
      have hn : dist (f σ (t,y)) p=t := by
        simp only [f,Complex.dist_eq,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,(hdir y hy).1,mul_one]
        rw [hσ,one_mul,abs_of_pos ht0]
      obtain ⟨hS,hV⟩ := hnear (a := f σ (t,y)) (by rw [Metric.mem_ball,hn]; exact htρ.trans_le (min_le_left ..))
      have htne : σ*t ≠ 0 := fun h => by rw [h,abs_zero] at Habs; linarith
      obtain ⟨hna,hnb⟩ := hex (f σ (t,y)) ⟨σ*t,y,htne,Habs.trans_lt (htρ.trans_le (min_le_right ..)),(hdir y hy).1,(hdir y hy).2,rfl⟩
      refine ⟨?_,hV⟩
      intro i hi
      rcases Finset.mem_union.mp (hc ▸ hS hi : i ∈ {a,b} ∪ {c,d}) with h | h
      · rcases Finset.mem_insert.mp h with rfl | h
        · exact (hna (C.mem_L.mp hi)).elim
        · exact (hnb (C.mem_L.mp (Finset.mem_singleton.mp h ▸ hi))).elim
      · exact h
    have hconnected : IsPreconnected (F σ) :=
      (isPreconnected_Ioo.prod hK).image (f σ) (by unfold f; fun_prop)
    exact C.preconnected_monochrome_of_transport hconnected (fun _ hx => (link hx).1)
      (fun x hx => ⟨x+↑v,by simp [dist_comm x,Circle.norm_coe],(link hx).2⟩)
  have differ (i) (hi : i ∈ C.L p) (hplus : F 1 ⊆ C.U i) (hminus : F (-1) ⊆ C.U i) : False := by
    have line (y) (hy : y ∈ K) : ∀ᶠ t : ℝ in 𝓝 0, p+(t:ℂ)*y ∈ C.F i := by
      have hn : ∀ᶠ t : ℝ in 𝓝 0, |t|<ρ := (isOpen_lt continuous_id.abs continuous_const).mem_nhds (by simpa using hρ)
      filter_upwards [hn] with t ht
      rcases lt_trichotomy t 0 with h | rfl | h
      · have hn' : -t ∈ Ioo 0 ρ := ⟨neg_pos.mpr h,by rwa [abs_of_neg h] at ht⟩
        have H := hminus (mem_image_of_mem (f (-1)) (show (-t,y) ∈ Ioo 0 ρ ×ˢ K from ⟨hn',hy⟩))
        exact subset_closure (by simpa [f] using H)
      · simpa using C.mem_L.mp hi
      · have hp' : t ∈ Ioo 0 ρ := ⟨h,by rwa [abs_of_pos h] at ht⟩
        have H := hplus (mem_image_of_mem (f 1) (show (t,y) ∈ Ioo 0 ρ ×ˢ K from ⟨hp',hy⟩))
        exact subset_closure (by simpa [f] using H)
    obtain ⟨z,hz⟩ := all i hi
    have hd : dist (p+↑z) p=1 := by simp [Circle.norm_coe]
    have nz : p-(p+(z:ℂ)) ≠ 0 := by simp
    rcases not_orthogonal_to_both hcross nz with h | h
    · exact C.not_mem_support_of_crossing_line (line w hwK) hd h (C.mem_L.mp hz)
    · exact C.not_mem_support_of_crossing_line (line k hkK) hd h (C.mem_L.mp hz)
  have ray (σ i) (hσ : F σ ⊆ C.U i) : C.OpenRay p w σ i :=
    ⟨ρ,hρ,fun t ht => hσ (mem_image_of_mem (f σ) (show (t,w) ∈ Ioo 0 ρ ×ˢ K from ⟨ht,hwK⟩))⟩
  intro i hi
  rcases monoFan 1 (by norm_num) with P|P <;> rcases monoFan (-1) (by norm_num) with N|N
  · exact (differ c (cp c (by simp)) P N).elim
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨1,by norm_num,ray _ _ P⟩
    · exact ⟨-1,by norm_num,Finset.mem_singleton.mp hi ▸ ray _ _ N⟩
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨-1,by norm_num,ray _ _ N⟩
    · exact ⟨1,by norm_num,Finset.mem_singleton.mp hi ▸ ray _ _ P⟩
  · exact (differ d (cp d (by simp)) P N).elim
end
end HN4.Chart
