import Submission.HNSix.MatchTriple

namespace HNSix.Strata
open Set Filter Metric Complex HNSix.MatchGeom
open scoped Topology

/-- Every connected phase carrier fits within unit diameter. -/
theorem component_bound {F : Hue → Set ℂ} (hF : IsFiveCover F) {i : Hue} {S : Set ℂ}
    (hs : S ⊆ F i) (hc : IsPreconnected S) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ 1 := by
  by_contra! hxy
  have hx' : x ∈ closure (interior (F i)) := by rw [hF.1 i]; exact hs hx
  obtain ⟨p,hp,hpx,hpy⟩ := (mem_closure_iff_frequently.mp hx' |>.and_eventually (
    (show ∀ᶠ p in 𝓝 x, dist p x < 1 from (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)).and
    ((isOpen_lt continuous_const (show Continuous (fun p : ℂ => dist p y) by fun_prop)).mem_nhds hxy))).exists
  obtain ⟨z,hz,he⟩ := hc.intermediate_value hx hy (f := fun q => dist p q)
    (by fun_prop) (show (1:ℝ) ∈ Icc (dist p x) (dist p y) from ⟨hpx.le,hpy.le⟩)
  exact hF.2.2 i p hp z (hs hz) he

/-- If two closed labels have a transverse two-color target disk, their whole pair
contact in a neighborhood of its preimage is totally disconnected. -/
theorem weak_local_td {F : Hue → Set ℂ} (hF : IsFiveCover F) {x : ℂ} {a b : Hue}
    (hw : Weak F x a b) : ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧
      IsTotallyDisconnected (U ∩ (F a ∩ F b)) := by
  rcases hw with ⟨_,_,_,y,hy,ht⟩
  let n := y-x
  have hn : ‖n‖=1 := by simpa [n,dist_eq_norm] using hy
  have hn0 : n ≠ 0 := norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  have ht' : x+n ∈ only F {a,b} := by simpa [n,only] using ht
  obtain ⟨U,ho,hx,H⟩ := compare_of_only hF hn ht'
  refine ⟨U,ho,hx,?_⟩
  intro S hS hc u hu v hv
  have con {c d : ℂ} (hcS : c ∈ S) (hdS : d ∈ S) (hcd : dot n c < dot n d) : False := by
    obtain ⟨z,hz,hz'⟩ := hc.intermediate_value hcS hdS (continuous_dot n).continuousOn
      (show (dot n c + dot n d)/2 ∈ Icc (dot n c) (dot n d) from ⟨by linarith,by linarith⟩)
    let V := U ∩ (dot n ⁻¹' Ioo (dot n c) (dot n d))
    have vo : IsOpen V := ho.inter (isOpen_Ioo.preimage (continuous_dot n))
    have zv : z ∈ V := ⟨(hS hz).1, by change dot n z ∈ Ioo _ _; rw [hz']; exact ⟨by linarith,by linarith⟩⟩
    have zcl : z ∈ closure (interior (F a)) := by rw [hF.1 a]; exact (hS hz).2.1
    obtain ⟨p,hpa,hpV⟩ := ((mem_closure_iff_frequently.mp zcl).and_eventually (vo.mem_nhds zv)).exists
    obtain ⟨q,hq,heq⟩ := hc.intermediate_value hcS hdS (continuous_dot n).continuousOn
      (show dot n p ∈ Icc (dot n c) (dot n d) from ⟨hpV.2.1.le,hpV.2.2.le⟩)
    have he : p = q := H p hpV.1 q (hS hq).1 (interior_subset hpa) (hS hq).2.2 heq.symm
    obtain ⟨r,⟨hr,hr0⟩,hr'⟩ := ((tendsto_ray p (n*I)).eventually
      ((vo.inter isOpen_interior).mem_nhds ⟨hpV,hpa⟩) |>.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s:=Ioi (0:ℝ))) |>.exists
    have hrq : ray p (n*I) r = q := H _ hr.1 _ (hS hq).1 (interior_subset hr0) (hS hq).2.2
      (by rw [ray, dot_add, dot_smul, dot_perp, mul_zero, add_zero]; exact heq.symm)
    exact ray_ne (mul_ne_zero hn0 I_ne_zero) (ne_of_gt hr') (hrq.trans he.symm)
  rcases lt_trichotomy (dot n u) (dot n v) with h|h|h
  · exact (con hu hv h).elim
  · exact H u (hS hu).1 v (hS hv).1 (hS hu).2.1 (hS hv).2.2 h
  · exact (con hv hu h).elim

end HNSix.Strata
