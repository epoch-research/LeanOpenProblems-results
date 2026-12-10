import Submission.HN.ResearchDense4.AngularRays


namespace HN4.Chart
open Set Filter Metric Angular
open scoped Topology
noncomputable section
variable (C : Chart)

private lemma ray_core_list {i : Label} {x : Plane} (hx : x ∈ C.U i) : C.L x = {i} := by
  ext j; rw [Finset.mem_singleton,C.mem_L]
  refine ⟨fun h => ?_,fun e => e ▸ subset_closure hx⟩
  by_contra hn
  exact disjoint_left.mp ((C.disj i j (Ne.symm hn)).closure_right (C.opened i)) hx h

private lemma mixed_meet {K : Set Plane} {a c : Label} (hK : IsPreconnected K)
    (hL : ∀ x ∈ K, C.L x ⊆ {a,c}) (ha : (K ∩ C.F a).Nonempty) (hc : (K ∩ C.F c).Nonempty) :
    ∃ x ∈ K, C.L x = {a,c} := by
  have hcov : K ⊆ C.F a ∪ C.F c := by
    intro x hx; obtain ⟨i,hi⟩ := C.angular_list_nonempty x
    rcases Finset.mem_insert.mp (hL x hx hi) with rfl|h
    · exact Or.inl (C.mem_L.mp hi)
    · exact Or.inr (C.mem_L.mp (Finset.mem_singleton.mp h ▸ hi))
  obtain ⟨x,hx,hxa,hxc⟩ := isPreconnected_closed_iff.mp hK _ _ isClosed_closure isClosed_closure hcov ha hc
  exact ⟨x,hx,Finset.Subset.antisymm (hL _ hx) (by simp [Finset.insert_subset_iff,C.mem_L.mpr hxa,C.mem_L.mpr hxc])⟩

set_option maxHeartbeats 800000 in

theorem mixed_germ_of_rays {p : Plane} {u v : Circle} {a b c d : Label}
    (hc : C.L p={a,b} ∪ {c,d}) (hu : C.rimList p u ⊆ {a,b}) (hv : C.rimList p v ⊆ {c,d})
    (hac : a≠c) {σ τ : ℝ} (hσ : |σ|=1) (hτ : |τ|=1)
    (hw : C.OpenRay p (Complex.I*(u:ℂ)) σ c) (hz : C.OpenRay p (Complex.I*(v:ℂ)) τ a) :
    C.ExactDoubleGerm p a c := by
  refine ⟨hac,Metric.nhds_basis_ball.frequently_iff.mpr ?_⟩
  intro R hR
  obtain ⟨δ,hδ,sec₁⟩ := C.rim_pair_secant hu
  obtain ⟨ε,hε,sec₂⟩ := C.rim_pair_secant hv
  obtain ⟨η,hη,ray₁⟩ := hw
  obtain ⟨θ,hθ,ray₂⟩ := hz
  obtain ⟨D,hD,central⟩ := Metric.mem_nhds_iff.mp (C.angular_list_upper p)
  obtain ⟨r,hr,Hr⟩ := exists_between (lt_min hR (lt_min hD (lt_min hδ (lt_min hε (lt_min hη hθ)))))
  obtain ⟨rR,rD,rδ,rε,rη,rθ⟩ := (by simpa only [lt_min_iff] using Hr : r<R ∧ r<D ∧ r<δ ∧ r<ε ∧ r<η ∧ r<θ)
  let w := Complex.I*(u:ℂ)
  let z := Complex.I*(v:ℂ)
  let A (t : ℝ) := ((σ*t:ℝ):ℂ)*w
  let B (t : ℝ) := ((τ*t:ℝ):ℂ)*z
  let f (t : ℝ) := p+A (r-t)+B t
  have nw : ‖w‖=1 := by simp [w,Circle.norm_coe]
  have nz : ‖z‖=1 := by simp [z,Circle.norm_coe]
  have nA (t) (ht : 0 ≤ t) : ‖A t‖=t := by simp [A,Complex.norm_real,Real.norm_eq_abs,hσ,abs_of_nonneg ht,nw]
  have nB (t) (ht : 0 ≤ t) : ‖B t‖=t := by simp [B,Complex.norm_real,Real.norm_eq_abs,hτ,abs_of_nonneg ht,nz]
  have small (t) (ht : t ∈ Icc 0 r) : dist (f t) p ≤ r := by
    rw [Complex.dist_eq,show f t-p=A (r-t)+B t by dsimp only [f]; abel]
    calc ‖A (r-t)+B t‖ ≤ ‖A (r-t)‖+‖B t‖ := norm_add_le ..
         _ = r := by rw [nA _ (sub_nonneg.mpr ht.2),nB _ ht.1]; abel
  have fzero : f 0=p+A r := by simp [f,B]
  have fend : f r=p+B r := by simp [f,A]
  have fc : f 0 ∈ C.U c := fzero ▸ ray₁ r ⟨hr,rη⟩
  have fa : f r ∈ C.U a := fend ▸ ray₂ r ⟨hr,rθ⟩
  have two (t) (ht : t ∈ Icc 0 r) : C.L (f t) ⊆ {a,c} := by
    rcases ht.1.eq_or_lt with h|hpos
    · rw [← h,C.ray_core_list fc]; simp
    rcases ht.2.eq_or_lt with h|hlt
    · rw [h,C.ray_core_list fa]; simp
    have hrt := sub_pos.mpr hlt
    have ht₁ : |σ*(r-t)|=r-t := by rw [abs_mul,hσ,one_mul,abs_of_pos hrt]
    have ht₂ : |τ*t|=t := by rw [abs_mul,hτ,one_mul,abs_of_pos hpos]
    have hneq {s t : ℝ} (h : |s|=t) (hpos : 0<t) : s ≠ 0 := fun h' => by rw [h',abs_zero] at h; linarith
    have sb := (sec₁ (x := p+B t) (w := w) (t := σ*(r-t)) (by simpa only [Complex.dist_eq,add_sub_cancel_left,nB _ ht.1] using hlt.trans rδ)
      (ht₁.trans_lt (by linarith : r-t<δ)) (by simp [w,hδ]) nw (hneq ht₁ hrt)).1 (subset_closure (ray₂ t ⟨hpos,hlt.trans rθ⟩))
    have sd := (sec₂ (x := p+A (r-t)) (w := z) (t := τ*t) (by rw [Complex.dist_eq,add_sub_cancel_left,nA _ hrt.le]; linarith)
      (ht₂.trans_lt (hlt.trans rε)) (by simp [z,hε]) nz (hneq ht₂ hpos)).1 (subset_closure (ray₁ (r-t) ⟨hrt,by linarith⟩))
    change p+B t+A (r-t) ∉ C.F b at sb
    rw [add_right_comm p (B t) (A _)] at sb
    have H := central (show f t ∈ ball p D from (small t ht).trans_lt rD)
    intro i hi
    have H' : i ∈ ({a,b} ∪ {c,d} : Finset Label) := hc ▸ H hi
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at H' ⊢
    rcases H' with (rfl|rfl)|(rfl|rfl)
    · exact Or.inl rfl
    · exact (sb (C.mem_L.mp hi)).elim
    · exact Or.inr rfl
    · exact (sd (C.mem_L.mp hi)).elim
  let K := f '' Icc 0 r
  have conn : IsPreconnected K := isPreconnected_Icc.image f (by unfold f A B; fun_prop)
  obtain ⟨x,⟨t,ht,rfl⟩,hx⟩ := C.mixed_meet conn (fun x ⟨t,ht,h⟩ => h ▸ two t ht)
    ⟨f r,mem_image_of_mem f (right_mem_Icc.mpr hr.le),subset_closure fa⟩
    ⟨f 0,mem_image_of_mem f (left_mem_Icc.mpr hr.le),subset_closure fc⟩
  exact ⟨_,(small _ ht).trans_lt rR,hx⟩
end
end HN4.Chart
