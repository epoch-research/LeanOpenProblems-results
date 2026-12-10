import Submission.HN.ResearchDense4.AngularFamily


namespace HN4.Angular
open Set Filter
open scoped Topology

lemma dense_nonparallel {w : Plane} (hw : w ≠ 0) : Dense {u : Circle | planeCross (u:ℂ) w ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro O hO ⟨x,hx⟩
  have ind : Topology.IsEmbedding ((↑) : Circle → ℂ) := Topology.IsEmbedding.subtypeVal
  obtain ⟨N,hN,hpre⟩ := ind.isInducing.isOpen_iff.mp hO
  have xN : (x:ℂ) ∈ N := by change x ∈ ((↑) : Circle → ℂ) ⁻¹' N; rw [hpre]; exact hx
  obtain ⟨v,hv,hn,hnp⟩ := exists_nearby_unit_nonparallel (Circle.norm_coe x) (hN.mem_nhds xN)
  rcases nonparallel_at_least_one hnp hw with H | H
  · exact ⟨x,hx,H⟩
  · exact ⟨⟨v,mem_sphere_zero_iff_norm.mpr hn⟩,hpre ▸ hv,H⟩


theorem closed_sum_extension {p : Plane} {F : Set Plane} (hF : IsClosed F) {P Q : Set Circle}
    (hP : IsOpen P) (h : ∀ u ∈ P, ∀ v ∈ Q, planeCross (u:ℂ) (v:ℂ) ≠ 0 → p+↑u+↑v ∈ F) :
    ∀ u ∈ closure P, ∀ v ∈ closure Q, p+↑u+↑v ∈ F := by
  have left (v : Circle) (hv : v ∈ Q) : closure P ⊆ (fun u : Circle => p+(u:ℂ)+(v:ℂ)) ⁻¹' F := by
    have hc : Continuous (fun u : Circle => p+(u:ℂ)+(v:ℂ)) := (continuous_const.add continuous_subtype_val).add continuous_const
    apply closure_minimal _ (hF.preimage hc)
    apply ((dense_nonparallel v.coe_ne_zero).open_subset_closure_inter hP).trans
    exact closure_minimal (fun u hu => h u hu.1 v hv hu.2) (hF.preimage hc)
  intro u hu v hv
  have hc : Continuous (fun v : Circle => p+(u:ℂ)+(v:ℂ)) := continuous_const.add continuous_subtype_val
  exact closure_minimal (t := (fun v : Circle => p+↑u+↑v) ⁻¹' F) (fun w hw => left w hw hu) (hF.preimage hc) hv
end HN4.Angular

namespace HN4.Chart
open Set Filter Angular Metric
open scoped Topology
noncomputable section
variable (C : Chart)


theorem no_chord_of_closed_sums {p : Plane} {P Q : Set Circle} (hP : IsOpen P) (hNe : P.Nonempty)
    {o : Label} (hs : ∀ u ∈ P, ∀ v ∈ Q, p+↑u+↑v ∈ C.F o)
    {v w : Circle} (hv : v ∈ Q) (hw : w ∈ Q) : dist (v:ℂ) (w:ℂ) ≠ 1 := by
  intro h1
  have hnorm : ‖(w:ℂ)-(v:ℂ)‖=1 := by simpa only [← Complex.dist_eq,dist_comm] using h1
  obtain ⟨u,hu,hcross⟩ := (dense_nonparallel (norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero))).inter_open_nonempty P hP hNe
  have harc : C.F o ∈ 𝓝[sphere (p+↑v) ‖(u:ℂ)‖] (p+↑v+↑u) := by
    rw [Circle.norm_coe,← map_rim_nhds,Filter.mem_map]
    apply mem_of_superset (hP.mem_nhds hu)
    intro t ht; simpa only [mem_preimage,add_right_comm p (v:ℂ)] using hs t ht v hv
  have H := C.sum_excludes_arc harc hnorm hcross
  apply H
  rw [show p+↑v+↑u+((w:ℂ)-↑v)=p+↑u+↑w by abel]
  exact hs u hu w hw


theorem complementary_gaps {p : Plane} (hp : (C.L p).card=4) {d f : Finset Label}
    (hd : d ∈ C.centralFamily p) (hf : f ∈ C.centralFamily p) (hdf : Disjoint d f) :
    (∀ g, g=d ∨ g=f → ∀ x ∈ closure (C.pairLocus p g), ∀ y ∈ closure (C.pairLocus p g), dist (x:ℂ) (y:ℂ) ≠ 1) ∧
    (∀ x ∈ closure (C.pairLocus p d), -x ∉ closure (C.pairLocus p f)) := by
  have hc := Finset.card_union_of_disjoint hdf
  rw [C.central_card hd,C.central_card hf] at hc
  have hall : d ∪ f = C.L p := Finset.eq_of_subset_of_card_le (Finset.union_subset hd.1 hf.1) (by omega)
  obtain ⟨o,ho⟩ := Finset.card_eq_one.mp (show (C.L p)ᶜ.card=1 by simp [Finset.card_compl,hp])
  have openL (g) : IsOpen (C.pairLocus p g) := open_regular_pred (C.rimList p) (·=g)
  have nP : (C.pairLocus p d).Nonempty := by obtain ⟨x,hx⟩ := hd.2; exact ⟨x,hx⟩
  have nQ : (C.pairLocus p f).Nonempty := by obtain ⟨x,hx⟩ := hf.2; exact ⟨x,hx⟩
  have sums : ∀ u ∈ closure (C.pairLocus p d), ∀ v ∈ closure (C.pairLocus p f), p+↑u+↑v ∈ C.F o := by
    apply closed_sum_extension isClosed_closure (openL _)
    intro u hu v hv hnon
    have hdis := C.sum_disjoint_parent_lists (Circle.norm_coe u) (Circle.norm_coe v) hnon
      (fun _ => C.rim_arc hu.1) (fun _ => C.rim_arc hv.1)
    change Disjoint (C.rimList p u ∪ C.rimList p v) _ at hdis
    rw [hu.2,hv.2,hall] at hdis
    have hsub := Finset.subset_compl_iff_disjoint_left.mpr hdis
    rw [ho] at hsub
    obtain ⟨i,hi⟩ := C.angular_list_nonempty (p+↑u+↑v)
    exact C.mem_L.mp (Finset.mem_singleton.mp (hsub hi) ▸ hi)
  constructor
  · rintro g (rfl | rfl) x hx y hy
    · exact C.no_chord_of_closed_sums (p := p) (o := o) (openL _) nQ (fun v hv u hu => by
        simpa only [add_right_comm p (v:ℂ)] using sums u hu v (subset_closure hv)) hx hy
    · exact C.no_chord_of_closed_sums (p := p) (o := o) (openL _) nP (fun u hu => sums u (subset_closure hu)) hx hy
  · intro x hx hneg
    have H := sums x hx (-x) hneg
    simp only [Circle.coe_neg,add_neg_cancel_right] at H
    exact (Finset.mem_compl.mp (by rw [ho]; simp : o ∈ (C.L p)ᶜ)) (C.mem_L.mpr H)


theorem no_complementary_only {p : Plane} (hp : (C.L p).card=4) {d f : Finset Label}
    (hd : d ∈ C.centralFamily p) (hf : f ∈ C.centralFamily p) (hdf : Disjoint d f)
    (only : ∀ g ∈ C.centralFamily p, g=d ∨ g=f) : False :=
  let H := C.complementary_gaps hp hd hf hdf
  C.not_complementary_fourfold hp d f only H.1 H.2
end
end HN4.Chart
