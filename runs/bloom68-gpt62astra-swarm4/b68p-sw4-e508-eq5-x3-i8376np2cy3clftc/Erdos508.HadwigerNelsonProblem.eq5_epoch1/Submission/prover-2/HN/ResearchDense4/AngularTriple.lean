import Submission.HN.ResearchDense4.AngularTrace


namespace HN4.Chart
open Set Filter Angular Metric
open scoped Topology
noncomputable section
variable (C : Chart)

lemma rim_witness {p z : Plane} (h : dist z p = 1) : ∃ v : Circle, p+(v:ℂ)=z := by
  refine ⟨⟨z-p,mem_sphere_zero_iff_norm.mpr (by simpa only [Complex.dist_eq] using h)⟩,?_⟩
  change p+(z-p)=z; abel

lemma cover_of_adequate {p : Plane} {a b : Label} (h : C.RimAdequate p) (hs : (C.L p)ᶜ = {a,b}) :
    C.OutsideCover p a b := by
  intro u
  obtain ⟨i,hi,hn⟩ := h u
  have H : i ∈ (C.L p)ᶜ := Finset.mem_compl.mpr hn
  simp only [hs,Finset.mem_insert,Finset.mem_singleton] at H
  rcases H with rfl | rfl <;> tauto


theorem forced_outside_arcs {p : Plane} {u : Circle} {a b : Label} (H : C.OutsideCover p a b)
    (hb : b ∉ C.rimList p u) :
    C.F b ∈ 𝓝[sphere p 1] (p+↑(rot*u)) ∧ C.F b ∈ 𝓝[sphere p 1] (p+↑(rot⁻¹*u)) := by
  let T := C.rimTrace H
  have hc : Continuous (fun v : Circle => p+(v:ℂ)) := continuous_const.add continuous_subtype_val
  have hneg : p+↑u ∉ C.F b := fun h => hb (C.mem_L.mpr h)
  have hn : ∀ᶠ v in 𝓝 u, v ∉ T.s true := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds (x := u) (isClosed_closure.isOpen_compl.mem_nhds hneg)] with v hv ht
    exact hv (C.mem_L.mp (C.cl_rimTrace_supported H true (subset_closure ht)))
  have h₁ := T.forced_next (b := false) hn
  have h₂ := T.reverse.forced_next (b := false) hn
  rw [← map_rim_nhds, ← map_rim_nhds, Filter.mem_map, Filter.mem_map]
  constructor
  · exact mem_of_superset h₁ (fun v hv => C.mem_L.mp (C.cl_rimTrace_supported H true hv))
  · exact mem_of_superset h₂ (fun v hv => C.mem_L.mp (C.cl_rimTrace_supported H true hv))

private lemma skip_distance (p : Plane) (u : Circle) :
    dist (p+↑(rot⁻¹*u)) (p+↑(rot*u)) = Real.sqrt 3 := by
  let v := rot⁻¹*u
  have hv : u = rot*v := by simp [v]
  change dist (p+↑v) (p+↑(rot*u)) = _
  rw [hv,dist_comm,Complex.dist_eq,Circle.coe_mul,Circle.coe_mul,
    show p+↑rot*(↑rot*↑v)-(p+↑v)=((rot:ℂ)-1)*(1+↑rot)*(v:ℂ) by ring,
    norm_mul,norm_mul,norm_rot_sub,norm_rot_add,Circle.norm_coe,one_mul,mul_one]


theorem switched_triple {p : Plane} {u : Circle} {a b : Label} (hab : a ≠ b)
    (hs : (C.L p)ᶜ = {a,b}) (cap : (C.rimList p u).card ≤ 3)
    (h₀ : a ∈ C.rimList p u ∧ b ∈ C.rimList p u)
    (hPrev : a ∈ C.rimList p (rot⁻¹*u) ∧ b ∈ C.rimList p (rot⁻¹*u))
    (hNext : a ∈ C.rimList p (rot*u) ∧ b ∈ C.rimList p (rot*u)) :
    ∃ s ∈ C.L p, C.rimList p u = {a,b,s} ∧ C.RimAdequate (p+↑u) := by
  have hm : dist (p+↑u) (p+↑(rot⁻¹*u)) = 1 := by
    simpa only [mul_inv_cancel_left,dist_comm (p+↑u)] using adjacent_distance p (rot⁻¹*u)
  have hd := skip_distance p u
  have hne : p+↑(rot⁻¹*u) ≠ p+↑(rot*u) := dist_ne_zero.mp (hd.trans_ne (by positivity))
  have hlt : dist (p+↑(rot⁻¹*u)) (p+↑(rot*u)) < 2 := by
    rw [hd]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  obtain ⟨s,hsm,hsab⟩ := Finset.not_subset.mp
    (C.not_pair_of_unit_incidence (C.mem_L.mp hPrev.1) (C.mem_L.mp hNext.2) hm (adjacent_distance p u) hne hlt)
  have hsc : s ∈ C.L p := by simpa only [← hs, Finset.mem_compl, not_not] using hsab
  have hcard : ({a,b,s} : Finset Label).card = 3 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hsab
    simp [hab,Ne.symm hsab.1,Ne.symm hsab.2]
  have he : C.rimList p u = {a,b,s} := Eq.symm <| Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff,h₀.1,h₀.2,hsm]) (hcard ▸ cap)
  refine ⟨s,hsc,he,C.adequate_of_contact_triple (by change (C.rimList p u).card=3; rw [he,hcard]) ?_⟩
  intro i hi
  change i ∈ C.rimList p u at hi
  simp only [he,Finset.mem_insert,Finset.mem_singleton] at hi
  obtain ⟨v,hv⟩ := rim_witness ((dist_comm ..).trans hm)
  obtain ⟨w,hw⟩ := rim_witness (p := p+↑u) (z := p) (by simp [dist_comm p,Circle.norm_coe])
  rcases hi with rfl | rfl | rfl
  · exact ⟨v,show _ ∈ C.L (_+↑v) by rw [hv]; exact hPrev.1⟩
  · exact ⟨v,show _ ∈ C.L (_+↑v) by rw [hv]; exact hPrev.2⟩
  · exact ⟨w,show _ ∈ C.L (_+↑w) by rw [hw]; exact hsc⟩


theorem safe_of_switched_neighbors {p : Plane} (u : Circle) {s t r : Label}
    (H : C.OutsideCover (p+↑u) t r) (H' : C.OutsideCover (p+↑(rot*u)) s r)
    (h₀ : r ∉ C.L (p+↑u)) (h₁ : r ∉ C.L (p+↑(rot*u))) {z : Plane} (hz : dist p z=1) : z ∉ C.F r := by
  let q := p+(u:ℂ)
  let q' := p+((rot*u:Circle):ℂ)
  let v := rot^2*u
  have hq : q+(v:ℂ)=q' := by change p+↑u+(rot:ℂ)^2*↑u=p+↑rot*↑u; rw [rot_sq]; ring
  have hq' : q'+((-v:Circle):ℂ)=q := by rw [Circle.coe_neg,← hq]; abel
  have hv₀ : rot*v = -u := by change rot*(rot^2*u) = -u; rw [← mul_assoc,← pow_succ',rot_cube,neg_one_mul]
  have hv₁ : rot⁻¹*(-v) = -(rot*u) := by change rot⁻¹*(-(rot^2*u))=_; rw [mul_neg,pow_two,mul_assoc,inv_mul_cancel_left]
  have hm : q+((rot*v:Circle):ℂ)=p := by rw [hv₀,Circle.coe_neg]; change p+↑u+ -↑u=p; abel
  have hm' : q'+((rot⁻¹*(-v):Circle):ℂ)=p := by rw [hv₁,Circle.coe_neg]; dsimp only [q']; abel
  have hN₀ : r ∉ C.rimList q v := by change r ∉ C.L (q+↑v); rw [hq]; exact h₁
  have hN₁ : r ∉ C.rimList q' (-v) := by change r ∉ C.L (q'+↑(-v)); rw [hq']; exact h₀
  have H₀ := (C.forced_outside_arcs H hN₀).1
  have H₁ := (C.forced_outside_arcs H' hN₁).2
  rw [hm] at H₀; rw [hm'] at H₁
  have d₀ : dist p q = 1 := by simp [q,dist_comm p,Circle.norm_coe]
  have d₁ : dist p q' = 1 := by simp [q',dist_comm p,Circle.norm_coe]
  have tr : planeCross (p-q) (p-q') ≠ 0 := by
    rw [show p-q = -(u:ℂ) by dsimp only [q]; abel,show p-q' = -((rot*u:Circle):ℂ) by dsimp only [q']; abel]
    simpa only [planeCross,Complex.neg_re,Complex.neg_im,neg_mul_neg] using adjacent_cross u
  apply C.safe_of_two_transverse_arcs (p := q) (q := q') (x := p) _ _ tr hz
  · rw [d₀]; exact H₀
  · rw [d₁]; exact H₁


theorem triple_has_safe_name (cap : ∀ x, (C.L x).card ≤ 3) {p : Plane} (hp : (C.L p).card = 3) :
    ∃ r ∈ C.L p, ∀ z ∈ sphere p 1, z ∉ C.F r := by
  by_contra! bad
  have every : C.AllContact p := by
    intro i hi; obtain ⟨z,hz,hm⟩ := bad i hi
    obtain ⟨u,rfl⟩ := rim_witness (mem_sphere.mp hz)
    exact ⟨u,C.mem_L.mpr hm⟩
  have hc : (C.L p)ᶜ.card = 2 := by simp [Finset.card_compl,hp]
  obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp hc
  obtain ⟨u,hu⟩ := C.sixfold_outside_switch (C.cover_of_adequate (C.adequate_of_contact_triple hp every) hs)
  have h₀ := hu 0; have h₁ := hu 1; simp only [step_zero,step_one] at h₀ h₁
  have h₅ := hu 5
  have h5 : step 5 u = rot⁻¹*u := by
    change rot^5*u = _; congr 1
    apply mul_left_cancel (a := rot); rw [← pow_succ',rot_six,mul_inv_cancel]
  rw [h5] at h₅
  have h₂ := hu (1+1)
  rw [step_act,step_one,step_one] at h₂
  obtain ⟨s,hsT,hs₀,hA₀⟩ := C.switched_triple hab hs (cap _) h₀ h₅ h₁
  obtain ⟨t,htT,ht₁,hA₁⟩ := C.switched_triple hab hs (cap _) h₁ (by simpa using h₀) h₂
  let q := p+(u:ℂ)
  let q' := p+((rot*u:Circle):ℂ)
  change C.L q = _ at hs₀
  change C.L q' = _ at ht₁
  have hdist : dist q q' = 1 := adjacent_distance p u
  obtain ⟨v,hv⟩ := rim_witness ((dist_comm ..).trans hdist)
  obtain ⟨i,hi,hni⟩ := hA₀ v
  change i ∈ C.L (q+↑v) at hi
  rw [hv,ht₁] at hi
  change i ∉ C.L q at hni
  rw [hs₀] at hni
  have hst : s ≠ t := by rintro rfl; exact hni hi
  have hp2 : ({s,t} : Finset Label) ⊆ C.L p := by simp [Finset.insert_subset_iff,hsT,htT]
  have hrem : (C.L p \ {s,t}).card = 1 := by rw [Finset.card_sdiff_of_subset hp2,hp,Finset.card_pair hst]
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hrem
  have hrmem : r ∈ C.L p \ {s,t} := by simp [hr]
  have hrT := (Finset.mem_sdiff.mp hrmem).1
  have hn := (Finset.mem_sdiff.mp hrmem).2
  have hT := (Finset.union_sdiff_of_subset hp2).symm
  rw [hr] at hT
  have hT' : C.L p = {s,t,r} := by simpa using hT
  have partition (i : Label) : i ≠ s ∧ i ≠ t ∧ i ≠ r ↔ i = a ∨ i = b := by
    have HH := Finset.ext_iff.mp hs i
    simp only [hT',Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or] at HH
    tauto
  have aux (i : Label) : ¬ (i=a ∨ i=b) ↔ i=s ∨ i=t ∨ i=r := by have := partition i; tauto
  have ha : a ≠ r := ((partition a).mpr (Or.inl rfl)).2.2
  have hb : b ≠ r := ((partition b).mpr (Or.inr rfl)).2.2
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  have sAB := not_or.mp ((aux s).mpr (Or.inl rfl))
  have tAB := not_or.mp ((aux t).mpr (Or.inr (Or.inl rfl)))
  have rAB := not_or.mp ((aux r).mpr (Or.inr (Or.inr rfl)))
  have outs₀ : (C.L q)ᶜ={t,r} := by
    ext i; simp only [hs₀,Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or]
    constructor
    · rintro ⟨ia,ib,ih⟩; exact ((aux i).mp (not_or.mpr ⟨ia,ib⟩)).resolve_left ih
    · rintro (rfl | rfl)
      · exact ⟨tAB.1,tAB.2,hst.symm⟩
      · exact ⟨rAB.1,rAB.2,hn.1⟩
  have outs₁ : (C.L q')ᶜ={s,r} := by
    ext i; simp only [ht₁,Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or]
    constructor
    · rintro ⟨ia,ib,ih⟩
      rcases (aux i).mp (not_or.mpr ⟨ia,ib⟩) with h | h | h
      · exact Or.inl h
      · exact (ih h).elim
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨sAB.1,sAB.2,hst⟩
      · exact ⟨rAB.1,rAB.2,hn.2⟩
  obtain ⟨z,hz,hmz⟩ := bad r hrT
  exact C.safe_of_switched_neighbors u (C.cover_of_adequate hA₀ outs₀) (C.cover_of_adequate hA₁ outs₁)
    (Finset.mem_compl.mp (by rw [outs₀]; simp)) (Finset.mem_compl.mp (by rw [outs₁]; simp))
    ((dist_comm ..).trans (mem_sphere.mp hz)) hmz
end
end HN4.Chart
