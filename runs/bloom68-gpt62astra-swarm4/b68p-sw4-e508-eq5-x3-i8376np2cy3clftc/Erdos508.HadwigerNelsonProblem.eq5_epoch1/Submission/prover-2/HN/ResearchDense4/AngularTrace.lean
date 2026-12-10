import Submission.HN.ResearchDense4.AngularBinary


namespace HN4.Chart
open Set Filter Angular Metric
open scoped Topology
noncomputable section
variable (C : Chart)


theorem angular_list_upper (p : Plane) : ∀ᶠ z in 𝓝 p, C.L z ⊆ C.L p := by
  have H (i : Label) : ∀ᶠ z in 𝓝 p, i ∈ C.L z → i ∈ C.L p := by
    by_cases h : i ∈ C.L p
    · exact Eventually.of_forall fun _ _ => h
    · have hi : p ∉ C.F i := fun k => h (C.mem_L.mpr k)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hi] with z hz hi'
      exact False.elim (hz (C.mem_L.mp hi'))
  exact (eventually_all.mpr H).mono fun _ hz _ hi => hz _ hi

theorem angular_list_nonempty (p : Plane) : (C.L p).Nonempty := by
  have h := C.dense p; rw [closure_iUnion_of_finite] at h; obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact ⟨i,C.mem_L.mpr hi⟩


def AllContact (p : Plane) := ∀ i ∈ C.L p, ∃ u : Circle, i ∈ C.rimList p u

def RimAdequate (p : Plane) := ∀ u : Circle, ∃ i ∈ C.rimList p u, i ∉ C.L p


theorem adequate_of_contact_triple {p : Plane} (hp : (C.L p).card = 3) (H : C.AllContact p) : C.RimAdequate p := by
  intro u
  by_contra! h
  have hc : Continuous (fun v : Circle => p+(v:ℂ)) := continuous_const.add continuous_subtype_val
  have ht : Tendsto (fun v : Circle => p+(v:ℂ)) (𝓝 u) (𝓝 (p+(u:ℂ))) := hc.continuousAt
  have hup := ht.eventually (p := fun z => C.L z ⊆ C.L (p+(u:ℂ))) (C.angular_list_upper (p+(u:ℂ)))
  obtain ⟨v,hv,hv'⟩ := (C.rim_regular_open_dense p).2.inter_nhds_nonempty hup
  have hsub : C.rimList p v ⊆ C.L p := fun _ hi => h _ (hv' hi)
  obtain ⟨d,hd,hd',hd₂⟩ := Finset.exists_subsuperset_card_eq hsub (C.rim_card_le_two hv) (by omega)
  have hs : ((C.L p) \ d).card = 1 := by rw [Finset.card_sdiff_of_subset hd',hp,hd₂]
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hs
  have hr' : r ∈ C.L p \ d := by simp [hr]
  obtain ⟨a,b,hab,hpair⟩ := Finset.card_eq_two.mp hd₂
  have he := (Finset.union_sdiff_of_subset hd').symm
  rw [hr,hpair] at he
  have he' : C.L p = {a,b,r} := by simpa using he
  obtain ⟨w,hw⟩ := H r (Finset.mem_sdiff.mp hr').1
  exact C.safe_third_of_internal_pair (Circle.norm_coe v) he'.subset
    (C.mem_L.mp (by simp [he'])) (C.mem_L.mp (by simp [he'])) (hpair ▸ hd)
    (by simp [Circle.norm_coe] : dist (p+↑w) p = 1) (C.mem_L.mp hw)


def OutsideCover (p : Plane) (a b : Label) := ∀ u, a ∈ C.rimList p u ∨ b ∈ C.rimList p u

lemma open_regular_pred {X D : Type*} [TopologicalSpace X] (f : X → D) (P : D → Prop) :
    IsOpen {x | x ∈ Regular f ∧ P (f x)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hp⟩
  filter_upwards [(open_regular f).mem_nhds hx, show ∀ᶠ y in 𝓝 x, f y=f x from hx] with y hy he using ⟨hy,he ▸ hp⟩

noncomputable def rimTrace {p : Plane} {a b : Label} (H : C.OutsideCover p a b) : BinaryTrace (Homeomorph.mulLeft rot) where
  s t := {u | u ∈ C.rimReg p ∧ (if t then a ∉ C.rimList p u else a ∈ C.rimList p u)}
  opened t := open_regular_pred (C.rimList p) (fun d => if t then a ∉ d else a ∈ d)
  dense := by
    apply (C.rim_regular_open_dense p).2.mono
    intro u hu
    by_cases h : a ∈ C.rimList p u
    · exact Or.inl ⟨hu,h⟩
    · exact Or.inr ⟨hu,h⟩
  flip t u hu hv := by
    have h := Finset.disjoint_left.mp (C.rim_disjoint hu.1)
    cases t
    · exact h hu.2 hv.2
    · exact h ((H u).resolve_left hu.2) ((H _).resolve_left hv.2)

theorem cl_rimTrace_supported {p : Plane} {a b : Label} (H : C.OutsideCover p a b) (t : Bool) :
    closure ((C.rimTrace H).s t) ⊆ {u | (if t then b else a) ∈ C.rimList p u} := by
  apply closure_minimal
  · intro u hu; cases t
    · exact hu.2
    · exact (H _).resolve_left hu.2
  · change IsClosed {u : Circle | _ ∈ C.L (p+↑u)}
    simp only [C.mem_L]; exact isClosed_closure.preimage (continuous_const.add continuous_subtype_val)


theorem sixfold_outside_switch {p : Plane} {a b : Label} (H : C.OutsideCover p a b) :
    ∃ u : Circle, ∀ j : Fin 6, a ∈ C.rimList p (step j u) ∧ b ∈ C.rimList p (step j u) := by
  obtain ⟨u,hu⟩ := (C.rimTrace H).switch_orbit
  refine ⟨u,fun j => ?_⟩
  have h (t : Bool) := C.cl_rimTrace_supported H t (hu j.val t)
  change ∀ t : Bool, (if t then b else a) ∈ C.rimList p ((fun x => rot*x)^[j.val] u) at h
  rw [mul_left_iterate] at h
  exact ⟨h false,h true⟩
end
end HN4.Chart
