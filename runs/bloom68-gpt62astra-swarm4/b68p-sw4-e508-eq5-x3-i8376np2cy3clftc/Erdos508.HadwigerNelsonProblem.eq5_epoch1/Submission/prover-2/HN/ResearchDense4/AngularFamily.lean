import Submission.HN.ResearchDense4.AngularTrace
import Submission.HN.ResearchDense4.AngularIrrational
import Submission.HN.ResearchDense4.AngularWords


namespace HN4.Chart
open Set Filter Angular
open scoped Topology
noncomputable section
variable (C : Chart)

lemma angular_core_of_single {z : Plane} {i : Label} (hz : C.L z = {i}) : z ∈ C.U i := by
  rw [← C.regular i,mem_interior_iff_mem_nhds]
  filter_upwards [C.angular_list_upper z] with x hx
  obtain ⟨j,hj⟩ := C.angular_list_nonempty x
  have h : j ∈ ({i}:Finset Label) := hz ▸ hx hj
  exact C.mem_L.mp (Finset.mem_singleton.mp h ▸ hj)

lemma center_forbids_rim_core {p : Plane} {i : Label} (hi : i ∈ C.L p) (u : Circle) : p+↑u ∉ C.U i := by
  intro h
  have hc : Continuous (fun y : Plane => y+(u:ℂ)) := continuous_id.add continuous_const
  have hn : ∀ᶠ y in 𝓝 p, y+(u:ℂ) ∈ C.U i := hc.continuousAt.preimage_mem_nhds ((C.opened i).mem_nhds h)
  obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp (C.mem_L.mp hi)).and_eventually hn).exists
  exact C.proper hy' hy (by simp [Circle.norm_coe])

lemma internal_rim_card {p : Plane} {u : Circle} (hu : u ∈ C.rimReg p) (h : C.rimList p u ⊆ C.L p) :
    (C.rimList p u).card = 2 := by
  have hle := C.rim_card_le_two hu
  have hpos := Finset.card_pos.mpr (C.angular_list_nonempty (p+↑u))
  change 0 < (C.rimList p u).card at hpos
  by_contra hn
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show (C.rimList p u).card=1 by omega)
  exact C.center_forbids_rim_core (h (by simp [hi])) u (C.angular_core_of_single hi)

def centralFamily (p : Plane) : Set (Finset Label) := {d | d ⊆ C.L p ∧ ∃ u ∈ C.rimReg p, C.rimList p u = d}

def pairLocus (p : Plane) (d : Finset Label) : Set Circle := {u | u ∈ C.rimReg p ∧ C.rimList p u = d}

lemma central_card {p : Plane} {d : Finset Label} (hd : d ∈ C.centralFamily p) : d.card = 2 := by
  obtain ⟨hs,u,hu,rfl⟩ := hd
  exact C.internal_rim_card hu hs

lemma good_adjacent (p : Plane) : IsOpen (C.rimReg p ∩ step 1 ⁻¹' C.rimReg p) ∧ Dense (C.rimReg p ∩ step 1 ⁻¹' C.rimReg p) := by
  obtain ⟨ho,hd⟩ := C.rim_regular_open_dense p
  exact ⟨ho.inter (ho.preimage (step 1).continuous),hd.inter_of_isOpen_left (dense_preimage _ hd) ho⟩

lemma internal_of_missing {p : Plane} {o : Label} (h : (C.L p)ᶜ = {o}) {u : Circle}
    (hu : u ∈ C.rimReg p) (ho : o ∉ C.rimList p u) : C.rimList p u ∈ C.centralFamily p := by
  refine ⟨?_,u,hu,rfl⟩
  intro i hi; by_contra notin
  have H : i ∈ (C.L p)ᶜ := Finset.mem_compl.mpr notin
  rw [h,Finset.mem_singleton] at H
  exact ho (H ▸ hi)

lemma centralFamily_nonempty {p : Plane} (hp : (C.L p).card=4) : (C.centralFamily p).Nonempty := by
  have h : (C.L p)ᶜ.card = 1 := by simp [Finset.card_compl,hp]
  obtain ⟨o,ho⟩ := Finset.card_eq_one.mp h
  obtain ⟨u,hu,hv⟩ := (C.good_adjacent p).2.nonempty
  change step 1 u ∈ C.rimReg p at hv
  rw [step_one] at hv
  by_cases H : o ∈ C.rimList p u
  · exact ⟨_,C.internal_of_missing ho hv (Finset.disjoint_left.mp (C.rim_disjoint hu) H)⟩
  · exact ⟨_,C.internal_of_missing ho hu H⟩


theorem not_single_pair_fourfold {p : Plane} (hp : (C.L p).card = 4) (d : Finset Label) :
    C.centralFamily p ≠ {d} := by
  intro hB
  have hd : d ∈ C.centralFamily p := by rw [hB]; exact mem_singleton _
  have h : (C.L p)ᶜ.card = 1 := by simp [Finset.card_compl,hp]
  obtain ⟨o,ho⟩ := Finset.card_eq_one.mp h
  have hod : o ∉ d := fun hh => (Finset.mem_compl.mp (show o ∈ (C.L p)ᶜ by simp [ho])) (hd.1 hh)
  have hcard : (insert o d)ᶜ.card = 2 := by rw [Finset.card_compl,Finset.card_insert_of_notMem hod,C.central_card hd]; decide
  obtain ⟨a,b,_,hab⟩ := Finset.card_eq_two.mp hcard
  have only {v : Circle} (hv : v ∈ C.rimReg p) (hn : o ∉ C.rimList p v) : C.rimList p v = d := by
    have H := C.internal_of_missing ho hv hn; simpa only [hB,Set.mem_singleton_iff] using H
  have hA : ‖1+(rot:ℂ)‖^2 = 3 := by rw [norm_rot_add, Real.sq_sqrt (by norm_num)]
  apply C.not_two_name_big_circle p (1+↑rot) hA a b (C.good_adjacent p).1 (C.good_adjacent p).2
  rintro u ⟨hu,hv⟩
  change step 1 u ∈ C.rimReg p at hv; rw [step_one] at hv
  have dis := Finset.disjoint_left.mp (C.rim_disjoint hu)
  have hcover : insert o d ⊆ C.rimList p u ∪ C.rimList p (rot*u) := by
    by_cases h₁ : o ∈ C.rimList p u
    · have eq := only hv (dis h₁)
      simp [Finset.insert_subset_iff,h₁,eq]
    · have eq := only hu h₁
      have h₂ : o ∈ C.rimList p (rot*u) := by
        by_contra no
        obtain ⟨k,hk⟩ := C.angular_list_nonempty (p+↑u)
        exact dis hk (by change k ∈ C.rimList p u at hk; rwa [only hv no, ← eq])
      simp [Finset.insert_subset_iff,h₂,eq]
  have dsum := (C.rim_sum_disjoint hu hv).mono_left hcover
  have sub := Finset.subset_compl_iff_disjoint_left.mpr dsum
  rw [hab] at sub
  simpa only [Circle.coe_mul,add_mul,one_mul,add_assoc] using sub


theorem not_complementary_fourfold {p : Plane} (hp : (C.L p).card = 4) (d f : Finset Label)
    
    (hB : ∀ g ∈ C.centralFamily p, g = d ∨ g = f)
    (Hgap : ∀ g, g = d ∨ g = f → ∀ x ∈ closure (C.pairLocus p g), ∀ y ∈ closure (C.pairLocus p g),
      dist (x:ℂ) (y:ℂ) ≠ 1)
    (Hopp : ∀ x ∈ closure (C.pairLocus p d), -x ∉ closure (C.pairLocus p f)) : False := by
  obtain ⟨o,ho⟩ := Finset.card_eq_one.mp (show (C.L p)ᶜ.card=1 by simp [Finset.card_compl,hp])
  let s : ℕ → Set Circle
    | 0 => {u | u ∈ C.rimReg p ∧ o ∈ C.rimList p u}
    | 1 => C.pairLocus p d
    | 2 => C.pairLocus p f
    | _+3 => ∅
  have hU : (⋃ k : Fin 3, s k) = C.rimReg p := by
    ext x; constructor
    · intro h; obtain ⟨i,hi⟩ := mem_iUnion.mp h; fin_cases i <;> exact hi.1
    · intro hx; apply mem_iUnion.mpr
      by_cases h : o ∈ C.rimList p x
      · exact ⟨0,hx,h⟩
      · rcases hB _ (C.internal_of_missing ho hx h) with h' | h'
        · exact ⟨1,hx,h'⟩
        · exact ⟨2,hx,h'⟩
  apply no_complementary_traces step step_act s (hU ▸ (C.rim_regular_open_dense p).1) (hU ▸ (C.rim_regular_open_dense p).2)
  · intro x k hx hy
    rw [step_one] at hy
    match k with
    | 0 => exact Finset.disjoint_left.mp (C.rim_disjoint hx.1) hx.2 hy.2
    | 1 | 2 =>
      have H := Finset.disjoint_left.mp (C.rim_disjoint hx.1)
      obtain ⟨i,hi⟩ := C.angular_list_nonempty (p+↑x)
      exact H hi (by change i ∈ C.rimList p x at hi; rw [hy.2,← hx.2]; exact hi)
    | _+3 => exact hx.elim
  · rintro x k (rfl | rfl) hx hy
    · exact Hgap d (Or.inl rfl) x hx _ hy (by simpa using adjacent_distance 0 x)
    · exact Hgap f (Or.inr rfl) x hx _ hy (by simpa using adjacent_distance 0 x)
  · intro x hx; simpa using Hopp x hx
end
end HN4.Chart
