import Submission.HN.ResearchDense4.RepairLeafTube

/-! # Triangle exclusion and domination of a fourfold leaf

The source of the local domination may even be taken to be the old closed
support. Applied to all three vertices of a rim triangle this would put a
whole neighbourhood in the fourth name's `W`, contradicting its unit contact.
No sets of the chart are altered here.
-/
namespace HN4.Chart
open Set Filter Angular Metric
open scoped Topology
noncomputable section
variable (C : Chart)

private lemma leaf_cut_of_pairs {p : Plane} {a b c d : Label}
    (T : C.L p ⊆ {a,b,c,d}) (hab : a ≠ b) (hac : a ≠ c)
    (ab : {a,b} ∈ C.centralFamily p) (ac : {a,c} ∈ C.centralFamily p) :
    ∀ᶠ x in 𝓝 p, x ∉ C.F d → x ∉ C.highSet → x ∈ C.F a → x ∈ C.U a := by
  obtain ⟨u,_,hu⟩ := ab.2; obtain ⟨v,_,hv⟩ := ac.2
  filter_upwards [C.angular_list_upper p,
    C.eventually_ne_pair_of_rim_patch (Circle.norm_coe u) hab hu.subset,
    C.eventually_ne_pair_of_rim_patch (Circle.norm_coe v) hac hv.subset] with x upper nab nac
  intro nd low ha
  have ha' := C.mem_L.mpr ha
  apply C.angular_core_of_single
  apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr ha')
  intro j hj
  apply Finset.mem_singleton.mpr
  by_contra hn
  have he : C.L x = {a,j} := Eq.symm <| Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff,ha',hj]) (by
      rw [Finset.card_pair (Ne.symm hn)]; change ¬ 3 ≤ (C.L x).card at low; omega)
  have h := T (upper hj)
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact hn rfl
  · exact nab he
  · exact nac he
  · exact nd (C.mem_L.mp hj)

/-- Two incident central rim pairs forbid `a` to have any other low neighbour
than `d` near `p`. Every nearby closed `a` site has its *entire* unit circle
in the unit shadow of `F d`. -/
theorem leaf_domination_of_pairs {p : Plane} {a b c d : Label}
    (T : C.L p ⊆ {a,b,c,d}) (hab : a ≠ b) (hac : a ≠ c)
    (ab : {a,b} ∈ C.centralFamily p) (ac : {a,c} ∈ C.centralFamily p) :
    ∀ᶠ x in 𝓝 p, x ∈ C.F a → ∀ y, dist x y = 1 → ∃ z ∈ C.F d, dist y z = 1 := by
  obtain ⟨D,hcut,hD,hp⟩ := _root_.mem_nhds_iff.mp (C.leaf_cut_of_pairs T hab hac ab ac)
  let P (x : Plane) (u : Circle) := x ∈ C.F a → ∃ z ∈ C.F d, dist (x-(u:ℂ)) z = 1
  have localDir (u : Circle) : ∀ᶠ q : Plane × Circle in 𝓝 (p,u), P q.1 q.2 := by
    by_contra hn
    have bad : ∃ᶠ q : Plane × Circle in 𝓝 (p,u),
        q.1 ∈ C.F a ∧ ¬ ∃ z ∈ C.F d, dist (q.1-(q.2:ℂ)) z = 1 := by
      simpa only [P,Classical.not_imp] using not_eventually.mp hn
    have arc := C.leaf_arc_limit hD hp (fun x hx => hcut hx) u bad
    have ho : IsOpen (C.pairLocus p {a,b}) := open_regular_pred (C.rimList p) (· = {a,b})
    obtain ⟨v,hv,hvu⟩ := (dense_nonparallel u.coe_ne_zero).inter_open_nonempty _ ho ab.2
    have hv' : a ∈ C.rimList p v := by rw [hv.2]; simp
    apply C.not_mem_support_of_crossing_radii (p := p-(u:ℂ)) (x := p) (z := p+(v:ℂ))
      (by simpa [Circle.norm_coe] using arc) (by simp [Circle.norm_coe]) _ (C.mem_L.mp hv')
    change planeCross (v:ℂ) (u:ℂ) ≠ 0 at hvu
    rw [sub_sub_cancel,add_sub_cancel_left,planeCross_swap,neg_ne_zero]
    exact hvu
  have uniform := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := p) (P := P) (fun u _ => localDir u)
  filter_upwards [uniform] with x hx
  intro hxa y hxy
  obtain ⟨u,hu⟩ := rim_witness hxy
  have he : x-(u:ℂ)=y := sub_eq_iff_eq_add.mpr hu.symm
  simpa only [he] using hx u (mem_univ _) hxa

private lemma leaf_fourth {p : Plane} (hcard : (C.L p).card = 4) {a b c : Label}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ab : {a,b} ∈ C.centralFamily p) (ac : {a,c} ∈ C.centralFamily p) :
    ∃ d ∈ C.L p, a ≠ d ∧ C.L p = {a,b,c,d} := by
  have ha : a ∈ C.L p := ab.1 (by simp)
  have hb : b ∈ C.L p := ab.1 (by simp)
  have hc : c ∈ C.L p := ac.1 (by simp)
  obtain ⟨d,hd,hnd⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a,b,c} : Finset Label)) (t := C.L p) (by simp [hcard,hab,hac,hbc])
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hnd
  refine ⟨d,hd,Ne.symm hnd.1,Eq.symm <| Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · simp [Finset.insert_subset_iff,ha,hb,hc,hd]
  · simp [hcard,hab,hac,hbc,Ne.symm hnd.1,Ne.symm hnd.2.1,Ne.symm hnd.2.2]

/-- At a non-safe fourfold even *containing* the three edges of a triangle
as central rim pairs is impossible. -/
theorem nonsafe_fourfold_no_triangle {p : Plane} (hcard : (C.L p).card = 4) (all : C.AllContact p)
    {a b c : Label} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ab : {a,b} ∈ C.centralFamily p) (ac : {a,c} ∈ C.centralFamily p)
    (bc : {b,c} ∈ C.centralFamily p) : False := by
  obtain ⟨d,hd,_,T⟩ := C.leaf_fourth hcard hab hac hbc ab ac
  have A := C.leaf_domination_of_pairs T.subset hab hac ab ac
  have B := C.leaf_domination_of_pairs (d := d) (by simpa only [Finset.insert_comm] using T.subset)
    hab.symm hbc (Finset.pair_comm a b ▸ ab) bc
  have E := C.leaf_domination_of_pairs (d := d) (by simpa only [Finset.insert_comm] using T.subset)
    hac.symm hbc.symm (Finset.pair_comm a c ▸ ac) (Finset.pair_comm b c ▸ bc)
  have near : ∀ᶠ x in 𝓝 p, ∀ y, dist x y = 1 → ∃ z ∈ C.F d, dist y z = 1 := by
    filter_upwards [C.angular_list_upper p,A,B,E] with x hx xa xb xc
    obtain ⟨i,hi⟩ := C.angular_list_nonempty x
    have h := T.subset (hx hi)
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact xa (C.mem_L.mp hi)
    · exact xb (C.mem_L.mp hi)
    · exact xc (C.mem_L.mp hi)
    · exact fun y hy => ⟨x,C.mem_L.mp hi,(dist_comm ..).trans hy⟩
  obtain ⟨u,hu⟩ := all d hd
  apply C.not_mem_support_of_eventual_unit_neighbor (i := d) (p := p+(u:ℂ)) _ (C.mem_L.mp hu)
  have shift : Tendsto (fun y : Plane => y-(u:ℂ)) (𝓝 (p+↑u)) (𝓝 p) := by
    have h : Tendsto (fun y : Plane => y-(u:ℂ)) (𝓝 (p+↑u)) (𝓝 ((p+↑u)-(u:ℂ))) :=
      (continuous_id.sub continuous_const).continuousAt
    simpa only [add_sub_cancel_right] using h
  filter_upwards [shift.eventually near] with y hy
  exact hy y (by simp [Circle.norm_coe])

/-- Uniform local repair at every non-safe fourfold of the actual chart. No
surgery, separation assumptions, or extra angular hypotheses are inputs. -/
theorem repairable_fourfold (C : Chart) {p : Plane} (hcard : (C.L p).card = 4) (all : C.AllContact p) :
    ∃ a ∈ C.L p, ∃ d ∈ C.L p, a ≠ d ∧ ∀ᶠ x in 𝓝 p, x ∈ C.U a →
      (∀ y, dist x y = 1 → ∃ z ∈ C.F d, dist y z = 1) := by
  obtain ⟨a,b,c,hab,hac,hbc,h | h⟩ := C.nonsafe_fourfold_family hcard all
  · have ab : {a,b} ∈ C.centralFamily p := by rw [h]; simp
    have ac : {a,c} ∈ C.centralFamily p := by rw [h]; simp
    obtain ⟨d,hd,had,T⟩ := C.leaf_fourth hcard hab hac hbc ab ac
    exact ⟨a,ab.1 (by simp),d,hd,had,(C.leaf_domination_of_pairs T.subset hab hac ab ac).mono
      (fun _ hx hxa => hx (subset_closure hxa))⟩
  · exact False.elim (C.nonsafe_fourfold_no_triangle hcard all hab hac hbc
      (by rw [h]; simp) (by rw [h]; simp) (by rw [h]; simp))

end
end HN4.Chart
