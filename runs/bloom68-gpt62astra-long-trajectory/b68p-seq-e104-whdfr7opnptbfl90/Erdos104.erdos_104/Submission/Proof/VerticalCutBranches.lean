import Submission.Proof.VerticalCutArcCount

/-! From finite samples on the regular base to separated compact monotone
windows. Arms with overlapping *projected* intervals are allowed. -/
namespace Research104.VerticalCut.Arc
noncomputable section
open Set Finset Filter
open scoped Classical Topology
structure Windows (e : Axes) (q b : PP) (P : Finset ℂ) (x : ℂ → Plane) where
  groups : Finset (Finset ℂ)
  sub : ∀ j : groups,j.val⊆P
  live : ∀ j : groups,j.val.Nonempty
  covers : ∀ u∈P, ∃ j : groups, u∈j.val
  sheet : groups → Sheet (locus e q b)
  follows : ∀ j : groups, ∀ u∈j.val,x u ∈ (sheet j).trace
  apart : ∀ j k : groups, j≠k → Disjoint (sheet j).trace (sheet k).trace
  lo : groups → ℝ
  hi : groups → ℝ
  order : ∀ j,lo j<hi j
  compactDomain : ∀ j,Icc (lo j) (hi j)⊆(sheet j).dom
  interior : ∀ j : groups, ∀ u∈j.val,(x u).1∈Ioo (lo j) (hi j)
  count : groups.card ≤ 12*q.totalDegree*(q.totalDegree+b.totalDegree+6)

private theorem enclose {S : Set Plane} (g : Sheet S) {M : Finset ℂ} (ne : M.Nonempty) (x : ℂ → Plane) (on : ∀ u∈M,x u∈g.trace) :
    ∃ a b : ℝ, a<b ∧ Icc a b⊆g.dom ∧ ∀ u∈M,(x u).1∈Ioo a b := by
  obtain ⟨p,hp,low⟩ := M.exists_min_image (fun u ↦ (x u).1) ne
  obtain ⟨z,hz,high⟩ := M.exists_max_image (fun u ↦ (x u).1) ne
  obtain ⟨l,_,hl,meml⟩ := mem_nhds_iff_exists_Ioo_subset.mp (g.op.mem_nhds (on _ hp).1)
  obtain ⟨_,r,hr,memr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (g.op.mem_nhds (on _ hz).1)
  obtain ⟨a,la,ap⟩ := exists_between hl.1; obtain ⟨b,zb,br⟩ := exists_between hr.2
  exact ⟨a,b,ap.trans_le ((low _ hz).trans zb.le),g.interval.out (meml ⟨la,ap.trans hl.2⟩) (memr ⟨hr.1.trans zb,br⟩),fun u hu ↦ ⟨ap.trans_le (low _ hu),(high _ hu).trans_lt zb⟩⟩

theorem windows (e : Axes) (q b : PP) (ir : Irreducible q) (P : Finset ℂ) (x : ℂ → Plane) (all : ∀ u∈P,x u∈locus e q b) : Nonempty (Windows e q b P x) := by
  let rel u v := Together (S := locus e q b) (x u) (x v)
  let group u := P.filter (rel u); let J := P.image group
  have loc := local_locus e q b
  have same {u v} (eq : rel u v) : group u=group v := by
    ext z; simp only [group,mem_filter]; exact and_congr_right' ⟨fun h ↦ eq.symm.trans loc h,fun h ↦ eq.trans loc h⟩
  choose rep hr eq using fun j : J ↦ mem_image.mp j.property
  have active (j : J) : rep j∈j.val := eq j ▸ mem_filter.mpr ⟨hr j,refl loc (all _ (hr j))⟩
  have inside (j : J) : j.val⊆P := eq j ▸ filter_subset ..
  have connects (j : J) {u} (hu : u∈j.val) : rel (rep j) u := (mem_filter.mp ((eq j).symm ▸ hu)).2
  choose g start read using fun j : J ↦ common_sheet loc (x (rep j)) (all _ (hr j)) (j.val.image x) (fun u hu ↦ by obtain ⟨p,hp,rfl⟩ := mem_image.mp hu; exact connects j hp)
  have on (j : J) (u) (hu : u∈j.val) := read j _ (mem_image_of_mem _ hu)
  choose lo hi ord dom int using fun j : J ↦ enclose (g j) ⟨rep j,active j⟩ x (on j)
  have sep (j k : J) (h : rel (rep j) (rep k)) : j=k := Subtype.ext ((eq j).symm.trans ((same h).trans (eq k)))
  refine ⟨⟨J,inside,fun j ↦ ⟨_,active j⟩,fun u hu ↦ ⟨⟨group u,mem_image_of_mem _ hu⟩,mem_filter.mpr ⟨hu,refl loc (all _ hu)⟩⟩,g,on,?_,lo,hi,ord,dom,int,?_⟩⟩
  · intro j k ne; exact Set.disjoint_left.mpr fun u hj hk ↦ ne (sep j k ((show Together (S := locus e q b) _ _ from ⟨g j,start j,hj⟩).trans loc ⟨g k,hk,start k⟩))
  · simpa only [Fintype.card_coe] using arc_count e q b ir (fun j : J ↦ x (rep j)) (fun j ↦ all _ (hr j)) sep

end
end Research104.VerticalCut.Arc
