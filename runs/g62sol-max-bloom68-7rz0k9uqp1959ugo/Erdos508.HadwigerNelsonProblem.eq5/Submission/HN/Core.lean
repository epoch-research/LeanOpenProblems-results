import Submission.HN.Shadow
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

open Set Metric Topology

namespace HN

abbrev Label := Fin 5
abbrev UnitIndependent (U : Set ℂ) := HNOpenTopology.UnitIndependent U

/-- A dense open painting of the plane. Only the open interiors need to be colored. -/
structure Paint where
  openColor : Label → Set ℂ
  isOpen_color : ∀ i, IsOpen (openColor i)
  independent : ∀ i, UnitIndependent (openColor i)
  disjoint : Pairwise (fun i j => Disjoint (openColor i) (openColor j))
  dense : Dense (⋃ i, openColor i)

noncomputable def Paint.F (P : Paint) (i : Label) : Set ℂ := closure (P.openColor i)

noncomputable def Paint.labels (P : Paint) (x : ℂ) : Finset Label := by
  classical
  exact Finset.univ.filter (fun i => x ∈ P.F i)

@[simp] theorem Paint.mem_labels (P : Paint) (x : ℂ) (i : Label) :
    i ∈ P.labels x ↔ x ∈ P.F i := by
  classical
  simp [Paint.labels]

theorem Paint.isClosed_F (P : Paint) (i : Label) : IsClosed (P.F i) := isClosed_closure

theorem Paint.cover (P : Paint) (x : ℂ) : ∃ i, x ∈ P.F i := by
  have h : x ∈ ⋃ i, P.F i := by
    change x ∈ ⋃ i, closure (P.openColor i)
    rw [HNOpenTopology.cover_by_closed_supports P.openColor P.dense]
    exact mem_univ _
  exact mem_iUnion.mp h

theorem Paint.labels_nonempty (P : Paint) (x : ℂ) : (P.labels x).Nonempty := by
  obtain ⟨i,hi⟩ := P.cover x
  exact ⟨i,(P.mem_labels x i).2 hi⟩

theorem Paint.openColor_subset_F (P : Paint) (i : Label) : P.openColor i ⊆ P.F i :=
  subset_closure

theorem Paint.no_other_F_of_openColor (P : Paint) {i j : Label} (hij : i ≠ j) {x : ℂ}
    (hx : x ∈ P.openColor i) : x ∉ P.F j := by
  intro hj
  obtain ⟨y,hy,hj'⟩ := mem_closure_iff.mp hj _ (P.isOpen_color i) hx
  exact Set.disjoint_left.mp (P.disjoint hij) hy hj'

theorem Paint.labels_eq_singleton (P : Paint) {x : ℂ} {i : Label} (hx : x ∈ P.openColor i) :
    P.labels x = {i} := by
  ext j; simp only [Paint.mem_labels, Finset.mem_singleton]
  constructor
  · intro hj
    by_contra h
    exact P.no_other_F_of_openColor (Ne.symm h) hx hj
  · rintro rfl
    exact P.openColor_subset_F _ hx

theorem Paint.ceiling_nhds (P : Paint) (x : ℂ) :
    ∀ᶠ y in 𝓝 x, P.labels y ⊆ P.labels x := by
  classical
  let S := Finset.univ.filter (· ∉ P.labels x)
  have h : ⋂ i ∈ S, (P.F i)ᶜ ∈ 𝓝 x := by
    apply (Filter.biInter_finset_mem S).mpr
    intro i hi
    apply IsOpen.mem_nhds (P.isClosed_F i).isOpen_compl
    simpa [S, Finset.mem_filter] using hi
  filter_upwards [h] with y hy i hiy
  by_contra hix
  have h_i : i ∈ S := by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix⟩
  exact (iInter₂_subset i h_i hy : y ∉ P.F i) ((P.mem_labels y i).mp hiy)

theorem Paint.no_contact (P : Paint) {i : Label} {x y : ℂ} (hx : x ∈ P.openColor i)
    (hy : y ∈ P.F i) : dist x y ≠ 1 :=
  HNOpenTopology.no_contact_open_support (P.isOpen_color i) (P.independent i) hx hy

theorem Paint.strict_no_F (P : Paint) {i : Label} {K : Set ℂ} (hK : IsPreconnected K)
    (hF : K ⊆ P.F i) {x : ℂ} (hx : x ∈ HNOpenTopology.straddling K) : x ∉ P.F i :=
  fun hxF => Set.disjoint_left.mp
    (HNOpenTopology.straddling_disjoint_support (P.isOpen_color i) (P.independent i) hK hF) hx hxF

theorem Paint.support_dist_le_one (P : Paint) {i : Label} {K : Set ℂ} (hK : IsPreconnected K)
    (hF : K ⊆ P.F i) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ 1 :=
  HNOpenTopology.support_connected_dist_le_one (P.isOpen_color i) (P.independent i) hK hF hx hy

end HN
