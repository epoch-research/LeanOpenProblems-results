import Submission.HN.ResearchDense4.Base


namespace HN4.Angular
open Set Filter
open scoped Topology
variable {X Y I D : Type*} [TopologicalSpace X] [TopologicalSpace Y]


theorem dense_finite_inter [Finite I] {s : I → Set X} (ho : ∀ i, IsOpen (s i))
    (hd : ∀ i, Dense (s i)) : Dense (⋂ i, s i) := by
  classical
  let := Fintype.ofFinite I
  have H (t : Finset I) : Dense (⋂ i ∈ t, s i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      simpa only [Finset.set_biInter_insert] using (hd i).inter_of_isOpen_left ih (ho i)
  simpa using H Finset.univ

theorem dense_preimage (e : X ≃ₜ Y) {s : Set Y} (hs : Dense s) : Dense (e ⁻¹' s) := by
  rw [dense_iff_closure_eq, ← e.preimage_closure, hs.closure_eq, preimage_univ]


def Regular (f : X → D) : Set X := {x | ∀ᶠ y in 𝓝 x, f y = f x}

theorem open_regular (f : X → D) : IsOpen (Regular f) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ∀ᶠ y in 𝓝 x, f y = f x at hx
  filter_upwards [hx, eventually_eventually_nhds.mpr hx] with y hy hnear
  exact hnear.mono fun z hz => hz.trans hy.symm


theorem dense_regular_closed [Finite I] {s : I → Set Y} (hs : ∀ i, IsClosed (s i))
    {γ : X → Y} (hc : Continuous γ) (f : X → D)
    (hdet : ∀ x y, (∀ i, (γ x ∈ s i ↔ γ y ∈ s i)) → f x = f y) : Dense (Regular f) := by
  let A (i : I) := γ ⁻¹' s i
  have hA (i) : IsClosed (A i) := (hs i).preimage hc
  apply (dense_finite_inter (s := fun i => (frontier (A i))ᶜ)
    (fun _ => isClosed_frontier.isOpen_compl)
    (fun i => interior_eq_empty_iff_dense_compl.mp (interior_frontier (hA i)))).mono
  intro x hx
  rw [mem_iInter] at hx
  have H (i : I) : ∀ᶠ y in 𝓝 x, (y ∈ A i ↔ x ∈ A i) := by
    by_cases hi : x ∈ A i
    · have hxi : x ∈ interior (A i) := by
        by_contra hn; exact hx i ⟨subset_closure hi, hn⟩
      filter_upwards [mem_interior_iff_mem_nhds.mp hxi] with y hy using iff_of_true hy hi
    · filter_upwards [(hA i).isOpen_compl.mem_nhds hi] with y hy using iff_of_false hy hi
  exact (eventually_all.mpr H).mono fun y hy => hdet y x hy


def Touch (s : I → Set X) (a b : I) : Prop := (closure (s a) ∩ closure (s b)).Nonempty


theorem closure_chain [PreconnectedSpace X] [Finite I] (s : I → Set X)
    (hd : Dense (⋃ i, s i)) {a b : I} (ha : (s a).Nonempty) (hb : (s b).Nonempty) :
    Relation.ReflTransGen (Touch s) a b := by
  classical
  let S := {i | Relation.ReflTransGen (Touch s) a i}
  let A := ⋃ i : S, closure (s i)
  let B := ⋃ i : ↥(Sᶜ), closure (s i)
  by_contra hab
  have cover : univ ⊆ A ∪ B := by
    intro x _
    have hx := hd x
    rw [closure_iUnion_of_finite] at hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    by_cases h : i ∈ S
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨z,_,hzA,hzB⟩ := isPreconnected_closed_iff.mp (isPreconnected_univ (α := X)) A B
    (isClosed_iUnion_of_finite fun _ => isClosed_closure)
    (isClosed_iUnion_of_finite fun _ => isClosed_closure) cover
    ⟨x,mem_univ _, mem_iUnion.mpr ⟨⟨a,.refl⟩,subset_closure hx⟩⟩
    ⟨y,mem_univ _, mem_iUnion.mpr ⟨⟨b,hab⟩,subset_closure hy⟩⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hzA
  obtain ⟨j,hj⟩ := mem_iUnion.mp hzB
  exact j.property (Relation.ReflTransGen.tail i.property (show Touch s i j from ⟨z,hi,hj⟩))


theorem regular_orbit_open_dense [Finite I] (e : I → X ≃ₜ Y) {s : Set Y} (ho : IsOpen s)
    (hd : Dense s) : IsOpen (⋂ i, e i ⁻¹' s) ∧ Dense (⋂ i, e i ⁻¹' s) :=
  ⟨isOpen_iInter_of_finite fun i => ho.preimage (e i).continuous,
    dense_finite_inter (fun i => ho.preimage (e i).continuous) fun i => dense_preimage (e i) hd⟩
end HN4.Angular
