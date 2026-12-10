import Submission.HNGeom.ConeRemoval
import Submission.HNGeom.ConeGeometry

namespace HNCones
open Set Filter
open scoped Topology

section cover
variable {X ι : Type*} [TopologicalSpace X] [Fintype ι]

/-- The possible transitions in an open domain among a finite coloring.
The endpoints of every permitted step must both be active in the domain. -/
def Step (O : ι → Set X) (W : Set X) (g : ι → ι → Prop) (i j : ι) : Prop :=
  g i j ∧ (W ∩ O i).Nonempty ∧ (W ∩ O j).Nonempty

private theorem removable_biUnion {J : Type*} (s : Finset J) (E : J → Set X) {W : Set X}
    (hc : ∀ i ∈ s, IsClosed (E i)) (hr : ∀ i ∈ s, RemovableIn W (E i)) :
    RemovableIn W (⋃ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [RemovableIn]
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hr i (by simp)).union (ih (fun j h => hc _ (by simp [h])) (fun j h => hr _ (by simp [h]))) (hc i (by simp))

/-- The labels occurring in a connected open test domain communicate within
the allowed graph if every nonedge is a removable overlap in that domain. -/
theorem labelPath {W : Set X} (hWo : IsOpen W) (hWc : IsPreconnected W)
    {O : ι → Set X} (hO : ∀ i, IsOpen (O i)) (hsep : ∀ i j, i≠j → Disjoint (O i) (O j))
    (hcov : W ⊆ ⋃ i, closure (O i)) {g : ι → ι → Prop}
    (hrem : ∀ i j, i≠j → ¬g i j → RemovableIn W (closure (O i) ∩ closure (O j)))
    {a b : ι} (ha : (W ∩ O a).Nonempty) (hb : (W ∩ O b).Nonempty) :
    Relation.ReflTransGen (Step O W g) a b := by
  classical
  let s := (Finset.univ : Finset (ι × ι)).filter fun p => p.1≠p.2 ∧ ¬g p.1 p.2
  let E (p : ι×ι) := closure (O p.1) ∩ closure (O p.2)
  let K := ⋃ p ∈ s, E p
  have hrK : RemovableIn W K := removable_biUnion s E (fun p _ => isClosed_closure.inter isClosed_closure)
    (by intro p hp; obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hp).2; exact hrem p.1 p.2 h1 h2)
  have hmiss (i j : ι) {x} (hi : x∈O i) (hj : x∈closure (O j)) : i=j := by
    by_contra h
    obtain ⟨y,hyi,hyj⟩ := mem_closure_iff.mp hj _ (hO i) hi
    exact Set.disjoint_left.mp (hsep _ _ h) hyi hyj
  have safe (i : ι) {x : X} (hi : x∈O i) : x ∉ K := by
    intro hk
    obtain ⟨p,hps,hp⟩ := mem_iUnion₂.mp hk
    have h1 := hmiss i p.1 hi hp.1; have h2 := hmiss i p.2 hi hp.2
    exact (Finset.mem_filter.mp hps).2.1 (h1.symm.trans h2)
  let I := {j | Relation.ReflTransGen (Step O W g) a j}
  let L := ⋃ j ∈ I, closure (O j)
  let R := ⋃ j ∈ Iᶜ, closure (O j)
  have clL : IsClosed L := (Set.toFinite I).isClosed_biUnion fun _ _ => isClosed_closure
  have clR : IsClosed R := (Set.toFinite Iᶜ).isClosed_biUnion fun _ _ => isClosed_closure
  have aI : a∈I := Relation.ReflTransGen.refl
  by_contra hbI
  have bR : b∈Iᶜ := hbI
  obtain ⟨p,hp,hpa⟩ := ha
  obtain ⟨q,hq,hqb⟩ := hb
  have hs : IsPreconnected (W \ K) := hrK W (by rfl) hWo hWc
  have hcov' : W \ K ⊆ L ∪ R := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcov hx.1)
    by_cases H : j∈I
    · exact Or.inl (mem_iUnion₂.mpr ⟨j,H,hj⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,H,hj⟩)
  obtain ⟨x,hx,hxL,hxR⟩ := isPreconnected_closed_iff.mp hs L R clL clR hcov'
    ⟨p,⟨hp,safe a hpa⟩,mem_iUnion₂.mpr ⟨a,aI,subset_closure hpa⟩⟩
    ⟨q,⟨hq,safe b hqb⟩,mem_iUnion₂.mpr ⟨b,bR,subset_closure hqb⟩⟩
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hxL
  obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hxR
  have ij : i≠j := fun he => hj (he ▸ hi)
  have hg : g i j := by
    by_contra h
    exact hx.2 (mem_iUnion₂.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ij,h⟩,hxi,hxj⟩)
  exact hj (hi.tail ⟨hg, mem_closure_iff.mp hxi W hWo hx.1, mem_closure_iff.mp hxj W hWo hx.1⟩)

end cover

/-- A pair is compatible when the unit circle has no point near which the
closed palette is contained in that pair. -/
def Compatible {ι : Type*} (O : ι → Set ℂ) (x : ℂ) (a b : ι) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → ∃ k : ι, k≠a ∧ k≠b ∧ x+u ∈ closure (O k)

/-- One common open chart for all noncompatible pairs of a fixed center. -/
theorem exists_removal_chart {ι : Type*} [Fintype ι] {O : ι → Set ℂ} (hO : ∀ i, IsOpen (O i))
    (hfree : ∀ i, UnitFree (O i)) (hcover : ∀ p : ℂ, ∃ i, p ∈ closure (O i)) (x : ℂ) :
    ∃ V : Set ℂ, IsOpen V ∧ x∈V ∧ ∀ a b : ι, ¬Compatible O x a b →
      RemovableIn V (closure (O a) ∩ closure (O b)) := by
  classical
  have once (a b : ι) : ∃ V : Set ℂ, IsOpen V ∧ x∈V ∧ (¬Compatible O x a b →
      RemovableIn V (closure (O a) ∩ closure (O b))) := by
    by_cases H : Compatible O x a b
    · exact ⟨univ,isOpen_univ,Set.mem_univ _,fun h => False.elim (h H)⟩
    · unfold Compatible at H
      push Not at H
      obtain ⟨u,hu,hnot⟩ := H
      let K := {k | k≠a ∧ k≠b}
      let U := (⋃ k ∈ K, closure (O k))ᶜ
      have ho : IsOpen U := ((Set.toFinite K).isClosed_biUnion (fun _ _ => isClosed_closure)).isOpen_compl
      have hxu : x + u ∈ U := by
        rintro h
        obtain ⟨k,hk,hh⟩ := mem_iUnion₂.mp h
        exact hnot k hk.1 hk.2 hh
      have hC : U ⊆ closure (O a) ∪ closure (O b) := by
        intro z hz
        obtain ⟨j,hj⟩ := hcover z
        by_cases h : j=a
        · exact Or.inl (h ▸ hj)
        by_cases h' : j=b
        · exact Or.inr (h' ▸ hj)
        exact (hz (mem_iUnion₂.mpr ⟨j,⟨h,h'⟩,hj⟩)).elim
      obtain ⟨V,hv,hx,he⟩ := exists_open_unique_projection (hO a) (hO b) (hfree a) (hfree b) hu ho hxu hC
      let e := divCoordinates u (norm_ne_zero_iff.mp (ne_zero_of_eq_one hu))
      exact ⟨V,hv,hx,fun _ => removable_of_coordinates e (hO _) hv he⟩
  choose V hvo hmem hrem using once
  refine ⟨⋂ a, ⋂ b, V a b, isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => hvo _ _,
    mem_iInter₂.mpr hmem,fun i j h => (hrem i j h).mono ?_⟩
  exact fun p hp => mem_iInter₂.mp hp i j

end HNCones
#print axioms HNCones.exists_removal_chart
#print axioms HNCones.labelPath
