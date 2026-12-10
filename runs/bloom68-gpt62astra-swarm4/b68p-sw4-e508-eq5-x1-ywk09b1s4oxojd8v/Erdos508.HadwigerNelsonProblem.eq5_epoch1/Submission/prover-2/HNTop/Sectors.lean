import Submission.HNTop.SectorsSide
import Submission.HNTop.TriangleCycle

/-! # The projective sectors of an actual clean four-link

`fourLink_sectors` takes the existing `HNTop.FourLink`. It separates all
projective pair-germs and gives pointwise positive palette clauses on the open
sectors. No number or regularity of gaps, selected common angle, SAT pattern,
global no-quintuple premise, or prescribed ray labels enter this implication.
-/

namespace HNTop.Sectors
open Set Filter HNTop.Triangle
open scoped Topology

abbrev Proper (O : Fin 5 → Set ℂ) : Prop := ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1

def OnRing (O : Fin 5 → Set ℂ) (z : ℂ) (t : ℝ) : Set (Fin 5) := pal O (z+dir t)

private theorem four_cap {O : Fin 5 → Set ℂ} {z : ℂ} {v : Fin 4 → Fin 5} {e : Fin 5}
    (H : FourLink O z v e) {P : Set (Fin 5)} (he : e ∉ P) : P ⊆ ({v 0,v 2} : Set _) ∪ {v 1,v 3} := by
  intro i hi; rcases H.exhaust i with rfl | ⟨j,rfl⟩
  · exact (he hi).elim
  · fin_cases j <;> simp

private theorem sole_candidate {a b : Fin 5} {P : Set (Fin 5)} (h : ¬({a,b} : Set _) ⊆ P) :
    ∃ i ∈ ({a,b} : Set _), ∀ j ∈ ({a,b} : Set _), j ∈ P → j=i := by
  by_cases ha : a ∈ P
  · have hb : b ∉ P := fun h' ↦ h (pair_subset_iff.mpr ⟨ha,h'⟩)
    refine ⟨a, Or.inl rfl, ?_⟩
    rintro j (rfl|rfl) hj
    · rfl
    · exact (hb hj).elim
  · refine ⟨b, Or.inr rfl, ?_⟩
    rintro j (rfl|rfl) hj
    · exact (ha hj).elim
    · rfl

/-- Even exceptional sites satisfy the unsorted clause: if one label from each
opposite pair and the fifth colour were absent, the remaining palette would be
contained in a forbidden cross edge. -/
theorem four_ring_clause {O : Fin 5 → Set ℂ} (ho : ∀ i, IsOpen (O i)) (hd : Dense (⋃ i, O i))
    (hp : Proper O) {z : ℂ} {v : Fin 4 → Fin 5} {e : Fin 5} (H : FourLink O z v e) (t : ℝ) :
    e ∈ OnRing O z t ∨ ({v 0,v 2} : Set _) ⊆ OnRing O z t ∨ ({v 1,v 3} : Set _) ⊆ OnRing O z t := by
  by_contra! hn
  obtain ⟨i,hi,hi'⟩ := sole_candidate hn.2.1
  obtain ⟨j,hj,hj'⟩ := sole_candidate hn.2.2
  have hadj : (planeLink O z).Adj i j := by
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact H.edges 0
    · exact (H.edges 3).symm
    · exact (H.edges 1).symm
    · exact H.edges 2
  apply link_excludes ho hd hp hadj (by simp [dist_self_add_right] : dist z (z+dir t)=1)
  intro k hk
  rcases four_cap H hn.1 hk with h|h
  · exact Or.inl (hi' k h hk)
  · exact Or.inr (hj' k h hk)

/-- Failure of `e or A` on a ring site is an OPEN failure. The unsorted clause
then supplies an actual `B` arc at the same oriented site. -/
theorem other_germ_of_failure {O : Fin 5 → Set ℂ} {z : ℂ} {a b c d e : Fin 5}
    (all : ∀ t, e ∈ OnRing O z t ∨ ({a,b}:Set _) ⊆ OnRing O z t ∨ ({c,d}:Set _) ⊆ OnRing O z t)
    {t : ℝ} (he : e ∉ OnRing O z t) (ha : ¬({a,b}:Set _) ⊆ OnRing O z t) : t ∈ PairDir O z c d := by
  have hc : Continuous (fun h : ℝ ↦ z+dir (t+h)) := by fun_prop
  have ht : Tendsto (fun h : ℝ ↦ z+dir (t+h)) (𝓝 0) (𝓝 (z+dir t)) := by simpa using hc.tendsto 0
  have hg : ∀ᶠ h in 𝓝 (0:ℝ), ({c,d}:Set _) ⊆ OnRing O z (t+h) := by
    filter_upwards [ht.eventually (near_pal O (z+dir t))] with h hcap
    exact ((all (t+h)).resolve_left fun h' ↦ he (hcap h')).resolve_left fun h' ↦ ha (h'.trans hcap)
  exact Or.inl ⟨hg.mono (fun _ h ↦ h (Or.inl rfl)), hg.mono (fun _ h ↦ h (Or.inr rfl))⟩

/-- The short arc is assigned to `{a,b}`; the other to `{c,d}`. Strict interior
is understood using any lift modulo π, but the conclusion uses the ambient
palette at the specified *physical*, not projectivized, point. -/
structure SectorPair (O : Fin 5 → Set ℂ) (z : ℂ) (a b c d e : Fin 5) (l L : ℝ) : Prop where
  cells : Cells (PairDir O z a b) (PairDir O z c d) l (l+L)
  ring : ∀ t, e ∈ OnRing O z t ∨ ({a,b}:Set _) ⊆ OnRing O z t ∨ ({c,d}:Set _) ⊆ OnRing O z t
  inside : ∀ t, InOpenArc l (l+L) t → e ∈ OnRing O z t ∨ ({a,b}:Set _) ⊆ OnRing O z t
  outside : ∀ t, InOpenArc (l+L) (l+Real.pi) t → e ∈ OnRing O z t ∨ ({c,d}:Set _) ⊆ OnRing O z t

/-- All pair germs, in particular all corresponding generic `e`-free types,
are contained in their designated closed projective arcs. -/
theorem SectorPair.encloses {O : Fin 5 → Set ℂ} {z : ℂ} {a b c d e : Fin 5} {l L : ℝ}
    (D : SectorPair O z a b c d e l L) :
    (∀ t ∈ PairDir O z a b, InClosedArc l (l+L) t) ∧
    (∀ t ∈ PairDir O z c d, InClosedArc (l+L) (l+Real.pi) t) :=
  D.cells.encloses (pairDir_periodic _ _ _ _) (pairDir_periodic _ _ _ _)

private theorem of_cells {O : Fin 5 → Set ℂ} {z : ℂ} {a b c d e : Fin 5} {l L : ℝ}
    (all : ∀ t, e ∈ OnRing O z t ∨ ({a,b}:Set _) ⊆ OnRing O z t ∨ ({c,d}:Set _) ⊆ OnRing O z t)
    (C : Cells (PairDir O z a b) (PairDir O z c d) l (l+L)) : SectorPair O z a b c d e l L := by
  have avoid := C.avoids (pairDir_periodic _ _ _ _) (pairDir_periodic _ _ _ _)
  refine ⟨C,all,?_,?_⟩
  · intro t ht; by_contra! h
    exact avoid.1 t ht (other_germ_of_failure all h.1 h.2)
  · intro t ht; by_contra! h
    exact avoid.2 t ht (other_germ_of_failure (fun s ↦ (all s).imp_right Or.symm) h.1 h.2)

/-- Main endpoint. The names `0,2` and `1,3` are the opposite (nonedge)
pairs in `FourLink`. Either pair can own the shorter arc. -/
theorem fourLink_sectors {O : Fin 5 → Set ℂ} (ho : ∀ i, IsOpen (O i)) (hd : Dense (⋃ i, O i))
    (hp : Proper O) {z : ℂ} {v : Fin 4 → Fin 5} {e : Fin 5} (H : FourLink O z v e) :
    ∃ l L : ℝ, 0 ≤ L ∧ L ≤ Real.pi/2 ∧
      (SectorPair O z (v 0) (v 2) (v 1) (v 3) e l L ∨ SectorPair O z (v 1) (v 3) (v 0) (v 2) e l L) := by
  have cap := four_cap H H.inactive
  have hab : v 0 ≠ v 2 := H.injective.ne (by decide)
  have hcd : v 1 ≠ v 3 := H.injective.ne (by decide)
  have habn : ¬(planeLink O z).Adj (v 0) (v 2) := H.nonedges 0
  have hcdn : ¬(planeLink O z).Adj (v 1) (v 3) := H.nonedges 1
  have hdj : Disjoint ({v 0,v 2} : Set _) {v 1,v 3} := by
    apply Set.disjoint_left.mpr; rintro i (rfl|rfl) (h|h) <;> exact False.elim (by simpa using H.injective h)
  have act : ({v 1,v 3} : Set _) ⊆ pal O z := by rintro i (rfl|rfl) <;> exact H.active _
  have dis := pairDirs_disjoint ho hd hp cap hab hcd habn hcdn hdj
  have un := pairDirs_unlinked ho hd hp cap hcd hcdn act
  obtain ⟨l,L,h0,hL,h⟩ := exists_short_cells (pairDir_periodic _ _ _ _) (pairDir_periodic _ _ _ _) dis un
  refine ⟨l,L,h0,hL,?_⟩
  have all := four_ring_clause ho hd hp H
  exact h.imp (of_cells all) (of_cells (fun s ↦ (all s).imp_right Or.symm))

#print axioms four_ring_clause
#print axioms SectorPair.encloses
#print axioms fourLink_sectors
end HNTop.Sectors
