import Submission.EGSepPaths

/-!
# Relative components for the separator

Components are finite sets in the original vertex type. A union of components is closed
under neighbors in the current domain. When all components have size at most `k`, such a
union can be selected with size between `k` and `2*k`, provided the domain has size at least `k`.
-/

namespace Erdos184.EG.Separator

variable {V : Type*} {E : Edges V}

/-- All neighbors of `D` which belong to `T` are still in `D`. -/
def ClosedIn (E : Edges V) (T D : Finset V) : Prop :=
  ∀ x ∈ D, ∀ y ∈ T, Adj E x y → y ∈ D

/-- Restrict edges to `T` but use the ambient vertex type (isolating its complement). -/
def domainGraph (hloop : Loopless E) (T : Finset V) : SimpleGraph V where
  Adj x y := x ∈ T ∧ y ∈ T ∧ Adj E x y
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, adj_symm h.2.2⟩⟩
  loopless := ⟨fun x h ↦ hloop x h.2.2⟩

/-- The component of `z` inside `T`, represented by ambient vertices. -/
noncomputable def component (hloop : Loopless E) (T : Finset V) (z : V) : Finset V := by
  classical exact T.filter fun x ↦ (domainGraph hloop T).Reachable z x

theorem mem_component {hloop : Loopless E} {T : Finset V} {z x : V} :
    x ∈ component hloop T z ↔ x ∈ T ∧ (domainGraph hloop T).Reachable z x := by
  classical exact Finset.mem_filter

theorem component_subset (hloop : Loopless E) (T : Finset V) (z : V) :
    component hloop T z ⊆ T := fun _ hx ↦ (mem_component.mp hx).1

theorem mem_component_self (hloop : Loopless E) {T : Finset V} {z : V} (hz : z ∈ T) :
    z ∈ component hloop T z := mem_component.mpr ⟨hz, .rfl⟩

theorem component_closed (hloop : Loopless E) (T : Finset V) (z : V) :
    ClosedIn E T (component hloop T z) := by
  intro x hx y hy hxy
  obtain ⟨hxT, hr⟩ := mem_component.mp hx
  have hadj : (domainGraph hloop T).Adj x y := ⟨hxT, hy, hxy⟩
  exact mem_component.mpr ⟨hy, hr.trans hadj.reachable⟩

theorem component_joined (hloop : Loopless E) (T : Finset V) (z : V) :
    Joined E (component hloop T z) := by
  intro x hx y hy
  have hr := (mem_component.mp hx).2.symm.trans (mem_component.mp hy).2
  obtain ⟨w, hw⟩ := hr.exists_isPath
  refine ⟨w.support.tail, ?_⟩
  rw [w.cons_tail_support]
  refine ⟨by rw [List.getLast?_eq_some_getLast w.support_ne_nil, w.getLast_support],
    hw.support_nodup, w.isChain_adj_support.imp (fun _ _ h ↦ h.2.2), ?_⟩
  apply w.isChain_adj_support.induction
  · intro a b hab ha
    exact component_closed hloop T z a ha b hab.2.1 hab.2.2
  · simpa using fun _ : w.support ≠ [] ↦ hx

/-- A nonempty relatively closed part of a joined set must be the whole set. -/
theorem Joined.propagate {C D : Finset V} (hj : Joined E C) (hne : D.Nonempty)
    (hsub : D ⊆ C) (hcl : ClosedIn E C D) : C ⊆ D := by
  obtain ⟨x, hx⟩ := hne
  intro y hy
  obtain ⟨t, hlast, _, htc, htC⟩ := hj x (hsub hx) y hy
  have hstep : (x :: t).IsChain (fun a b ↦ a ∈ D → b ∈ D) :=
    htc.imp_of_mem_imp (fun a b _ hb hab ha ↦ hcl a ha b (htC b hb) hab)
  exact hstep.induction (· ∈ D) _ (fun _ _ hab ha ↦ hab ha) (fun _ ↦ hx) y (List.mem_of_getLast? hlast)

/-- Each component left by deleting `v` has a vertex touching `v`. -/
theorem child_touches [DecidableEq V] {C D : Finset V} {v : V} (hj : Joined E C) (hv : v ∈ C)
    (hne : D.Nonempty) (hsub : D ⊆ C.erase v) (hcl : ClosedIn E (C.erase v) D) :
    ∃ w ∈ D, Adj E w v := by
  by_contra! hn
  have hclosed : ClosedIn E C D := by
    intro x hx y hy hxy
    by_cases hey : y = v
    · subst y
      exact (hn x hx hxy).elim
    · exact hcl x hx y (Finset.mem_erase.mpr ⟨hey, hy⟩) hxy
  have hvD := hj.propagate hne (hsub.trans (Finset.erase_subset v C)) hclosed hv
  exact (Finset.mem_erase.mp (hsub hvD)).1 rfl

/-- Select whole members of a finite family, crossing the size threshold by at most one member. -/
private theorem select_union {ι : Type*} [DecidableEq V] (f : ι → Finset V) (k : ℕ)
    (I : Finset ι) (hsmall : ∀ i ∈ I, (f i).card ≤ k) (hbig : k ≤ (I.biUnion f).card) :
    ∃ J ⊆ I, k ≤ (J.biUnion f).card ∧ (J.biUnion f).card ≤ 2 * k := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.rfl, hbig, by simp⟩
  | insert i I _ ih =>
    by_cases hI : k ≤ (I.biUnion f).card
    · obtain ⟨J, hJI, hlo, hhi⟩ := ih (fun j hj ↦ hsmall j (Finset.mem_insert_of_mem hj)) hI
      exact ⟨J, hJI.trans (Finset.subset_insert i I), hlo, hhi⟩
    · refine ⟨insert i I, Finset.Subset.rfl, hbig, ?_⟩
      rw [Finset.biUnion_insert]
      have hi := hsmall i (Finset.mem_insert_self ..)
      have hu := Finset.card_union_le (f i) (I.biUnion f)
      omega

theorem select_small_components (hloop : Loopless E) {T : Finset V} {k : ℕ} (hbig : k ≤ T.card)
    (hsmall : ∀ z ∈ T, (component hloop T z).card ≤ k) :
    ∃ A ⊆ T, k ≤ A.card ∧ A.card ≤ 2 * k ∧ ClosedIn E T A := by
  classical
  have hu : T.biUnion (component hloop T) = T := by
    apply Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun z _ ↦ component_subset hloop T z)
    exact fun z hz ↦ Finset.mem_biUnion.mpr ⟨z, hz, mem_component_self hloop hz⟩
  obtain ⟨J, _, hlo, hhi⟩ := select_union (component hloop T) k T hsmall (by rwa [hu])
  refine ⟨J.biUnion (component hloop T), Finset.biUnion_subset.mpr (fun z _ ↦ component_subset hloop T z),
    hlo, hhi, ?_⟩
  intro x hx y hy hxy
  obtain ⟨z, hz, hzx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨z, hz, component_closed hloop T z x hzx y hy hxy⟩

end Erdos184.EG.Separator
