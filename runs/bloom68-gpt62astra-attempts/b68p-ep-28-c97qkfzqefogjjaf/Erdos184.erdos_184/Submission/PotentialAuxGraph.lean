import Submission.Basic

/-! # Finite graph operations for the weighted rotation descent

Restriction to the closed neighborhood of `A` preserves every incidence at
`A`. Thus a local retirement there gives an honest vertex deletion in the
ambient graph. For cycles we only need one removed incidence per vertex.
-/

namespace EG.Potential

variable {V : Type*} [DecidableEq V] {U A X : Finset V} {E F : ES V}

omit [DecidableEq V] in
theorem good_subset (hG : Good U E) (h : F ⊆ E) : Good U F :=
  fun a b hab => hG a b (h hab)

theorem good_sdiff (hG : Good U E) (F : ES V) : Good U (E \ F) :=
  good_subset hG Finset.sdiff_subset

theorem good_after_retire (hG : Good U E)
    (h : ∀ a b : V, s(a,b) ∈ E \ F → a ∉ X ∧ b ∉ X) : Good (U \ X) (E \ F) := by
  intro a b hab
  obtain ⟨hne, ha, hb⟩ := hG a b (Finset.mem_sdiff.mp hab).1
  exact ⟨hne, Finset.mem_sdiff.mpr ⟨ha, (h a b hab).1⟩, Finset.mem_sdiff.mpr ⟨hb, (h a b hab).2⟩⟩

omit [DecidableEq V] in
theorem vertices_nonempty (hG : Good U E) (h : E.Nonempty) : U.Nonempty := by
  obtain ⟨a, b, hab⟩ := Sym2.exists.mp h
  exact ⟨a, (hG _ _ hab).2.1⟩

/-- The map from neighbors of `v` to incident edges is a bijection. -/
theorem card_nb (hG : Good U E) (v : V) : (nb U E v).card = deg E v := by
  refine Finset.card_bij (fun x _ => s(v,x)) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, Sym2.mem_mk_left _ _⟩
  · intro x _ y _ heq
    rcases Sym2.eq_iff.mp heq with h | h <;> grind
  · intro e he
    obtain ⟨he, hv⟩ := Finset.mem_filter.mp he
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hv
    exact ⟨x, Finset.mem_filter.mpr ⟨(hG _ _ he).2.2, he⟩, rfl⟩

theorem deg_mono (h : F ⊆ E) (v : V) : deg F v ≤ deg E v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem deg_drop (hF : F ⊆ E) {e : Sym2 V} (he : e ∈ F) {v : V} (hv : v ∈ e) :
    deg (E \ F) v < deg E v := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ Finset.sdiff_subset)).mpr
  exact ⟨e, Finset.mem_filter.mpr ⟨hF he, hv⟩,
    fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 he⟩

/-- Each vertex in a circular word has an outgoing incidence, including
its last vertex (which is joined to the first). -/
theorem ring_incident {w : List V} {v : V} (hv : v ∈ w.toFinset) :
    ∃ x, s(v,x) ∈ (ring w).toFinset := by
  have aux (a b : V) (l : List V) (hm : v ∈ b :: l) :
      ∃ x, s(v,x) ∈ links ((b :: l) ++ [a]) := by
    induction l generalizing b with
    | nil =>
      obtain rfl := List.mem_singleton.mp hm
      exact ⟨a, by simp [links]⟩
    | cons c l ih =>
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨c, by simp [links]⟩
      · obtain ⟨x, hx⟩ := ih c hm
        exact ⟨x, List.mem_cons_of_mem _ hx⟩
  cases w with
  | nil => simp at hv
  | cons a l =>
    obtain ⟨x, hx⟩ := aux a a l (List.mem_toFinset.mp hv)
    exact ⟨x, List.mem_toFinset.mpr hx⟩

theorem ring_supported (hG : Good U E) {w : List V} (hw : (ring w).toFinset ⊆ E) :
    w.toFinset ⊆ U := by
  intro v hv
  obtain ⟨x, hx⟩ := ring_incident hv
  exact (hG v x (hw hx)).2.1

/-- Partition an arbitrary simple edge set into singletons. -/
theorem part_singles (hG : Good U E) : Part E E.card := by
  induction E using Finset.induction_on with
  | empty => exact Part.empty
  | insert e E he ih =>
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hne := (hG a b (Finset.mem_insert_self ..)).1
      have hp := ih (good_subset hG (Finset.subset_insert _ _))
      simpa only [Finset.singleton_union, Finset.card_insert_of_notMem he, Nat.add_comm 1] using
        Part.union (Finset.disjoint_singleton_left.mpr he) (Part.edge a b hne) hp

/-- Glue a partial retirement and a partition of its residual edges. -/
theorem part_glue {k l : ℕ} (hf : F ⊆ E) (hp : Part F k) (hq : Part (E \ F) l) :
    Part E (k+l) := by
  simpa only [Finset.union_sdiff_of_subset hf] using Part.union Finset.disjoint_sdiff hp hq

/-- Remove all incidences at just one vertex. The cardinality of `F` in
this operation is definitionally the degree. -/
theorem retire_one (hG : Good U E) (v : V) :
    ∃ F ⊆ E, Part F (deg E v) ∧ Good (U \ {v}) (E \ F) := by
  let F := E.filter (fun e => v ∈ e)
  have hF : F ⊆ E := Finset.filter_subset ..
  refine ⟨F, hF, part_singles (good_subset hG hF), good_after_retire hG ?_⟩
  intro a b hab
  obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp hab
  have hv : v ∉ s(a,b) := fun h => hn (Finset.mem_filter.mpr ⟨he,h⟩)
  constructor
  · intro h
    obtain rfl := Finset.mem_singleton.mp h
    exact hv (Sym2.mem_mk_left ..)
  · intro h
    obtain rfl := Finset.mem_singleton.mp h
    exact hv (Sym2.mem_mk_right ..)

/-- The induced subproblem used by the local-retirement step. -/
def closedNb (U : Finset V) (E : ES V) (A : Finset V) : Finset V := A ∪ A.biUnion (nb U E)

theorem subset_closedNb : A ⊆ closedNb U E A := Finset.subset_union_left

theorem inside_subset (E : ES V) (S : Finset V) : inside E S ⊆ E := Finset.filter_subset ..

theorem good_inside (hG : Good U E) (S : Finset V) : Good S (inside E S) := by
  intro a b hab
  obtain ⟨he, hs⟩ := Finset.mem_filter.mp hab
  exact ⟨(hG _ _ he).1, hs (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)),
    hs (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right ..))⟩

theorem incident_inside (hG : Good U E) {v : V} (hv : v ∈ A) {e : Sym2 V} (he : e ∈ E)
    (hi : v ∈ e) : e ∈ inside E (closedNb U E A) := by
  obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hi
  refine Finset.mem_filter.mpr ⟨he, ?_⟩
  intro y hy
  rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hy) with rfl | rfl
  · exact subset_closedNb hv
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨v, hv, Finset.mem_filter.mpr ⟨(hG _ _ he).2.2, he⟩⟩)

theorem deg_inside (hG : Good U E) {v : V} (hv : v ∈ A) :
    deg (inside E (closedNb U E A)) v = deg E v := by
  apply le_antisymm (deg_mono (inside_subset ..) v)
  apply Finset.card_le_card
  intro e he
  obtain ⟨he, hi⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨incident_inside hG hv he hi, hi⟩

/-- Retiring `X ⊆ A` inside the closed neighborhood retires `X` globally. -/
theorem good_after_local (hG : Good U E) (hXA : X ⊆ A)
    (h : ∀ a b : V, s(a,b) ∈ inside E (closedNb U E A) \ F → a ∉ X ∧ b ∉ X) :
    Good (U \ X) (E \ F) := by
  apply good_after_retire hG
  intro a b hab
  obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp hab
  constructor
  · intro ha
    exact (h a b (Finset.mem_sdiff.mpr
      ⟨incident_inside hG (hXA ha) he (Sym2.mem_mk_left ..), hn⟩)).1 ha
  · intro hb
    exact (h a b (Finset.mem_sdiff.mpr
      ⟨incident_inside hG (hXA hb) he (Sym2.mem_mk_right ..), hn⟩)).2 hb

end EG.Potential
