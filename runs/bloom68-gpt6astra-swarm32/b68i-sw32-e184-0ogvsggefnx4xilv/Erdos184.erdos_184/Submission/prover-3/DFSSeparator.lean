import Submission.DFSForest

/-!
# A small separator in a bounded-gap search forest

An active set is ancestor-closed.  A deepest vertex with at least `L`
active descendants has child subtrees of order less than `L`.  Greedily
packing some such subtrees produces between `L` and `2 * L` vertices,
whose external neighborhood lies on a chain of at most `L` ancestors.
Deleting the selected vertices leaves the active set ancestor-closed.
-/

namespace DFSPartition

open Function SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The external neighborhood of `S` inside the active vertex set `U`. -/
noncomputable def boundary (U S : Finset V) : Finset V := by
  classical
  exact (U \ S).filter (fun y => ∃ x ∈ S, G.Adj x y)

@[simp] lemma mem_boundary {U S : Finset V} {y : V} :
    y ∈ boundary G U S ↔ y ∈ U ∧ y ∉ S ∧ ∃ x ∈ S, G.Adj x y := by
  classical
  simp [boundary, and_assoc]

open scoped Classical in
/-- Greedily pack small finite sets, with no disjointness assumption needed. -/
lemma exists_biUnion_card_between {I : Type*} (A : Finset I) (B : I → Finset V)
    {L : ℕ} (hL : 0 < L) (hsmall : ∀ i ∈ A, (B i).card < L)
    (hlarge : L ≤ (A.biUnion B).card) :
    ∃ T ⊆ A, L ≤ (T.biUnion B).card ∧ (T.biUnion B).card ≤ 2 * L - 2 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp at hlarge; omega
  | @insert i A hi ih =>
    by_cases hA : L ≤ (A.biUnion B).card
    · obtain ⟨T, hT, hlow, hupp⟩ := ih (fun j hj => hsmall j (Finset.mem_insert_of_mem hj)) hA
      exact ⟨T, hT.trans (Finset.subset_insert _ _), hlow, hupp⟩
    · refine ⟨insert i A, Finset.Subset.rfl, hlarge, ?_⟩
      rw [Finset.biUnion_insert]
      have hcard := Finset.card_union_le (B i) (A.biUnion B)
      have hi' := hsmall i (Finset.mem_insert_self _ _)
      omega

namespace ParentForest

variable {G} (F : ParentForest G)

/-- Every ancestor of an active vertex is active. -/
def Closed (U : Finset V) : Prop :=
  ∀ ⦃a x⦄, x ∈ U → F.Ancestor a x → a ∈ U

/-- `S` contains every active descendant of each of its vertices. -/
def DownClosed (U S : Finset V) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ U → F.Ancestor x y → y ∈ S

noncomputable def descendants (U : Finset V) (v : V) : Finset V := by
  classical
  exact U.filter (F.Ancestor v)

@[simp] lemma mem_descendants {U : Finset V} {v x : V} :
    x ∈ F.descendants U v ↔ x ∈ U ∧ F.Ancestor v x := by
  classical
  simp [descendants]

lemma descendants_subset (U : Finset V) (v : V) : F.descendants U v ⊆ U := by
  intro x hx
  exact (F.mem_descendants.mp hx).1

lemma descendants_nonempty {U : Finset V} {v : V} (hv : v ∈ U) :
    (F.descendants U v).Nonempty :=
  ⟨v, F.mem_descendants.mpr ⟨hv, F.ancestor_refl v⟩⟩

lemma descendants_downClosed (U : Finset V) (v : V) :
    F.DownClosed U (F.descendants U v) := by
  intro x y hx hy hxy
  exact F.mem_descendants.mpr ⟨hy, F.ancestor_trans (F.mem_descendants.mp hx).2 hxy⟩

open scoped Classical in
lemma biUnion_descendants_downClosed (U T : Finset V) :
    F.DownClosed U (T.biUnion (F.descendants U)) := by
  classical
  intro x y hx hy hxy
  obtain ⟨c, hc, hcx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨c, hc, F.descendants_downClosed U c hcx hy hxy⟩

open scoped Classical in
lemma closed_sdiff {U S : Finset V} (hU : F.Closed U) (hS : F.DownClosed U S) :
    F.Closed (U \ S) := by
  classical
  intro a x hx hax
  obtain ⟨hxU, hxS⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨hU hxU hax, fun ha => hxS (hS ha hxU hax)⟩

/-- The first `L` ancestors, allowing repetitions after reaching a root. -/
noncomputable def nearAncestors (L : ℕ) (v : V) : Finset V := by
  classical
  exact (Finset.range L).image (fun i => F.parent^[i] v)

lemma card_nearAncestors_le (L : ℕ) (v : V) : (F.nearAncestors L v).card ≤ L := by
  classical
  exact (Finset.card_image_le).trans (by simp)

lemma mem_nearAncestors {L : ℕ} {a v : V} (ha : F.Ancestor a v)
    (hd : F.depth v - F.depth a < L) : a ∈ F.nearAncestors L v := by
  classical
  exact Finset.mem_image.mpr ⟨F.depth v - F.depth a, Finset.mem_range.mpr hd,
    F.iterate_depth_sub_of_ancestor ha⟩

/-- Boundary vertices of a downward-closed bunch of branches below `v`
are among the last `L` ancestors of `v`. -/
lemma boundary_subset_nearAncestors {L : ℕ}
    (hcomp : ∀ x y, G.Adj x y → F.Ancestor x y ∨ F.Ancestor y x)
    (hgap : ∀ {a x}, G.Adj a x → F.Ancestor a x → F.depth x - F.depth a < L)
    {U S : Finset V} {v : V} (hdown : F.DownClosed U S)
    (hanc : ∀ x ∈ S, F.Ancestor v x)
    (hpath : ∀ x ∈ S, ∀ y ∈ U, F.Ancestor y x → F.depth v < F.depth y → y ∈ S) :
    boundary G U S ⊆ F.nearAncestors L v := by
  intro y hy
  obtain ⟨hyU, hyS, x, hx, hxy⟩ := (mem_boundary G).mp hy
  have hyx : F.Ancestor y x := by
    rcases hcomp x y hxy with h | h
    · exact (hyS (hdown hx hyU h)).elim
    · exact h
  have hyv : F.depth y ≤ F.depth v := by
    by_contra h
    exact hyS (hpath x hx y hyU hyx (by omega))
  have hxv := hanc x hx
  have hvx := F.ancestor_depth_le hxv
  have hshort := hgap hxy.symm hyx
  exact F.mem_nearAncestors (F.ancestor_of_common_descendant hyx hxv hyv) (by omega)

noncomputable def children (U : Finset V) (v : V) : Finset V := by
  classical
  exact U.filter (fun c => F.Ancestor v c ∧ F.depth c = F.depth v + 1)

@[simp] lemma mem_children {U : Finset V} {v c : V} :
    c ∈ F.children U v ↔ c ∈ U ∧ F.Ancestor v c ∧ F.depth c = F.depth v + 1 := by
  classical
  simp [children]

lemma exists_child_ancestor {U : Finset V} (hU : F.Closed U) {v x : V}
    (hx : x ∈ F.descendants U v) (hne : x ≠ v) :
    ∃ c ∈ F.children U v, x ∈ F.descendants U c := by
  obtain ⟨hxU, hvx⟩ := F.mem_descendants.mp hx
  have hd := F.ancestor_depth_lt_of_ne hvx (Ne.symm hne)
  let c := F.parent^[F.depth x - (F.depth v + 1)] x
  have hcx : F.Ancestor c x := ⟨_, rfl⟩
  have hcdep : F.depth c = F.depth v + 1 := by
    dsimp [c]
    rw [F.depth_iterate]
    omega
  have hvc : F.Ancestor v c := F.ancestor_of_common_descendant hvx hcx (by omega)
  exact ⟨c, F.mem_children.mpr ⟨hU hxU hcx, hvc, hcdep⟩,
    F.mem_descendants.mpr ⟨hxU, hcx⟩⟩

open scoped Classical in
lemma descendants_subset_insert_biUnion_children {U : Finset V} (hU : F.Closed U) (v : V) :
    F.descendants U v ⊆ insert v ((F.children U v).biUnion (F.descendants U)) := by
  classical
  intro x hx
  by_cases h : x = v
  · exact Finset.mem_insert.mpr (Or.inl h)
  · obtain ⟨c, hc, hcx⟩ := F.exists_child_ancestor hU hx h
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨c, hc, hcx⟩))

lemma boundary_descendants_le {L : ℕ}
    (hcomp : ∀ x y, G.Adj x y → F.Ancestor x y ∨ F.Ancestor y x)
    (hgap : ∀ {a x}, G.Adj a x → F.Ancestor a x → F.depth x - F.depth a < L)
    (U : Finset V) (v : V) : (boundary G U (F.descendants U v)).card ≤ L := by
  apply (Finset.card_le_card (F.boundary_subset_nearAncestors hcomp hgap
    (F.descendants_downClosed U v) (fun _ hx => (F.mem_descendants.mp hx).2) ?_)).trans
    (F.card_nearAncestors_le L v)
  intro x hx y hy hyx hdy
  exact F.mem_descendants.mpr ⟨hy, F.ancestor_of_common_descendant
    (F.mem_descendants.mp hx).2 hyx (by omega)⟩

open scoped Classical in
lemma boundary_biUnion_children_le {L : ℕ}
    (hcomp : ∀ x y, G.Adj x y → F.Ancestor x y ∨ F.Ancestor y x)
    (hgap : ∀ {a x}, G.Adj a x → F.Ancestor a x → F.depth x - F.depth a < L)
    {U T : Finset V} {v : V} (hT : T ⊆ F.children U v) :
    (boundary G U (T.biUnion (F.descendants U))).card ≤ L := by
  classical
  apply (Finset.card_le_card (F.boundary_subset_nearAncestors hcomp hgap
    (F.biUnion_descendants_downClosed U T) (v := v) ?_ ?_)).trans
    (F.card_nearAncestors_le L v)
  · intro x hx
    obtain ⟨c, hc, hcx⟩ := Finset.mem_biUnion.mp hx
    exact F.ancestor_trans (F.mem_children.mp (hT hc)).2.1 (F.mem_descendants.mp hcx).2
  · intro x hx y hy hyx hdy
    obtain ⟨c, hc, hcx⟩ := Finset.mem_biUnion.mp hx
    have hcd := (F.mem_children.mp (hT hc)).2.2
    exact Finset.mem_biUnion.mpr ⟨c, hc, F.mem_descendants.mpr ⟨hy,
      F.ancestor_of_common_descendant (F.mem_descendants.mp hcx).2 hyx (by omega)⟩⟩

/-- A whole rooted component has no external neighbors. -/
lemma boundary_root_descendants_eq_empty
    (hcomp : ∀ x y, G.Adj x y → F.Ancestor x y ∨ F.Ancestor y x)
    (U : Finset V) {r : V} (hr : F.depth r = 0) :
    boundary G U (F.descendants U r) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hyU, hyS, x, hx, hxy⟩ := (mem_boundary G).mp hy
  apply hyS
  apply F.mem_descendants.mpr
  refine ⟨hyU, ?_⟩
  have hrx := (F.mem_descendants.mp hx).2
  rcases hcomp x y hxy with h | h
  · exact F.ancestor_trans hrx h
  · exact F.ancestor_of_common_descendant hrx h (by omega)

/-- **Abstract search-forest separator.**  For every nonempty ancestor-closed
active set, one can remove a nonempty downward-closed set of at most `2L`
vertices, with at most `L` external neighbors and no more neighbors than
removed vertices.  Only comparability and an edge-depth-gap bound are needed. -/
theorem exists_separator {L : ℕ} (hL : 0 < L)
    (hcomp : ∀ x y, G.Adj x y → F.Ancestor x y ∨ F.Ancestor y x)
    (hgap : ∀ {a x}, G.Adj a x → F.Ancestor a x → F.depth x - F.depth a < L)
    {U : Finset V} (hU : F.Closed U) (hne : U.Nonempty) :
    ∃ S : Finset V, S ⊆ U ∧ S.Nonempty ∧ F.DownClosed U S ∧
      S.card ≤ 2 * L ∧ (boundary G U S).card ≤ L ∧ (boundary G U S).card ≤ S.card := by
  classical
  let A := U.filter (fun v => L ≤ (F.descendants U v).card)
  by_cases hA : A.Nonempty
  · obtain ⟨v, hvA, hmax⟩ := A.exists_max_image F.depth hA
    obtain ⟨hvU, hvlarge⟩ := Finset.mem_filter.mp hvA
    have hchild : ∀ c ∈ F.children U v, (F.descendants U c).card < L := by
      intro c hc
      obtain ⟨hcU, hvc, hcdep⟩ := F.mem_children.mp hc
      by_contra h
      have hcA : c ∈ A := Finset.mem_filter.mpr ⟨hcU, by omega⟩
      have := hmax c hcA
      omega
    by_cases heq : (F.descendants U v).card = L
    · refine ⟨F.descendants U v, F.descendants_subset U v,
        F.descendants_nonempty hvU, F.descendants_downClosed U v, by omega, ?_, ?_⟩
      · exact F.boundary_descendants_le hcomp hgap U v
      · rw [heq]
        exact F.boundary_descendants_le hcomp hgap U v
    · have hbig : L ≤ ((F.children U v).biUnion (F.descendants U)).card := by
        have hc := Finset.card_le_card (F.descendants_subset_insert_biUnion_children hU v)
        have hi := Finset.card_insert_le v ((F.children U v).biUnion (F.descendants U))
        omega
      obtain ⟨T, hT, hlow, hupp⟩ := exists_biUnion_card_between (F.children U v)
        (F.descendants U) hL hchild hbig
      have hb := F.boundary_biUnion_children_le hcomp hgap hT
      refine ⟨T.biUnion (F.descendants U), ?_, Finset.card_pos.mp (by omega),
        F.biUnion_descendants_downClosed U T, by omega, hb, hb.trans hlow⟩
      intro x hx
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hx
      exact (F.mem_descendants.mp hc).1
  · obtain ⟨w, hw⟩ := hne
    let r := F.parent^[F.depth w] w
    have hrw : F.Ancestor r w := ⟨_, rfl⟩
    have hrU := hU hw hrw
    have hrzero : F.depth r = 0 := by simp [r, F.depth_iterate]
    have hrsmall : (F.descendants U r).card < L := by
      by_contra h
      exact hA ⟨r, Finset.mem_filter.mpr ⟨hrU, by omega⟩⟩
    have hb := F.boundary_root_descendants_eq_empty hcomp U hrzero
    refine ⟨F.descendants U r, F.descendants_subset U r, F.descendants_nonempty hrU,
      F.descendants_downClosed U r, by omega, ?_, ?_⟩ <;> simp [hb]

end ParentForest
end DFSPartition
