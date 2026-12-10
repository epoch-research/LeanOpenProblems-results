import Submission.PhysicalPathCover

/-!
# Legal rotations and merges of physical open forests

A rotation deletes one actual spoke and replaces it with a spoke at the moving
terminal. A separating-edge argument chooses the correct spoke on the same
path, and works equally when the helper is on a different path. A merge adds
two spokes through a previously isolated helper between distinct components.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open SimpleGraph
open scoped BigOperators Classical

namespace PhysicalPathCover

variable {T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

/-- Replace the attachment `z` of helper `v` by endpoint `e`. -/
def rotateTable (A : U → Finset T) (v : U) (e z : T) : U → Finset T :=
  Function.update A v (insert e ((A v).erase z))

/-- Insert a new two-spoke connector at an unused helper. -/
def mergeTable (A : U → Finset T) (v : U) (e f : T) : U → Finset T :=
  Function.update A v {e, f}

namespace State

variable {M : Matching T} {B : T → U → Prop}

lemma attachment_not_endpoint (s : State M B) {v : U} {z : T} (hz : z ∈ s.val v) :
    z ∉ s.endpoints := fun he => mem_endpoints.mp he v hz

lemma rotation_pair (s : State M B) {e z : T} {v : U}
    (he : e ∈ s.endpoints) (hz : z ∈ s.val v) :
    (insert e ((s.val v).erase z)).card = 2 := by
  have hen := mem_endpoints.mp he v
  have hpair := s.pair (s.used_of_attachment hz)
  rw [Finset.card_insert_of_notMem (by simp [hen]), Finset.card_erase_of_mem hz, hpair]

lemma rotation_disjoint (s : State M B) {e z : T} {v : U}
    (he : e ∈ s.endpoints) :
    ∀ t w w', t ∈ rotateTable s.val v e z w →
      t ∈ rotateTable s.val v e z w' → w = w' := by
  intro t w w' hw hw'
  by_cases ht : t = e
  · subst t
    have h₁ : w = v := by
      by_contra h
      simp [rotateTable, h, mem_endpoints.mp he w] at hw
    have h₂ : w' = v := by
      by_contra h
      simp [rotateTable, h, mem_endpoints.mp he w'] at hw'
    exact h₁.trans h₂.symm
  · have old : ∀ w, t ∈ rotateTable s.val v e z w → t ∈ s.val w := by
      intro w hw
      by_cases h : w = v
      · subst w
        exact (by simpa [rotateTable, ht] using hw : t ≠ z ∧ t ∈ s.val v).2
      · simpa [rotateTable, h] using hw
    exact s.property.disjoint t w w' (old w hw) (old w' hw')

lemma rotation_incidence (s : State M B) {e z : T} {v : U} (hb : B e v) :
    ∀ w t, t ∈ rotateTable s.val v e z w → B t w := by
  intro w t ht
  by_cases h : w = v
  · subst w
    simp only [rotateTable, Function.update_self, Finset.mem_insert, Finset.mem_erase] at ht
    rcases ht with rfl | ⟨_, ht⟩
    · exact hb
    · exact s.property.incidence v t ht
  · exact s.property.incidence w t (by simpa [rotateTable, h] using ht)

/-- The attachment update is exactly deletion of one physical edge followed
by addition of the moving endpoint's spoke. -/
theorem rotation_graph (s : State M B) {e z : T} {v : U}
    (he : e ∈ s.endpoints) (hz : z ∈ s.val v) :
    M.graph (rotateTable s.val v e z) =
      s.graph.deleteEdges {s(Sum.inr v, Sum.inl z)} ⊔
        edge (Sum.inl e) (Sum.inr v) := by
  have hen := mem_endpoints.mp he
  have hez : e ≠ z := fun h => hen v (h ▸ hz)
  ext x y
  cases x <;> cases y <;>
    simp [Matching.graph, rotateTable, Function.update_apply, deleteEdges_adj,
      edge_adj, eq_comm] <;> grind

/-- A correct old attachment can always be exposed. The same-path case cuts
the first spoke on the unique path from the helper to the endpoint. -/
theorem exists_rotation_attachment (s : State M B) {e : T} {v : U}
    (hv : v ∈ s.used) :
    ∃ z ∈ s.val v,
      ¬(s.graph.deleteEdges {s(Sum.inr v, Sum.inl z)}).Reachable (.inl e) (.inr v) := by
  by_cases hr : s.graph.Reachable (.inr v) (.inl e)
  · obtain ⟨z, hz, hsep⟩ := exists_separating_neighbor s.property.acyclic
      (by simp : (Sum.inr v : Sum T U) ≠ .inl e) hr
    cases z with
    | inl z => exact ⟨z, hz, hsep⟩
    | inr w => exact (M.graph_uu s.val v w hz).elim
  · obtain ⟨z, hz⟩ := mem_used.mp hv
    exact ⟨z, hz, fun h => hr (h.mono (SimpleGraph.deleteEdges_le _)).symm⟩

/-- A legal physical rotation. All graph constraints are proved from a
separating spoke and input incidence, not supplied as abstract invariants. -/
def rotate (s : State M B) (e : T) (he : e ∈ s.endpoints) (v : U)
    (hb : B e v) (z : T) (hz : z ∈ s.val v)
    (hsep : ¬(s.graph.deleteEdges {s(Sum.inr v, Sum.inl z)}).Reachable (.inl e) (.inr v)) :
    State M B :=
  ⟨rotateTable s.val v e z, {
    pair := by
      intro w
      by_cases hw : w = v
      · subst w
        exact Or.inr (by simpa [rotateTable] using s.rotation_pair he hz)
      · simpa [rotateTable, hw] using s.property.pair w
    disjoint := s.rotation_disjoint he
    incidence := s.rotation_incidence hb
    acyclic := by
      rw [s.rotation_graph he hz]
      exact (s.property.acyclic.anti (SimpleGraph.deleteEdges_le _)).sup_edge_of_not_reachable hsep
  }⟩

/-- The set of used *physical* helpers is unchanged. -/
theorem rotation_used (s : State M B) {e z : T} {v : U}
    (_he : e ∈ s.endpoints) (hz : z ∈ s.val v) :
    PhysicalPathCover.used (rotateTable s.val v e z) = s.used := by
  ext w
  simp only [mem_used]
  by_cases hw : w = v
  · subst w
    simp [rotateTable, (mem_used.mp (s.used_of_attachment hz))]
  · simp [rotateTable, hw]

/-- Exactly one endpoint changes, regardless of how component membership
changes in a rotation. -/
theorem rotation_endpoints (s : State M B) {e z : T} {v : U}
    (he : e ∈ s.endpoints) (hz : z ∈ s.val v) :
    PhysicalPathCover.endpoints (rotateTable s.val v e z) =
      insert z (s.endpoints.erase e) := by
  have hen := mem_endpoints.mp he
  have hez : e ≠ z := fun h => hen v (h ▸ hz)
  ext t
  by_cases hte : t = e
  · subst t
    simp only [mem_endpoints, Finset.mem_insert, Finset.mem_erase]
    simp [hez, show ¬(∀ w, e ∉ rotateTable s.val v e z w) from
      fun h => h v (by simp [rotateTable])]
  · by_cases htz : t = z
    · subst t
      simp only [mem_endpoints, Finset.mem_insert, true_or, iff_true]
      intro w hw
      by_cases hwv : w = v
      · subst w
        simp [rotateTable, hez.symm] at hw
      · have hold : z ∈ s.val w := by simpa [rotateTable, hwv] using hw
        exact hwv (s.property.disjoint z w v hold hz)
    · simp only [mem_endpoints, Finset.mem_insert, Finset.mem_erase, ne_eq, htz, hte,
        false_or, not_false_eq_true, true_and]
      apply forall_congr'
      intro w
      by_cases hw : w = v <;> simp [rotateTable, hw, hte, htz]

/-- An unused helper is genuinely isolated, so cannot be reached from a
terminal before a merge. -/
lemma not_reachable_unused (s : State M B) {v : U} (hv : v ∉ s.used) (t : T) :
    ¬s.graph.Reachable (.inl t) (.inr v) := by
  intro hr
  have hpos := hr.degree_pos_right (by simp : (Sum.inl t : Sum T U) ≠ .inr v)
  rw [(s.helper_degree_zero v).mpr hv] at hpos
  omega

lemma unused_row (s : State M B) {v : U} (hv : v ∉ s.used) : s.val v = ∅ := by
  simpa [Finset.not_nonempty_iff_eq_empty] using hv

lemma merge_disjoint (s : State M B) {e f : T} {v : U}
    (he : e ∈ s.endpoints) (hf : f ∈ s.endpoints) :
    ∀ t w w', t ∈ mergeTable s.val v e f w →
      t ∈ mergeTable s.val v e f w' → w = w' := by
  intro t w w' hw hw'
  by_cases hwv : w = v
  · subst w
    by_cases hwv' : w' = v
    · exact hwv'.symm
    · have hold : t ∈ s.val w' := by simpa [mergeTable, hwv'] using hw'
      simp only [mergeTable, Function.update_self, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (mem_endpoints.mp he w' hold).elim
      · exact (mem_endpoints.mp hf w' hold).elim
  · by_cases hwv' : w' = v
    · subst w'
      have hold : t ∈ s.val w := by simpa [mergeTable, hwv] using hw
      simp only [mergeTable, Function.update_self, Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with rfl | rfl
      · exact (mem_endpoints.mp he w hold).elim
      · exact (mem_endpoints.mp hf w hold).elim
    · exact s.property.disjoint t w w'
        (by simpa [mergeTable, hwv] using hw) (by simpa [mergeTable, hwv'] using hw')

lemma merge_incidence (s : State M B) {e f : T} {v : U} (he : B e v) (hf : B f v) :
    ∀ w t, t ∈ mergeTable s.val v e f w → B t w := by
  intro w t ht
  by_cases hw : w = v
  · subst w
    simp only [mergeTable, Function.update_self, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact he
    · exact hf
  · exact s.property.incidence w t (by simpa [mergeTable, hw] using ht)

/-- Expansion of the new connector adds exactly the two physical spokes. -/
theorem merge_graph (s : State M B) {e f : T} {v : U} (hv : v ∉ s.used) :
    M.graph (mergeTable s.val v e f) =
      (s.graph ⊔ edge (Sum.inl e) (Sum.inr v)) ⊔ edge (Sum.inl f) (Sum.inr v) := by
  have hrow := s.unused_row hv
  ext x y
  cases x <;> cases y <;>
    simp [Matching.graph, mergeTable, Function.update_apply, edge_adj, eq_comm] <;> grind

/-- Merge two endpoint components by means of an unused physical helper.
The connectivity hypothesis is in the original expanded graph. -/
def merge (s : State M B) (e f : T) (he : e ∈ s.endpoints) (hf : f ∈ s.endpoints)
    (v : U) (hv : v ∉ s.used) (hbe : B e v) (hbf : B f v)
    (hsep : ¬s.graph.Reachable (.inl e) (.inl f)) : State M B :=
  ⟨mergeTable s.val v e f, {
    pair := by
      intro w
      by_cases hw : w = v
      · subst w
        have hef : e ≠ f := fun h => hsep (h ▸ SimpleGraph.Reachable.rfl)
        exact Or.inr (by simp [mergeTable, hef])
      · simpa [mergeTable, hw] using s.property.pair w
    disjoint := s.merge_disjoint he hf
    incidence := s.merge_incidence hbe hbf
    acyclic := by
      rw [s.merge_graph hv]
      have h₁ := s.property.acyclic.sup_edge_of_not_reachable (s.not_reachable_unused hv e)
      apply h₁.sup_edge_of_not_reachable
      exact not_reachable_sup_edge (fun h => hsep h.symm)
        (s.not_reachable_unused hv f) (s.not_reachable_unused hv f)
  }⟩

/-- A merge uses exactly one new helper. -/
theorem merge_used (s : State M B) (e f : T) (v : U) :
    PhysicalPathCover.used (mergeTable s.val v e f) = insert v s.used := by
  ext w
  simp only [mem_used, Finset.mem_insert]
  by_cases hw : w = v <;> simp [mergeTable, hw]

/-- A merge removes precisely its two old endpoint vertices. -/
theorem merge_endpoints (s : State M B) {e f : T} {v : U} (hv : v ∉ s.used) :
    PhysicalPathCover.endpoints (mergeTable s.val v e f) = s.endpoints \ {e, f} := by
  have hrow := s.unused_row hv
  ext t
  simp only [Finset.mem_sdiff, mem_endpoints, Finset.mem_insert, Finset.mem_singleton]
  by_cases hte : t = e
  · subst t
    simp only [true_or, not_true_eq_false, and_false, iff_false, not_forall,
      Classical.not_not]
    exact ⟨v, by simp [mergeTable]⟩
  · by_cases htf : t = f
    · subst t
      simp only [or_true, not_true_eq_false, and_false, iff_false, not_forall,
        Classical.not_not]
      exact ⟨v, by simp [mergeTable]⟩
    · simp only [hte, htf, false_or, not_false_eq_true, and_true]
      apply forall_congr'
      intro w
      by_cases hw : w = v <;> simp [mergeTable, hw, hrow, hte, htf]

/-- The physical merge decreases the actual number of path components by one. -/
theorem merge_pathCount (s : State M B) (e f : T) (he : e ∈ s.endpoints)
    (hf : f ∈ s.endpoints) (v : U) (hv : v ∉ s.used) (hbe : B e v) (hbf : B f v)
    (hsep : ¬s.graph.Reachable (.inl e) (.inl f)) :
    (s.merge e f he hf v hv hbe hbf hsep).representatives.card + 1 =
      s.representatives.card := by
  have h₁ := s.helper_count
  have h₂ := (s.merge e f he hf v hv hbe hbf hsep).helper_count
  have hu : (s.merge e f he hf v hv hbe hbf hsep).used = insert v s.used :=
    s.merge_used e f v
  rw [hu, Finset.card_insert_of_notMem hv] at h₂
  omega

end State

/-- The step relation records an exact physical spoke exchange. Its target is
already a proved admissible forest; no rotation hypothesis is assumed. -/
def Rotation {M : Matching T} {B : T → U → Prop}
    (q q' : State M B × T) : Prop :=
  q.2 ∈ q.1.endpoints ∧ ∃ v, q'.2 ∈ q.1.val v ∧ B q.2 v ∧
    q'.1.val = rotateTable q.1.val v q.2 q'.2

/-- All abstract rotation fields are theorems of physical graph surgery. -/
noncomputable def rotations (M : Matching T) (B : T → U → Prop) :
    PathCoverCounting.Rotations (coverSystem M B) where
  step := Rotation
  source_endpoint := fun h => h.1
  used_preserved := by
    rintro q q' ⟨he, v, hz, _, ht⟩
    change PhysicalPathCover.used q'.1.val = q.1.used
    rw [ht]
    exact q.1.rotation_used he hz
  paths_preserved := by
    rintro q q' ⟨he, v, hz, _, ht⟩
    apply (coverSystem M B).pathCount_eq_of_used_eq
    change PhysicalPathCover.used q'.1.val = q.1.used
    rw [ht]
    exact q.1.rotation_used he hz
  fresh := by
    rintro q q' ⟨_, v, hz, _, _⟩
    exact q.1.attachment_not_endpoint hz
  endpoints_replace := by
    rintro q q' ⟨he, v, hz, _, ht⟩
    change PhysicalPathCover.endpoints q'.1.val = insert q'.2 (q.1.endpoints.erase q.2)
    rw [ht]
    exact q.1.rotation_endpoints he hz
  change_exposes := by
    rintro q q' ⟨_, v, hz, _, ht⟩ w _ hchange
    change q'.2 ∈ q.1.val w
    by_cases hw : w = v
    · simpa [hw] using hz
    · apply False.elim
      apply hchange
      change q.1.val w = q'.1.val w
      rw [ht]
      simp [rotateTable, hw]
  rotate := by
    intro s e he v hv hb
    obtain ⟨z, hz, hsep⟩ := s.exists_rotation_attachment hv
    exact ⟨(s.rotate e he v hb z hz hsep, z), ⟨he, v, hz, hb, rfl⟩, hz⟩

/-- Distinct abstract path labels are distinct actual components, so an unused
common neighbor supplies a legal merge of smaller path count. -/
theorem mergeProperty (M : Matching T) (B : T → U → Prop) :
    PathCoverCounting.MergeProperty (coverSystem M B) := by
  intro s e he f hf hpaths v hv hbe hbf
  have hsep : ¬s.graph.Reachable (.inl e) (.inl f) :=
    fun hr => hpaths (s.path_eq_of_reachable hr)
  have hv' : v ∉ s.used := ((coverSystem M B).mem_unused.mp hv).2
  refine ⟨s.merge e f he hf v hv' hbe hbf hsep, ?_⟩
  have h := s.merge_pathCount e f he hf v hv' hbe hbf hsep
  change (s.merge e f he hf v hv' hbe hbf hsep).representatives.card < s.representatives.card
  omega

end PhysicalPathCover
