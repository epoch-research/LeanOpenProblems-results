import Submission.PhysicalPathForest

/-!
# Physical open covers of a mandatory matching

Terminals and helpers occupy disjoint summands of `Sum T U`. The input is a
fixed-point-free involution on the finite terminal type, and a terminal-helper
incidence relation. A state is a finite attachment table; every nonempty row
has two distinct terminals, rows are disjoint, all spokes respect incidence,
and the graph consisting of the matching and those spokes is acyclic.
-/

open SimpleGraph
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace PhysicalPathCover

variable {T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

/-- An unoriented perfect matching, specified by the partner involution. -/
structure Matching (T : Type*) where
  mate : T → T
  involutive : Function.Involutive mate
  fixedPointFree : ∀ t, mate t ≠ t

namespace Matching

variable (M : Matching T)

lemma mate_eq_iff (t t' : T) : M.mate t = t' ↔ M.mate t' = t := by
  constructor <;> intro h
  · rw [← h, M.involutive]
  · rw [← h, M.involutive]

/-- The actual expanded graph; unused helpers are isolated vertices. -/
def graph (A : U → Finset T) : SimpleGraph (Sum T U) where
  Adj x y := match x, y with
    | .inl t, .inl t' => M.mate t = t'
    | .inl t, .inr v => t ∈ A v
    | .inr v, .inl t => t ∈ A v
    | .inr _, .inr _ => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact (M.mate_eq_iff _ _).mp h
    all_goals exact h⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl t => exact M.fixedPointFree t
    | inr v => exact not_false⟩

instance (A : U → Finset T) : DecidableRel (M.graph A).Adj := by
  intro x y
  cases x <;> cases y <;> dsimp [graph] <;> infer_instance

@[simp] lemma graph_tt (A : U → Finset T) (t t' : T) :
    (M.graph A).Adj (.inl t) (.inl t') ↔ M.mate t = t' := Iff.rfl
@[simp] lemma graph_tu (A : U → Finset T) (t : T) (v : U) :
    (M.graph A).Adj (.inl t) (.inr v) ↔ t ∈ A v := Iff.rfl
@[simp] lemma graph_ut (A : U → Finset T) (v : U) (t : T) :
    (M.graph A).Adj (.inr v) (.inl t) ↔ t ∈ A v := Iff.rfl
@[simp] lemma graph_uu (A : U → Finset T) (v w : U) :
    ¬(M.graph A).Adj (.inr v) (.inr w) := not_false

lemma mandatory_edge (A : U → Finset T) (t : T) :
    (M.graph A).Adj (.inl t) (.inl (M.mate t)) := rfl

end Matching

/-- Actual terminals attached to a given helper are the entries of the table. -/
def used (A : U → Finset T) : Finset U := Finset.univ.filter fun v => (A v).Nonempty

def endpoints (A : U → Finset T) : Finset T :=
  Finset.univ.filter fun t => ∀ v, t ∉ A v

@[simp] lemma mem_used {A : U → Finset T} {v : U} :
    v ∈ used A ↔ (A v).Nonempty := by simp [used]

@[simp] lemma mem_endpoints {A : U → Finset T} {t : T} :
    t ∈ endpoints A ↔ ∀ v, t ∉ A v := by simp [endpoints]

/-- All admissibility requirements are local incidence constraints and graph
acyclicity. No abstract rotation or counting property is included. -/
structure Valid (M : Matching T) (B : T → U → Prop) (A : U → Finset T) : Prop where
  pair : ∀ v, A v = ∅ ∨ (A v).card = 2
  disjoint : ∀ t v w, t ∈ A v → t ∈ A w → v = w
  incidence : ∀ v t, t ∈ A v → B t v
  acyclic : (M.graph A).IsAcyclic

/-- A genuinely finite collection of physical forest states. -/
def State (M : Matching T) (B : T → U → Prop) :=
  {A : U → Finset T // Valid M B A}

noncomputable instance (M : Matching T) (B : T → U → Prop) : Fintype (State M B) :=
  inferInstanceAs (Fintype {A : U → Finset T // Valid M B A})

namespace State

variable {M : Matching T} {B : T → U → Prop}

/-- The mandatory matching alone, without using any helper. -/
def initial (M : Matching T) (B : T → U → Prop) : State M B :=
  ⟨fun _ => ∅, {
    pair := fun _ => Or.inl rfl
    disjoint := by simp
    incidence := by simp
    acyclic := by
      apply acyclic_of_unique_neighbor
      intro x y z hxy hxz
      cases x <;> cases y <;> cases z <;> simp_all
  }⟩

instance (M : Matching T) (B : T → U → Prop) : Nonempty (State M B) := ⟨initial M B⟩

abbrev graph (s : State M B) := M.graph s.val
abbrev used (s : State M B) := PhysicalPathCover.used s.val
abbrev endpoints (s : State M B) := PhysicalPathCover.endpoints s.val

lemma pair (s : State M B) {v : U} (hv : v ∈ s.used) : (s.val v).card = 2 := by
  rcases s.property.pair v with h | h
  · simp [h] at hv
  · exact h

lemma used_of_attachment (s : State M B) {v : U} {t : T} (ht : t ∈ s.val v) :
    v ∈ s.used := mem_used.mpr ⟨t, ht⟩

lemma nonendpoint_unique (s : State M B) {t : T} (ht : t ∉ s.endpoints) :
    ∃! v, v ∈ s.used ∧ t ∈ s.val v := by
  simp only [mem_endpoints, not_forall, Classical.not_not] at ht
  obtain ⟨v, hv⟩ := ht
  exact ⟨v, ⟨s.used_of_attachment hv, hv⟩,
    fun w hw => s.property.disjoint t w v hw.2 hv⟩

lemma neighborFinset_terminal (s : State M B) (t : T) :
    s.graph.neighborFinset (.inl t) =
      insert (.inl (M.mate t))
        ((Finset.univ.filter fun v => t ∈ s.val v).image Sum.inr) := by
  ext x
  cases x <;> simp [eq_comm]

lemma neighborFinset_helper (s : State M B) (v : U) :
    s.graph.neighborFinset (.inr v) = (s.val v).image Sum.inl := by
  ext x
  cases x <;> simp

lemma degree_helper (s : State M B) (v : U) :
    s.graph.degree (.inr v) = (s.val v).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, s.neighborFinset_helper,
    Finset.card_image_of_injective _ Sum.inl_injective]

lemma degree_terminal (s : State M B) (t : T) :
    s.graph.degree (.inl t) =
      1 + (Finset.univ.filter fun v => t ∈ s.val v).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, s.neighborFinset_terminal,
    Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ Sum.inr_injective]
  omega

lemma terminal_helper_card_le_one (s : State M B) (t : T) :
    (Finset.univ.filter fun v => t ∈ s.val v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro v hv w hw
  exact s.property.disjoint t v w (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2

lemma degree_terminal_pos (s : State M B) (t : T) : 0 < s.graph.degree (.inl t) := by
  rw [s.degree_terminal]
  omega

lemma degree_le_two (s : State M B) (x : Sum T U) : s.graph.degree x ≤ 2 := by
  cases x with
  | inl t =>
    rw [s.degree_terminal]
    have := s.terminal_helper_card_le_one t
    omega
  | inr v =>
    rw [s.degree_helper]
    rcases s.property.pair v with h | h <;> simp [h]

lemma degree_terminal_one_or_two (s : State M B) (t : T) :
    s.graph.degree (.inl t) = 1 ∨ s.graph.degree (.inl t) = 2 := by
  have := s.degree_terminal_pos t
  have := s.degree_le_two (.inl t)
  omega

lemma degree_helper_zero_or_two (s : State M B) (v : U) :
    s.graph.degree (.inr v) = 0 ∨ s.graph.degree (.inr v) = 2 := by
  rw [s.degree_helper]
  rcases s.property.pair v with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr h

lemma terminal_degree_one (s : State M B) (t : T) :
    s.graph.degree (.inl t) = 1 ↔ t ∈ s.endpoints := by
  rw [s.degree_terminal]
  simp [Nat.add_eq_left, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

lemma helper_degree_ne_one (s : State M B) (v : U) : s.graph.degree (.inr v) ≠ 1 := by
  rw [s.degree_helper]
  rcases s.property.pair v with h | h <;> simp [h]

lemma helper_degree_zero (s : State M B) (v : U) :
    s.graph.degree (.inr v) = 0 ↔ v ∉ s.used := by
  simp [s.degree_helper, Finset.card_eq_zero, Finset.not_nonempty_iff_eq_empty]

/-- The endpoint vertices of the actual connected component of `t`. -/
noncomputable def endsOf (s : State M B) (t : T) : Finset T :=
  s.endpoints.filter fun e => s.graph.Reachable (.inl t) (.inl e)

@[simp] lemma mem_endsOf (s : State M B) (t e : T) :
    e ∈ s.endsOf t ↔ e ∈ s.endpoints ∧ s.graph.Reachable (.inl t) (.inl e) := by
  simp [endsOf]

/-- Every component meeting the terminals has exactly two terminal leaves.
The proof uses the genuine component tree, not an endpoint-pairing premise. -/
theorem endsOf_card (s : State M B) (t : T) : (s.endsOf t).card = 2 := by
  let c := s.graph.connectedComponentMk (.inl t)
  let x : c := ⟨.inl t, rfl⟩
  let y : c := ⟨.inl (M.mate t),
    c.mem_supp_of_adj_mem_supp (u := .inl t) rfl (M.mandatory_edge s.val t)⟩
  have hxy : x ≠ y := by
    intro h
    have ht := Sum.inl_injective (congrArg Subtype.val h)
    exact M.fixedPointFree t ht.symm
  let : Nontrivial c := ⟨⟨x, y, hxy⟩⟩
  have htwo := tree_two_leaves (s.property.acyclic.isTree_connectedComponent c)
    (fun v => c.connected_toSimpleGraph.preconnected.degree_pos_of_nontrivial v)
    (fun v => by rw [component_degree]; exact s.degree_le_two v)
  rw [← htwo]
  apply Finset.card_bij
    (fun e he => (⟨.inl e, ConnectedComponent.sound
      ((s.mem_endsOf t e).mp he).2.symm⟩ : c))
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, component_degree]
    exact (s.terminal_degree_one e).mpr ((s.mem_endsOf t e).mp he).1
  · intro e he e' he' h
    exact Sum.inl_injective (congrArg Subtype.val h)
  · intro z hz
    have hd : s.graph.degree z.val = 1 := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, component_degree] using hz
    rcases z with ⟨a, ha⟩
    cases a with
    | inl e =>
      have he : e ∈ s.endsOf t := (s.mem_endsOf t e).mpr
        ⟨(s.terminal_degree_one e).mp hd, (ConnectedComponent.exact ha).symm⟩
      exact ⟨e, he, rfl⟩
    | inr v => exact (s.helper_degree_ne_one v hd).elim

lemma endsOf_nonempty (s : State M B) (t : T) : (s.endsOf t).Nonempty := by
  rw [← Finset.card_pos, s.endsOf_card]
  omega

lemma endsOf_eq_of_reachable (s : State M B) {t t' : T}
    (h : s.graph.Reachable (.inl t) (.inl t')) : s.endsOf t = s.endsOf t' := by
  ext e
  simp only [mem_endsOf]
  exact and_congr_right fun _ => ⟨fun he => h.symm.trans he, fun he => h.trans he⟩

/-- Choose one of the two actual leaves of each terminal-containing component. -/
noncomputable def path (s : State M B) (t : T) : T :=
  Classical.choose (s.endsOf_nonempty t)

lemma path_mem_endsOf (s : State M B) (t : T) : s.path t ∈ s.endsOf t :=
  Classical.choose_spec (s.endsOf_nonempty t)

lemma path_endpoint (s : State M B) (t : T) : s.path t ∈ s.endpoints :=
  ((s.mem_endsOf t _).mp (s.path_mem_endsOf t)).1

lemma reachable_path (s : State M B) (t : T) :
    s.graph.Reachable (.inl t) (.inl (s.path t)) :=
  ((s.mem_endsOf t _).mp (s.path_mem_endsOf t)).2

lemma path_eq_of_reachable (s : State M B) {t t' : T}
    (h : s.graph.Reachable (.inl t) (.inl t')) : s.path t = s.path t' := by
  have he := s.endsOf_eq_of_reachable h
  unfold path
  congr 1
  rw [he]

/-- Equality of labels is exactly physical connectivity, for all terminals. -/
lemma path_eq_iff_reachable (s : State M B) (t t' : T) :
    s.path t = s.path t' ↔ s.graph.Reachable (.inl t) (.inl t') := by
  refine ⟨fun h => ?_, s.path_eq_of_reachable⟩
  exact (s.reachable_path t).trans (h ▸ (s.reachable_path t').symm)

noncomputable def representatives (s : State M B) : Finset T := s.endpoints.image s.path

lemma representatives_subset (s : State M B) : s.representatives ⊆ s.endpoints := by
  intro t ht
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ht
  exact s.path_endpoint e

lemma path_mem_representatives (s : State M B) {t : T} (ht : t ∈ s.endpoints) :
    s.path t ∈ s.representatives := Finset.mem_image_of_mem _ ht

lemma path_representative (s : State M B) {t : T} (ht : t ∈ s.representatives) :
    s.path t = t := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ht
  exact s.path_eq_of_reachable (s.reachable_path e).symm

lemma two_endpoints (s : State M B) {t : T} (ht : t ∈ s.representatives) :
    (s.endpoints.filter fun e => s.path e = t).card = 2 := by
  have heq : s.endpoints.filter (fun e => s.path e = t) = s.endsOf t := by
    ext e
    rw [Finset.mem_filter, mem_endsOf]
    rw [← s.path_representative ht, s.path_eq_iff_reachable]
    rw [s.path_representative ht, reachable_comm]
  rw [heq, s.endsOf_card]

lemma endpoints_card (s : State M B) :
    s.endpoints.card = 2 * s.representatives.card := by
  rw [Finset.card_eq_sum_card_fiberwise (fun e he => s.path_mem_representatives he)]
  calc
    _ = ∑ _t ∈ s.representatives, 2 := by
      exact Finset.sum_congr rfl fun t ht => s.two_endpoints ht
    _ = _ := by simp [Nat.mul_comm]

/-- The attachment rows partition exactly the nonendpoint terminals. -/
theorem attached_card (s : State M B) :
    (Finset.univ \ s.endpoints).card = 2 * s.used.card := by
  have heq : s.used.biUnion s.val = Finset.univ \ s.endpoints := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
      mem_endpoints, not_forall, Classical.not_not]
    exact ⟨fun ⟨v, _, hv⟩ => ⟨v, hv⟩,
      fun ⟨v, hv⟩ => ⟨v, s.used_of_attachment hv, hv⟩⟩
  rw [← heq, Finset.card_biUnion]
  · calc
      _ = ∑ _v ∈ s.used, 2 := Finset.sum_congr rfl fun v hv => s.pair hv
      _ = _ := by simp [Nat.mul_comm]
  · intro v _ w _ hvw
    apply Finset.disjoint_left.mpr
    intro t htv htw
    exact hvw (s.property.disjoint t v w htv htw)

/-- The exact physical connector/path identity. -/
theorem helper_count (s : State M B) :
    s.used.card + s.representatives.card = Fintype.card T / 2 := by
  have hpartition := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s.endpoints)
  rw [s.attached_card, s.endpoints_card, Finset.card_univ] at hpartition
  omega

/-- In particular the input involution really has an even number of terminals. -/
theorem terminal_card (s : State M B) :
    Fintype.card T = 2 * (s.used.card + s.representatives.card) := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s.endpoints)
  rw [s.attached_card, s.endpoints_card, Finset.card_univ] at h
  omega

/-- The empty-terminal case has no path and no used helper, without any
nonemptiness hypothesis on either input type. -/
theorem empty_terminals [IsEmpty T] (s : State M B) :
    s.used = ∅ ∧ s.endpoints = ∅ ∧ s.representatives = ∅ := by
  refine ⟨?_, Finset.eq_empty_of_isEmpty _, Finset.eq_empty_of_isEmpty _⟩
  ext v
  simp only [Finset.notMem_empty, iff_false, mem_used]
  exact Finset.not_nonempty_iff_eq_empty.mpr (Finset.eq_empty_of_isEmpty _)

end State

/-- The finite abstract cover system realized by actual matching-and-helper
forests. Every field is derived above from matching, incidence and acyclicity. -/
noncomputable def coverSystem (M : Matching T) (B : T → U → Prop) :
    PathCoverCounting.CoverSystem T U (State M B) where
  nonempty := inferInstance
  terminals := Finset.univ
  helpers := Finset.univ
  adjacent := B
  mandatoryPairs := Fintype.card T / 2
  used := State.used
  used_subset := fun _ => Finset.subset_univ _
  endpoints := State.endpoints
  endpoints_subset := fun _ => Finset.subset_univ _
  attachments := Subtype.val
  attachments_subset := fun _ _ _ => Finset.subset_univ _
  attachments_adjacent := fun s v _ t ht => s.property.incidence v t ht
  attachments_pair := fun s _ hv => s.pair hv
  endpoint_unattached := fun _ _ ht _ _ => mem_endpoints.mp ht _
  nonendpoint_unique := fun s _ _ ht => s.nonendpoint_unique ht
  representatives := State.representatives
  representatives_subset := State.representatives_subset
  path := State.path
  path_mem := fun s _ ht => s.path_mem_representatives ht
  path_representative := fun s _ ht => s.path_representative ht
  two_endpoints := fun s _ ht => s.two_endpoints ht
  helper_count := State.helper_count

end PhysicalPathCover
