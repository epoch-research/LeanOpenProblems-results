import Submission.StarWindowReturnFamily

/-!
# Computed source-private/shared geometry of frozen literal paths

The input tests below are only atom kinds, optional actual return labels, and
membership in the literal candidate rows. They contain no occurrence bounds,
path existence, or host-routing conclusion. All private/shared support,
endpoint, inactive-host, and length properties are derived here.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReturn
open StarWindowAtom StarWindowColor
variable {V I H : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [DecidableEq H]
variable (G : SimpleGraph V) (A S X : Finset V) (home : V → Option H)
variable (B : Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home))
variable (F : Frozen B.partition home I)

/-- Finite tests on an actual frozen label table. Omitted mixed/deferred/bad
atoms are not smuggled back into the retained physical list. -/
structure Geometry : Prop where
  retained : ∀ i, kind G S X home (F.atom i).val = .internal ∨
    kind G S X home (F.atom i).val = .exceptional ∨ kind G S X home (F.atom i).val = .normal
  returned_iff : ∀ i, (F.returns i).isSome = true ↔ kind G S X home (F.atom i).val ≠ .internal
  normal_rows : ∀ i (R : ReturnPair G S home (F.atom i).val), F.returns i = some R →
    kind G S X home (F.atom i).val = .normal →
    R.left ∈ normalRow G A home (F.atom i).val.left ∧ R.right ∈ normalRow G A home (F.atom i).val.right
  exceptional_rows : ∀ i (R : ReturnPair G S home (F.atom i).val), F.returns i = some R →
    kind G S X home (F.atom i).val = .exceptional →
    ∃ j, home ((F.atom i).val.source false) = some j ∧
      R.left ∈ exceptionalRow G A home j (F.atom i).val.left ∧
      R.right ∈ exceptionalRow G A home j (F.atom i).val.right

namespace Frozen
variable {G A S X home B}

/-- The palette block is computed from the ORIGINAL atom's source host. -/
def block (i : I) : Option H :=
  if kind G S X home (F.atom i).val = .normal then none else home ((F.atom i).val.source false)

def privateList (j : H) : Finset I := Finset.univ.filter fun i => F.block i = some j

def sharedList : Finset I := Finset.univ.filter fun i => kind G S X home (F.atom i).val = .normal

def internalList : Finset I := Finset.univ.filter fun i => kind G S X home (F.atom i).val = .internal

def exceptionalList : Finset I := Finset.univ.filter fun i => kind G S X home (F.atom i).val = .exceptional


lemma source_selected (i : I) : (F.atom i).val.source false ∈ S :=
  ((F.atom i).val.request_geometry (B.partition.valid _ (F.atom i).property) false).2.2.1

lemma source_center (i : I) : (F.atom i).val.source false ∈ (F.atom i).val.centers :=
  (Shape.mem_centers_iff _ _).mpr ⟨false, rfl⟩

lemma block_none_iff (hhost : ∀ v ∈ S, ∃ j, home v = some j) (i : I) :
    F.block i = none ↔ kind G S X home (F.atom i).val = .normal := by
  unfold block
  split_ifs with hk
  · simp [hk]
  · obtain ⟨j, hj⟩ := hhost _ (F.source_selected i)
    simp [hj, hk]

lemma private_kind (Q : Geometry G A S X home B F) {j : H} {i : I} (hi : i ∈ F.privateList j) :
    (kind G S X home (F.atom i).val = .internal ∨ kind G S X home (F.atom i).val = .exceptional) ∧
      home ((F.atom i).val.source false) = some j := by
  have hb := (Finset.mem_filter.mp hi).2
  have hn : kind G S X home (F.atom i).val ≠ .normal := by
    intro h
    simp [block, h] at hb
  have hh : home ((F.atom i).val.source false) = some j := by simpa [block, hn] using hb
  refine ⟨?_, hh⟩
  rcases Q.retained i with hk | hk | hk
  · exact Or.inl hk
  · exact Or.inr hk
  · exact (hn hk).elim

lemma returns_none_of_internal (Q : Geometry G A S X home B F) {i : I} (hk : kind G S X home (F.atom i).val = .internal) :
    F.returns i = none := by
  cases hr : F.returns i with
  | none => rfl
  | some R =>
    have hn := (Q.returned_iff i).mp (by simp [hr])
    exact (hn hk).elim

lemma endpoints_eq_returned (Q : Geometry G A S X home B F) {i : I} (hk : kind G S X home (F.atom i).val ≠ .internal) :
    (F.paths i).endpoints = F.returned i := by
  rw [F.endpoints_eq, (Q.returned_iff i).mpr hk]
  simp

lemma exceptional_sources {i : I} (hk : kind G S X home (F.atom i).val = .exceptional) (b : Bool) :
    (F.atom i).val.source b = (F.atom i).val.source false := by
  have ht := (exceptional_geometry G S X home hk).1
  cases he : (F.atom i).val with
  | one x v y => rfl
  | two x v w y => simp [he, Shape.tau] at ht

lemma private_centers (Q : Geometry G A S X home B F) {j : H} {i : I} (hi : i ∈ F.privateList j) {v : V}
    (hv : v ∈ (F.atom i).val.centers) : home v = some j := by
  obtain ⟨hk | hk, hh⟩ := F.private_kind Q hi
  · have hvm : v ∈ (F.atom i).val.vertices := by
      apply List.mem_toFinset.mp
      rw [Shape.vertices_toFinset]
      exact Finset.mem_union_left _ hv
    exact (constructed_internal_home G S X home B (F.atom i).property hk v hvm).trans hh
  · obtain ⟨b, hb⟩ := (Shape.mem_centers_iff _ _).mp hv
    rw [← hb, F.exceptional_sources hk b]
    exact hh

lemma private_sources (Q : Geometry G A S X home B F) {j : H} {i : I} (hi : i ∈ F.privateList j) (b : Bool) :
    home ((F.atom i).val.source b) = some j :=
  F.private_centers Q hi ((Shape.mem_centers_iff _ _).mpr ⟨b, rfl⟩)

lemma returned_anchors (Q : Geometry G A S X home B F) (i : I) : F.returned i ⊆ A := by
  cases hr : F.returns i with
  | none => simp [returned, hr]
  | some R =>
    have hk := (Q.returned_iff i).mp (by simp [hr])
    rcases Q.retained i with hi | hx | hn
    · exact (hk hi).elim
    · obtain ⟨j, hj, hl, hr'⟩ := Q.exceptional_rows i R hr hx
      intro y hy
      have hy' : y = R.left ∨ y = R.right := by simpa [returned, hr, ReturnPair.endpoints] using hy
      rcases hy' with rfl | rfl
      · exact ((mem_exceptionalRow G A home _ _ _).mp hl).2.1
      · exact ((mem_exceptionalRow G A home _ _ _).mp hr').2.1
    · obtain ⟨hl, hr'⟩ := Q.normal_rows i R hr hn
      intro y hy
      have hy' : y = R.left ∨ y = R.right := by simpa [returned, hr, ReturnPair.endpoints] using hy
      rcases hy' with rfl | rfl
      · exact (normalRow_geometry G A home hl).2.1
      · exact (normalRow_geometry G A home hr').2.1

lemma private_endpoints (Q : Geometry G A S X home B F) {j : H} {i : I} (hi : i ∈ F.privateList j) {v : V}
    (hv : v ∈ (F.paths i).endpoints) : home v = some j := by
  obtain ⟨hk | hk, hh⟩ := F.private_kind Q hi
  · have hr := F.returns_none_of_internal Q hk
    have hp : v ∈ (F.atom i).val.ports := by simpa [F.endpoints_eq, returned, hr] using hv
    have hvm : v ∈ (F.atom i).val.vertices := by
      apply List.mem_toFinset.mp
      rw [Shape.vertices_toFinset]
      exact Finset.mem_union_right _ hp
    exact (constructed_internal_home G S X home B (F.atom i).property hk v hvm).trans hh
  · have hn : kind G S X home (F.atom i).val ≠ .internal := by simp [hk]
    rw [F.endpoints_eq_returned Q hn] at hv
    cases hr : F.returns i with
    | none => simp [returned, hr] at hv
    | some R =>
      obtain ⟨k, hk', hl, hr'⟩ := Q.exceptional_rows i R hr hk
      have hkj : k = j := Option.some.inj (hk'.symm.trans hh)
      subst k
      have hv' : v = R.left ∨ v = R.right := by simpa [returned, hr, ReturnPair.endpoints] using hv
      rcases hv' with rfl | rfl
      · exact ((mem_exceptionalRow G A home _ _ _).mp hl).2.2
      · exact ((mem_exceptionalRow G A home _ _ _).mp hr').2.2

/-- In a source-private list every OLD interior is exceptional and OUTSIDE the
source host. Thus the source's active shadow is empty, including internal X. -/
lemma private_old_interiors (Q : Geometry G A S X home B F) {j : H} {i : I} (hi : i ∈ F.privateList j) {v : V}
    (hv : v ∈ F.oldInteriors i) : v ∈ X ∧ home v ≠ some j := by
  obtain ⟨hk | hk, hh⟩ := F.private_kind Q hi
  · have hr := F.returns_none_of_internal Q hk
    simp [oldInteriors, hr] at hv
  · have hr := (Q.returned_iff i).mpr (by simp [hk])
    have hp : v ∈ (F.atom i).val.ports := by simpa [oldInteriors, hr] using hv
    obtain ⟨b, rfl⟩ := (Shape.mem_ports_iff _ _).mp hp
    have hx := (exceptional_geometry G S X home hk).2 b
    exact ⟨hx.1, by rw [← F.private_sources Q hi b]; exact hx.2⟩

lemma internal_port_rows {i : I} (hi : i ∈ F.internalList) (b : Bool) :
    (F.atom i).val.source b ∈ internalRow G home ((F.atom i).val.port b) := by
  have hk := (Finset.mem_filter.mp hi).2
  have hg := (F.atom i).val.request_geometry (B.partition.valid _ (F.atom i).property) b
  have hc := constructed_internal_home G S X home B (F.atom i).property hk
  have hs : (F.atom i).val.source b ∈ (F.atom i).val.vertices := by
    apply List.mem_toFinset.mp
    rw [Shape.vertices_toFinset]
    exact Finset.mem_union_left _ ((Shape.mem_centers_iff _ _).mpr ⟨b, rfl⟩)
  have hp : (F.atom i).val.port b ∈ (F.atom i).val.vertices := by
    apply List.mem_toFinset.mp
    rw [Shape.vertices_toFinset]
    exact Finset.mem_union_right _ ((Shape.mem_ports_iff _ _).mpr ⟨b, rfl⟩)
  exact (mem_internalRow G home _ _).mpr ⟨hg.1, (hc _ hs).trans (hc _ hp).symm⟩

lemma normal_port_rows (hSA : S ⊆ A) {i : I} (hi : i ∈ F.sharedList) (b : Bool) :
    (F.atom i).val.source b ∈ externalAnchors G A home ((F.atom i).val.port b) := by
  have hk := (Finset.mem_filter.mp hi).2
  have hg := (F.atom i).val.request_geometry (B.partition.valid _ (F.atom i).property) b
  have hx := constructed_normal_ports G S X home B (F.atom i).property hk b
  exact (mem_externalAnchors G A home _ _).mpr ⟨hg.1, hSA hg.2.2.1, Ne.symm hx.2⟩

lemma private_path_length (Q : Geometry G A S X home B F) {j : H} {i : I} (hi : i ∈ F.privateList j) : (F.paths i).support.card ≤ 5 := by
  obtain ⟨hk | hk, _⟩ := F.private_kind Q hi
  · have hr := F.returns_none_of_internal Q hk
    have hlen : (F.paths i).walk.support.length ≤ 5 := by
      change (F.extension i).path.walk.support.length ≤ 5
      rw [extension, hr]
      change ((F.atom i).val.walk _).support.length ≤ 5
      rw [Shape.walk_support]
      cases (F.atom i).val <;> simp [Shape.vertices]
    exact (List.toFinset_card_le _).trans hlen
  · cases hr : F.returns i with
    | none =>
      have hh := (Q.returned_iff i).mpr (by simp [hk])
      simp [hr] at hh
    | some R =>
      have hlen : (F.paths i).walk.support.length ≤ 5 := by
        change (F.extension i).path.walk.support.length ≤ 5
        rw [extension, hr]
        change (doubleWalk _ _ R.left_adj R.right_adj).support.length ≤ 5
        rw [doubleWalk_support]
        simp only [List.length_cons, List.length_append, List.length_singleton]
        have ht := (exceptional_geometry G S X home hk).1
        cases he : (F.atom i).val with
        | one x v y => simp [Shape.vertices]
        | two x v w y => simp [he, Shape.tau] at ht
      exact (List.toFinset_card_le _).trans hlen
end Frozen
end StarWindowReturn
