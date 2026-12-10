import FormalConjecturesUtil

/-!
# Finite attachment counting for moving-endpoint rotation closures

This formalizes the elementary counting core of §3 of
`erdos184_helper_pathcover.md`, independently audited in §3.2 of
`erdos184_bounded_ratio_universal_audit.md`. It is a finite incidence abstraction,
not a graph path-cover theorem or an Erdős–Gallai result.

## Main API

* `AttachmentSystem` records finite terminals, all helpers, a fixed used-helper
  set, adjacency, original attachment finsets, and original endpoints. Each
  nonendpoint terminal has exactly one original helper attachment.
* `Closure D e R` says that `e` is the only original endpoint in `R` and that any
  used helper neighboring `R` has an original attachment in `R`.
* `Closure.sum_attachmentCount` proves `∑ k_v = |R| - 1` by double counting.
* `Closure.degree_sum_le` and `Closure.exists_low_degree`, for `r ≥ 2`, prove
  `∑ t ∈ R, d_used(t) ≤ (r-1)(|R|-1)` and `∃ t ∈ R, d_used(t) ≤ r-2`.
* `first_change` allows attachment sets to move. `Dynamics.closure` derives the
  finite-set certificate from a transition relation, and
  `Dynamics.exists_reachable_low_degree` returns a genuinely reachable state.

## Necessary pair hypothesis and scope

The sharp bound needs `PairComplete`: every used helper has **two** original
attachments, as an actual P3 connector does. At-most-two alone is insufficient.
`Closure.degree_sum_le_with_defect` proves the valid weaker bound, with additive
correction `∑ v ∈ used, (2 - |original v|)`. All neighbor and attachment counts
are cardinalities of actual finsets; no counting identity is assumed.

`Closure.weighted_degree_sum_le` is a nonnegative **helper-price** counting
version. It is not the HP arbitrary-spoke-price filtering/distribution theorem.

To connect real path covers later, construct `AttachmentSystem` and `Dynamics`,
proving the original incidence constraints, existence of a legal rotation,
exposure of an old attachment when a helper changes, and preservation of the
other original endpoints. This file does not prove graph rotation legality,
acyclicity or mandatory-matching preservation, simultaneous endpoint-potential
minimization, the open path count, or any probability law or closing theorem.
-/

open scoped BigOperators

namespace RotationClosure

variable {T U : Type*} [DecidableEq T] [DecidableEq U]

/-- Original incidence data. `helpers` includes the unused supply, whereas
`used` is the fixed set of helpers whose original attachments are recorded.
Endpoints have no original attachment; every other terminal has exactly one.
No path, matching, connectivity, or acyclicity assertion is made here. -/
structure AttachmentSystem (T U : Type*) [DecidableEq T] [DecidableEq U] where
  terminals : Finset T
  helpers : Finset U
  used : Finset U
  used_subset : used ⊆ helpers
  adjacent : T → U → Prop
  original : U → Finset T
  original_subset : ∀ v ∈ used, original v ⊆ terminals
  original_adjacent : ∀ v ∈ used, ∀ t ∈ original v, adjacent t v
  original_card_le_two : ∀ v ∈ used, (original v).card ≤ 2
  endpoints : Finset T
  endpoints_subset : endpoints ⊆ terminals
  endpoint_unattached : ∀ t ∈ endpoints, ∀ v ∈ used, t ∉ original v
  nonendpoint_unique : ∀ t ∈ terminals, t ∉ endpoints →
    ∃! v, v ∈ used ∧ t ∈ original v

namespace AttachmentSystem

variable (D : AttachmentSystem T U)

/-- The additional hypothesis satisfied by helpers of actual P3 connectors.
At-most-two alone is not enough for the sharp rotation-closure bound. -/
def PairComplete : Prop := ∀ v ∈ D.used, (D.original v).card = 2

/-- All adjacent terminals in a specified finite region. -/
noncomputable def neighborsIn (R : Finset T) (v : U) : Finset T := by
  classical
  exact R.filter (fun t => D.adjacent t v)

/-- All terminal neighbors of a helper, including terminals outside the closure. -/
noncomputable def helperNeighbors (v : U) : Finset T := D.neighborsIn D.terminals v

/-- The used helpers adjacent to a terminal. -/
noncomputable def usedNeighbors (t : T) : Finset U := by
  classical
  exact D.used.filter (D.adjacent t)

/-- Original helpers attached to a terminal (empty or a singleton). -/
noncomputable def originalHelpers (t : T) : Finset U := by
  classical
  exact D.used.filter (fun v => t ∈ D.original v)

/-- Used-helper degree of a terminal. -/
noncomputable def usedDegree (t : T) : ℕ := (D.usedNeighbors t).card

/-- Used-helper degree with nonnegative helper prices (not arbitrary spoke prices). -/
noncomputable def weightedUsedDegree (w : U → ℝ) (t : T) : ℝ :=
  ∑ v ∈ D.usedNeighbors t, w v

/-- Total terminal degree of a helper. -/
noncomputable def helperDegree (v : U) : ℕ := (D.helperNeighbors v).card

/-- The number `k_v` of original attachments in the proposed closure. -/
def attachmentCount (R : Finset T) (v : U) : ℕ := (D.original v ∩ R).card

@[simp] lemma mem_neighborsIn {R : Finset T} {v : U} {t : T} :
    t ∈ D.neighborsIn R v ↔ t ∈ R ∧ D.adjacent t v := by
  classical
  simp [neighborsIn]

@[simp] lemma mem_helperNeighbors {v : U} {t : T} :
    t ∈ D.helperNeighbors v ↔ t ∈ D.terminals ∧ D.adjacent t v := by
  simp [helperNeighbors]

@[simp] lemma mem_usedNeighbors {v : U} {t : T} :
    v ∈ D.usedNeighbors t ↔ v ∈ D.used ∧ D.adjacent t v := by
  classical
  simp [usedNeighbors]

@[simp] lemma mem_originalHelpers {v : U} {t : T} :
    v ∈ D.originalHelpers t ↔ v ∈ D.used ∧ t ∈ D.original v := by
  classical
  simp [originalHelpers]

lemma original_subset_helperNeighbors {v : U} (hv : v ∈ D.used) :
    D.original v ⊆ D.helperNeighbors v := by
  intro t ht
  exact (D.mem_helperNeighbors).mpr
    ⟨D.original_subset v hv ht, D.original_adjacent v hv t ht⟩

lemma originalHelpers_card_endpoint {t : T} (ht : t ∈ D.endpoints) :
    (D.originalHelpers t).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hv, htv⟩ := (D.mem_originalHelpers).mp hv
  exact D.endpoint_unattached t ht v hv htv

lemma originalHelpers_card_nonendpoint {t : T} (ht : t ∈ D.terminals)
    (hne : t ∉ D.endpoints) : (D.originalHelpers t).card = 1 := by
  apply Finset.card_eq_one_iff_existsUnique.mpr
  simpa only [D.mem_originalHelpers] using D.nonendpoint_unique t ht hne

/-- Bipartite double counting of actual terminal/helper incidences. -/
theorem sum_usedDegree_eq (R : Finset T) :
    ∑ t ∈ R, D.usedDegree t = ∑ v ∈ D.used, (D.neighborsIn R v).card := by
  classical
  simp only [usedDegree, usedNeighbors, neighborsIn, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  exact Finset.sum_comm

/-- Double counting the original attachment relation, restricted to a region. -/
theorem sum_attachmentCount_eq (R : Finset T) :
    ∑ v ∈ D.used, D.attachmentCount R v = ∑ t ∈ R, (D.originalHelpers t).card := by
  classical
  have hinter (v : U) : D.original v ∩ R = R.filter (fun t => t ∈ D.original v) := by
    ext t
    simp only [Finset.mem_inter, Finset.mem_filter, and_comm]
  simp only [attachmentCount, hinter, originalHelpers, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  exact Finset.sum_comm

/-- Weighted double counting, with a separate price for each used helper. -/
theorem sum_weightedUsedDegree_eq (R : Finset T) (w : U → ℝ) :
    ∑ t ∈ R, D.weightedUsedDegree w t =
      ∑ v ∈ D.used, ((D.neighborsIn R v).card : ℝ) * w v := by
  classical
  simp only [weightedUsedDegree, usedNeighbors, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _hv
  rw [← Finset.sum_filter]
  simp [neighborsIn, nsmul_eq_mul]

/-- The right side of the weighted closure bound also counts actual original
attachment incidences, not an assumed numerical weight identity. -/
theorem sum_original_weights_eq (R : Finset T) (w : U → ℝ) :
    ∑ t ∈ R, ∑ v ∈ D.originalHelpers t, w v =
      ∑ v ∈ D.used, (D.attachmentCount R v : ℝ) * w v := by
  classical
  simp only [originalHelpers, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _hv
  have hinter : R.filter (fun t => t ∈ D.original v) = D.original v ∩ R := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
  rw [← Finset.sum_filter, hinter]
  simp [attachmentCount, nsmul_eq_mul]

end AttachmentSystem

/-- A finite-set certificate for a moving-endpoint closure.  The first four
fields say that `e` is the only original endpoint in `R`.  The last field is
the original-attachment containment that must be justified by rotations. -/
structure Closure (D : AttachmentSystem T U) (e : T) (R : Finset T) : Prop where
  subset_terminals : R ⊆ D.terminals
  root_mem : e ∈ R
  root_endpoint : e ∈ D.endpoints
  only_endpoint : ∀ t ∈ R, t ∈ D.endpoints → t = e
  original_hit : ∀ v ∈ D.used, (∃ t ∈ R, D.adjacent t v) →
    (D.original v ∩ R).Nonempty

/-- A helper-wise bound using only at most two attachments.  Missing original
attachments cost the explicit term `2 - A.card`.  The proof counts the
original neighbors outside `R`, rather than assuming a numerical inequality. -/
theorem card_inter_le_mul_add_defect {A N R : Finset T} {r : ℕ}
    (hAN : A ⊆ N) (hA : A.card ≤ 2) (hN : N.card ≤ r)
    (hhit : (N ∩ R).Nonempty → (A ∩ R).Nonempty) (hr : 2 ≤ r) :
    (N ∩ R).card ≤ (r - 1) * (A ∩ R).card + (2 - A.card) := by
  have hsub : A \ R ⊆ N \ R := by
    intro t ht
    obtain ⟨htA, htR⟩ := Finset.mem_sdiff.mp ht
    exact Finset.mem_sdiff.mpr ⟨hAN htA, htR⟩
  have houtside := Finset.card_le_card hsub
  have hsplitA := Finset.card_inter_add_card_sdiff A R
  have hsplitN := Finset.card_inter_add_card_sdiff N R
  by_cases hk : (A ∩ R).card = 0
  · have hz : (N ∩ R).card = 0 := by
      by_contra hn
      have hp := Finset.card_pos.mpr (hhit (Finset.card_pos.mp (Nat.pos_of_ne_zero hn)))
      omega
    simp [hz, hk]
  · have hk12 : (A ∩ R).card = 1 ∨ (A ∩ R).card = 2 := by omega
    rcases hk12 with hk1 | hk2
    · rw [hk1, Nat.mul_one]
      omega
    · rw [hk2]
      omega

/-- The sharp helper-wise estimate for a genuine pair of attachments. -/
theorem card_inter_le_mul {A N R : Finset T} {r : ℕ}
    (hAN : A ⊆ N) (hA : A.card = 2) (hN : N.card ≤ r)
    (hhit : (N ∩ R).Nonempty → (A ∩ R).Nonempty) (hr : 2 ≤ r) :
    (N ∩ R).card ≤ (r - 1) * (A ∩ R).card := by
  simpa only [hA, Nat.sub_self, add_zero] using
    card_inter_le_mul_add_defect hAN hA.le hN hhit hr

namespace Closure

variable {D : AttachmentSystem T U} {e : T} {R : Finset T}
variable (h : Closure D e R)

include h

/-- A used helper adjacent to the closure has `k_v ≥ 1`. -/
theorem attachmentCount_pos_of_neighbor {v : U} (hv : v ∈ D.used)
    (hneigh : ∃ t ∈ R, D.adjacent t v) : 1 ≤ D.attachmentCount R v :=
  Finset.card_pos.mpr (h.original_hit v hv hneigh)

/-- Each terminal of `R` except `e` contributes its unique original attachment. -/
theorem sum_attachmentCount :
    ∑ v ∈ D.used, D.attachmentCount R v = R.card - 1 := by
  rw [D.sum_attachmentCount_eq]
  calc
    ∑ t ∈ R, (D.originalHelpers t).card =
        ∑ t ∈ R.erase e, (D.originalHelpers t).card := by
      have he := Finset.sum_erase_add R (fun t => (D.originalHelpers t).card) h.root_mem
      rw [D.originalHelpers_card_endpoint h.root_endpoint, add_zero] at he
      exact he.symm
    _ = (R.erase e).card := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨hne, htR⟩ := Finset.mem_erase.mp ht
      apply D.originalHelpers_card_nonendpoint (h.subset_terminals htR)
      intro htend
      exact hne (h.only_endpoint t htR htend)
    _ = R.card - 1 := Finset.card_erase_of_mem h.root_mem

lemma neighborsIn_eq_inter (v : U) :
    D.neighborsIn R v = D.helperNeighbors v ∩ R := by
  ext t
  simp only [D.mem_neighborsIn, Finset.mem_inter, D.mem_helperNeighbors]
  constructor
  · rintro ⟨ht, ha⟩
    exact ⟨⟨h.subset_terminals ht, ha⟩, ht⟩
  · rintro ⟨⟨_, ha⟩, ht⟩
    exact ⟨ht, ha⟩

/-- Per-helper incidence bound, including the at-most-two deficiency. -/
theorem helper_bound_with_defect {r : ℕ} (hr : 2 ≤ r)
    (hdegree : ∀ v ∈ D.used, D.helperDegree v ≤ r) {v : U} (hv : v ∈ D.used) :
    (D.neighborsIn R v).card ≤
      (r - 1) * D.attachmentCount R v + (2 - (D.original v).card) := by
  rw [h.neighborsIn_eq_inter]
  apply card_inter_le_mul_add_defect (D.original_subset_helperNeighbors hv)
    (D.original_card_le_two v hv) (hdegree v hv) ?_ hr
  rintro ⟨t, ht⟩
  obtain ⟨htN, htR⟩ := Finset.mem_inter.mp ht
  exact h.original_hit v hv ⟨t, htR, (D.mem_helperNeighbors.mp htN).2⟩

/-- Sharp per-helper estimate when both original attachment ports are filled. -/
theorem helper_bound (hpair : D.PairComplete) {r : ℕ} (hr : 2 ≤ r)
    (hdegree : ∀ v ∈ D.used, D.helperDegree v ≤ r) {v : U} (hv : v ∈ D.used) :
    (D.neighborsIn R v).card ≤ (r - 1) * D.attachmentCount R v := by
  simpa only [hpair v hv, Nat.sub_self, add_zero] using
    h.helper_bound_with_defect hr hdegree hv

/-- The actual finite incidence inequality under the weaker at-most-two
hypothesis.  It records precisely the correction needed for incomplete pairs. -/
theorem degree_sum_le_with_defect {r : ℕ} (hr : 2 ≤ r)
    (hdegree : ∀ v ∈ D.used, D.helperDegree v ≤ r) :
    ∑ t ∈ R, D.usedDegree t ≤
      (r - 1) * (R.card - 1) + ∑ v ∈ D.used, (2 - (D.original v).card) := by
  rw [D.sum_usedDegree_eq]
  calc
    ∑ v ∈ D.used, (D.neighborsIn R v).card ≤
        ∑ v ∈ D.used, ((r - 1) * D.attachmentCount R v + (2 - (D.original v).card)) :=
      Finset.sum_le_sum (fun v hv => h.helper_bound_with_defect hr hdegree hv)
    _ = (r - 1) * (∑ v ∈ D.used, D.attachmentCount R v) +
        ∑ v ∈ D.used, (2 - (D.original v).card) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (r - 1) * (R.card - 1) + ∑ v ∈ D.used, (2 - (D.original v).card) := by
      rw [h.sum_attachmentCount]

/-- Sharp rotation-closure degree sum for helpers with two original attachments.
No nonemptiness of the used-helper set is needed. -/
theorem degree_sum_le (hpair : D.PairComplete) {r : ℕ} (hr : 2 ≤ r)
    (hdegree : ∀ v ∈ D.used, D.helperDegree v ≤ r) :
    ∑ t ∈ R, D.usedDegree t ≤ (r - 1) * (R.card - 1) := by
  have hzero : ∑ v ∈ D.used, (2 - (D.original v).card) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    simp only [hpair v hv, Nat.sub_self]
  simpa only [hzero, add_zero] using h.degree_sum_le_with_defect hr hdegree

/-- Some reachable-certificate terminal has used-helper degree at most `r-2`.
It is an endpoint in a later state only after supplying a rotation interface. -/
theorem exists_low_degree (hpair : D.PairComplete) {r : ℕ} (hr : 2 ≤ r)
    (hdegree : ∀ v ∈ D.used, D.helperDegree v ≤ r) :
    ∃ t ∈ R, D.usedDegree t ≤ r - 2 := by
  have hpos : 0 < R.card := Finset.card_pos.mpr ⟨e, h.root_mem⟩
  have hcard : R.card - 1 + 1 = R.card := Nat.sub_add_cancel (by omega)
  have hrpos : 0 < r - 1 := by omega
  have hstrict : (r - 1) * (R.card - 1) < (r - 1) * R.card := by
    nlinarith
  have hlt : ∑ t ∈ R, D.usedDegree t < ∑ _t ∈ R, (r - 1) := by
    calc
      ∑ t ∈ R, D.usedDegree t ≤ (r - 1) * (R.card - 1) :=
        h.degree_sum_le hpair hr hdegree
      _ < (r - 1) * R.card := hstrict
      _ = ∑ _t ∈ R, (r - 1) := by simp [Nat.mul_comm]
  obtain ⟨t, ht, htd⟩ := Finset.exists_lt_of_sum_lt hlt
  exact ⟨t, ht, by omega⟩

/-- Nonnegative helper-price version of the incidence bound.  This is a
weighted counting lemma, not the spoke-marginal distribution theorem. -/
theorem weighted_degree_sum_le (hpair : D.PairComplete) {r : ℕ} (hr : 2 ≤ r)
    (hdegree : ∀ v ∈ D.used, D.helperDegree v ≤ r) (w : U → ℝ)
    (hw : ∀ v ∈ D.used, 0 ≤ w v) :
    ∑ t ∈ R, D.weightedUsedDegree w t ≤
      ((r - 1 : ℕ) : ℝ) * ∑ v ∈ D.used, (D.attachmentCount R v : ℝ) * w v := by
  rw [D.sum_weightedUsedDegree_eq]
  calc
    ∑ v ∈ D.used, ((D.neighborsIn R v).card : ℝ) * w v ≤
        ∑ v ∈ D.used, (((r - 1 : ℕ) : ℝ) * (D.attachmentCount R v : ℝ)) * w v := by
      apply Finset.sum_le_sum
      intro v hv
      apply mul_le_mul_of_nonneg_right _ (hw v hv)
      exact_mod_cast h.helper_bound hpair hr hdegree hv
    _ = ((r - 1 : ℕ) : ℝ) * ∑ v ∈ D.used, (D.attachmentCount R v : ℝ) * w v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _hv
      exact mul_assoc _ _ _

end Closure

section FirstChange

variable {State : Type*}

/-- Abstract first-change lemma. If every change of a helper's attachment set
exposes an old attachment as the new moving terminal, then any departure from
the initial attachment set exposes an *initial* attachment at some reachable
state. No assumption that attachments remain fixed along the sequence is used. -/
theorem first_change (step : State → State → Prop) (moving : State → T)
    (attachments : State → Finset T) {initial s : State}
    (hchange : ∀ {a b}, step a b → attachments a ≠ attachments b →
      moving b ∈ attachments a)
    (hreach : Relation.ReflTransGen step initial s) :
    attachments s ≠ attachments initial →
      ∃ s', Relation.ReflTransGen step initial s' ∧ moving s' ∈ attachments initial := by
  induction hreach with
  | refl =>
    intro hne
    exact (hne rfl).elim
  | @tail a b ha hab ih =>
    intro hne
    by_cases heq : attachments a = attachments initial
    · refine ⟨b, ha.tail hab, ?_⟩
      rw [← heq]
      apply hchange hab
      intro habEq
      exact hne (habEq.symm.trans heq)
    · exact ih heq

/-- Attachments are frozen only under the contradictory assumption that none
of their initial terminals belongs to the reachable moving-endpoint region. -/
theorem unchanged_of_disjoint_reachable (step : State → State → Prop)
    (moving : State → T) (attachments : State → Finset T) {initial s : State}
    (R : Finset T)
    (hchange : ∀ {a b}, step a b → attachments a ≠ attachments b →
      moving b ∈ attachments a)
    (hR : ∀ s', Relation.ReflTransGen step initial s' → moving s' ∈ R)
    (hdisjoint : Disjoint (attachments initial) R)
    (hreach : Relation.ReflTransGen step initial s) :
    attachments s = attachments initial := by
  by_contra hne
  obtain ⟨s', hs', hmem⟩ := first_change step moving attachments hchange hreach hne
  exact Finset.disjoint_left.mp hdisjoint hmem (hR s' hs')

end FirstChange

/-- An interface to an eventual path-cover rotation development. States may be
arbitrary: only the terminal and attachment data need be finite.

* `change_exposes` is the first-change invariant for a used helper.
* `rotate` supplies a legal next state through every used neighbor.
* `only_initial_endpoint` excludes all other original endpoints from the
  reachable moving terminals (the consequence of keeping those endpoints fixed).

These are explicit hypotheses to be proved for genuine path covers, not graph
theorems asserted by this file. In particular `current` is allowed to change. -/
structure Dynamics (D : AttachmentSystem T U) (State : Type*) where
  step : State → State → Prop
  moving : State → T
  current : State → U → Finset T
  initial : State
  initial_attachments : ∀ v ∈ D.used, current initial v = D.original v
  initial_endpoint : moving initial ∈ D.endpoints
  moving_mem : ∀ s, Relation.ReflTransGen step initial s → moving s ∈ D.terminals
  only_initial_endpoint : ∀ s, Relation.ReflTransGen step initial s →
    moving s ∈ D.endpoints → moving s = moving initial
  change_exposes : ∀ {s s'}, step s s' → ∀ v ∈ D.used,
    current s v ≠ current s' v → moving s' ∈ current s v
  rotate : ∀ s, Relation.ReflTransGen step initial s → ∀ v ∈ D.used,
    D.adjacent (moving s) v → ∃ s', step s s' ∧ moving s' ∈ current s v

namespace Dynamics

variable {D : AttachmentSystem T U} {State : Type*} (Q : Dynamics D State)

/-- The full reachable moving-endpoint set, finite even if the state type is not. -/
noncomputable def reachableEndpoints : Finset T := by
  classical
  exact D.terminals.filter (fun t =>
    ∃ s, Relation.ReflTransGen Q.step Q.initial s ∧ Q.moving s = t)

@[simp] theorem mem_reachableEndpoints {t : T} :
    t ∈ Q.reachableEndpoints ↔
      ∃ s, Relation.ReflTransGen Q.step Q.initial s ∧ Q.moving s = t := by
  classical
  constructor
  · intro ht
    exact (Finset.mem_filter.mp ht).2
  · rintro ⟨s, hs, rfl⟩
    exact Finset.mem_filter.mpr ⟨Q.moving_mem s hs, s, hs, rfl⟩

lemma moving_mem_reachable {s : State} (hs : Relation.ReflTransGen Q.step Q.initial s) :
    Q.moving s ∈ Q.reachableEndpoints :=
  Q.mem_reachableEndpoints.mpr ⟨s, hs, rfl⟩

/-- A used helper neighboring a reachable moving endpoint has an original
attachment that is itself a reachable moving endpoint. If this helper has
already changed, use first change; otherwise make one legal rotation. -/
theorem original_attachment_reachable {s : State}
    (hs : Relation.ReflTransGen Q.step Q.initial s) {v : U} (hv : v ∈ D.used)
    (hadj : D.adjacent (Q.moving s) v) :
    ∃ s', Relation.ReflTransGen Q.step Q.initial s' ∧ Q.moving s' ∈ D.original v := by
  by_cases heq : Q.current s v = Q.current Q.initial v
  · obtain ⟨s', hstep, hmem⟩ := Q.rotate s hs v hv hadj
    refine ⟨s', hs.tail hstep, ?_⟩
    simpa only [heq, Q.initial_attachments v hv] using hmem
  · obtain ⟨s', hs', hmem⟩ := first_change Q.step Q.moving (fun a => Q.current a v)
      (fun hstep hne => Q.change_exposes hstep v hv hne) hs heq
    exact ⟨s', hs', by simpa only [Q.initial_attachments v hv] using hmem⟩

/-- Derive the finite incidence certificate from abstract rotation dynamics.
In particular, the original-attachment containment is proved, not assumed. -/
theorem closure : Closure D (Q.moving Q.initial) Q.reachableEndpoints where
  subset_terminals := by
    classical
    exact Finset.filter_subset _ _
  root_mem := Q.moving_mem_reachable Relation.ReflTransGen.refl
  root_endpoint := Q.initial_endpoint
  only_endpoint := by
    intro t ht htend
    obtain ⟨s, hs, rfl⟩ := Q.mem_reachableEndpoints.mp ht
    exact Q.only_initial_endpoint s hs htend
  original_hit := by
    intro v hv hneighbor
    obtain ⟨t, ht, hadj⟩ := hneighbor
    obtain ⟨s, hs, rfl⟩ := Q.mem_reachableEndpoints.mp ht
    obtain ⟨s', hs', hmem⟩ := Q.original_attachment_reachable hs hv hadj
    exact ⟨Q.moving s', Finset.mem_inter.mpr ⟨hmem, Q.moving_mem_reachable hs'⟩⟩

/-- The sharp bound for the actual finite set of reachable moving endpoints. -/
theorem degree_sum_le (hpair : D.PairComplete) {r : ℕ} (hr : 2 ≤ r)
    (hdegree : ∀ v ∈ D.used, D.helperDegree v ≤ r) :
    ∑ t ∈ Q.reachableEndpoints, D.usedDegree t ≤
      (r - 1) * (Q.reachableEndpoints.card - 1) :=
  Q.closure.degree_sum_le hpair hr hdegree

/-- A reachable *state* whose moving terminal has used-helper degree at most
`r-2`. The finite-set existence theorem is therefore usable by later genuine
path-cover states; it does not merely return an unconnected numerical witness. -/
theorem exists_reachable_low_degree (hpair : D.PairComplete) {r : ℕ} (hr : 2 ≤ r)
    (hdegree : ∀ v ∈ D.used, D.helperDegree v ≤ r) :
    ∃ s, Relation.ReflTransGen Q.step Q.initial s ∧ D.usedDegree (Q.moving s) ≤ r - 2 := by
  obtain ⟨t, ht, hdegree_t⟩ := Q.closure.exists_low_degree hpair hr hdegree
  obtain ⟨s, hs, hst⟩ := Q.mem_reachableEndpoints.mp ht
  exact ⟨s, hs, by simpa only [hst] using hdegree_t⟩

end Dynamics

end RotationClosure
