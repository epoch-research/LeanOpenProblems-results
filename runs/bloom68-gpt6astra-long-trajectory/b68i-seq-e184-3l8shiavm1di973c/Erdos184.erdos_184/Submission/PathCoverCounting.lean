import Submission.RotationClosure

/-!
# Finite cover-state minimization and unused-helper counting

This is the abstract minimization/counting step of HP §§3–4 and the BR audit
§3.3, built on `RotationClosure`. It is **not** an instantiation by graph paths.

`CoverSystem` has a nonempty finite state space, actual endpoint/attachment and
helper finsets, and a partition of endpoints into two-element fibers with one
representative per abstract path. Its fixed mandatory-pair count is `m`, and
`used.card + pathCount = m`. `Rotations` is an explicit input interface: a step
preserves the used set and path count, replaces exactly one endpoint by a fresh
one, and exposes an old attachment whenever a helper changes. It supplies a
step through every used neighbor. From these properties we **construct** a
`RotationClosure.Dynamics` for every state and every one of its endpoints.

`MergeProperty` is another input **property**, not a Lean axiom: endpoints on
distinct paths sharing an unused neighbor admit some state of smaller path
count. No legality, acyclicity, or physical matching preservation is asserted
without an eventual graph realization of these interfaces.

The finite lexicographic minimum first minimizes path count, then the actual
sum of endpoint used-helper degrees. All its endpoints have degree at most
`r - 2 : ℕ` (i.e. `max(0,r-2)`, including `r < 2`). Representative unused
neighborhoods are proved pairwise disjoint; their union cardinality is their
sum. If all terminal degrees are at least the real number `a`, this proves

* `p * (a - max 0 (r - 2)) ≤ |unused| = u - m + p` over `ℝ`;
* `p ≤ u / (a - max 0 (r - 2))` when the denominator is positive.

The real formulation avoids truncated subtraction in `u - m + p` and also
allows nonintegral lower degree bounds. A natural-number counting API is
provided as well. No weighted filtering, probability law, bulk closing, or
Erdős–Gallai statement is claimed here.
-/

open scoped BigOperators

namespace PathCoverCounting

variable {T U State : Type*} [DecidableEq T] [DecidableEq U] [Fintype State]

/-- Abstract admissible covers. `path s e` is the representative labeling the
path of endpoint `e`; its values on nonendpoints are immaterial. The interface
records incidences and endpoint partitions, not underlying physical paths. -/
structure CoverSystem (T U State : Type*) [DecidableEq T] [DecidableEq U]
    [Fintype State] where
  nonempty : Nonempty State
  terminals : Finset T
  helpers : Finset U
  adjacent : T → U → Prop
  mandatoryPairs : ℕ
  used : State → Finset U
  used_subset : ∀ s, used s ⊆ helpers
  endpoints : State → Finset T
  endpoints_subset : ∀ s, endpoints s ⊆ terminals
  attachments : State → U → Finset T
  attachments_subset : ∀ s v, v ∈ used s → attachments s v ⊆ terminals
  attachments_adjacent : ∀ s v, v ∈ used s → ∀ t ∈ attachments s v, adjacent t v
  attachments_pair : ∀ s v, v ∈ used s → (attachments s v).card = 2
  endpoint_unattached : ∀ s t, t ∈ endpoints s → ∀ v ∈ used s, t ∉ attachments s v
  nonendpoint_unique : ∀ s t, t ∈ terminals → t ∉ endpoints s →
    ∃! v, v ∈ used s ∧ t ∈ attachments s v
  representatives : State → Finset T
  representatives_subset : ∀ s, representatives s ⊆ endpoints s
  path : State → T → T
  path_mem : ∀ s t, t ∈ endpoints s → path s t ∈ representatives s
  path_representative : ∀ s t, t ∈ representatives s → path s t = t
  two_endpoints : ∀ s t, t ∈ representatives s →
    ((endpoints s).filter (fun e => path s e = t)).card = 2
  helper_count : ∀ s, (used s).card + (representatives s).card = mandatoryPairs

namespace CoverSystem

variable (C : CoverSystem T U State)

/-- The path count is the cardinality of the actual representative finset. -/
def pathCount (s : State) : ℕ := (C.representatives s).card

/-- Attachment data at a chosen cover, used as the original data for rotations. -/
def attachmentSystem (s : State) : RotationClosure.AttachmentSystem T U where
  terminals := C.terminals
  helpers := C.helpers
  used := C.used s
  used_subset := C.used_subset s
  adjacent := C.adjacent
  original := C.attachments s
  original_subset := C.attachments_subset s
  original_adjacent := C.attachments_adjacent s
  original_card_le_two := fun v hv => (C.attachments_pair s v hv).le
  endpoints := C.endpoints s
  endpoints_subset := C.endpoints_subset s
  endpoint_unattached := C.endpoint_unattached s
  nonendpoint_unique := C.nonendpoint_unique s

lemma pairComplete (s : State) : (C.attachmentSystem s).PairComplete :=
  C.attachments_pair s

/-- All helper neighbors of a terminal, independent of the cover. -/
noncomputable def neighbors (t : T) : Finset U := by
  classical
  exact C.helpers.filter (C.adjacent t)

/-- All terminal neighbors of a helper, independent of the cover. -/
noncomputable def helperNeighbors (v : U) : Finset T := by
  classical
  exact C.terminals.filter (fun t => C.adjacent t v)

noncomputable def degree (t : T) : ℕ := (C.neighbors t).card
noncomputable def helperDegree (v : U) : ℕ := (C.helperNeighbors v).card
noncomputable def usedNeighbors (s : State) (t : T) : Finset U :=
  (C.attachmentSystem s).usedNeighbors t
noncomputable def usedDegree (s : State) (t : T) : ℕ := (C.usedNeighbors s t).card

/-- The available unused helper supply, not an assumed scalar resource. -/
def unused (s : State) : Finset U := C.helpers \ C.used s

noncomputable def unusedNeighbors (s : State) (t : T) : Finset U := by
  classical
  exact (C.unused s).filter (C.adjacent t)

/-- The endpoint potential is an actual finite sum. -/
noncomputable def potential (s : State) : ℕ := ∑ e ∈ C.endpoints s, C.usedDegree s e

@[simp] lemma mem_neighbors {t : T} {v : U} :
    v ∈ C.neighbors t ↔ v ∈ C.helpers ∧ C.adjacent t v := by
  classical
  simp [neighbors]

@[simp] lemma mem_helperNeighbors {t : T} {v : U} :
    t ∈ C.helperNeighbors v ↔ t ∈ C.terminals ∧ C.adjacent t v := by
  classical
  simp [helperNeighbors]

@[simp] lemma mem_usedNeighbors {s : State} {t : T} {v : U} :
    v ∈ C.usedNeighbors s t ↔ v ∈ C.used s ∧ C.adjacent t v := by
  exact (C.attachmentSystem s).mem_usedNeighbors

@[simp] lemma mem_unused {s : State} {v : U} :
    v ∈ C.unused s ↔ v ∈ C.helpers ∧ v ∉ C.used s := Finset.mem_sdiff

@[simp] lemma mem_unusedNeighbors {s : State} {t : T} {v : U} :
    v ∈ C.unusedNeighbors s t ↔ v ∈ C.unused s ∧ C.adjacent t v := by
  classical
  simp [unusedNeighbors]

lemma pathCount_le (s : State) : C.pathCount s ≤ C.mandatoryPairs := by
  have := C.helper_count s
  simp only [pathCount]
  omega

lemma used_card (s : State) : (C.used s).card = C.mandatoryPairs - C.pathCount s := by
  have := C.helper_count s
  simp only [pathCount]
  omega

/-- Count the two-element endpoint fibers, rather than assuming `|E| = 2p`. -/
theorem endpoints_card (s : State) : (C.endpoints s).card = 2 * C.pathCount s := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (C.path_mem s)]
  calc
    _ = ∑ _t ∈ C.representatives s, 2 := by
      apply Finset.sum_congr rfl
      exact C.two_endpoints s
    _ = 2 * C.pathCount s := by simp [pathCount, Nat.mul_comm]

lemma pathCount_eq_of_used_eq {s s' : State} (h : C.used s' = C.used s) :
    C.pathCount s' = C.pathCount s := by
  have h₁ := C.helper_count s
  have h₂ := C.helper_count s'
  rw [h] at h₂
  simp only [pathCount]
  omega

lemma usedDegree_eq_of_used_eq {s s' : State} (h : C.used s' = C.used s) (t : T) :
    C.usedDegree s' t = C.usedDegree s t := by
  apply congrArg Finset.card
  ext v
  simp only [C.mem_usedNeighbors, h]

/-- Split actual neighbor finsets into used and unused neighbors. -/
theorem degree_split (s : State) (t : T) :
    C.usedDegree s t + (C.unusedNeighbors s t).card = C.degree t := by
  have hsub : C.usedNeighbors s t ⊆ C.neighbors t := by
    intro v hv
    obtain ⟨hv, ha⟩ := C.mem_usedNeighbors.mp hv
    exact C.mem_neighbors.mpr ⟨C.used_subset s hv, ha⟩
  have hdiff : C.neighbors t \ C.usedNeighbors s t = C.unusedNeighbors s t := by
    ext v
    simp only [Finset.mem_sdiff, C.mem_neighbors, C.mem_usedNeighbors,
      C.mem_unusedNeighbors, C.mem_unused]
    tauto
  have h := Finset.card_sdiff_add_card_eq_card hsub
  rw [hdiff] at h
  exact (Nat.add_comm _ _).trans h

lemma unused_card (s : State) : (C.unused s).card = C.helpers.card - (C.used s).card :=
  Finset.card_sdiff_of_subset (C.used_subset s)

/-- A subtraction-free exact version, valid even when `u < m`. -/
theorem unused_card_balance (s : State) :
    (C.unused s).card + C.mandatoryPairs = C.helpers.card + C.pathCount s := by
  have h := Finset.card_sdiff_add_card_eq_card (C.used_subset s)
  have hm := C.helper_count s
  change (C.unused s).card + (C.used s).card = C.helpers.card at h
  simp only [pathCount]
  omega

/-- The precise HP resource identity, with subtraction in the reals. -/
theorem unused_card_real (s : State) :
    ((C.unused s).card : ℝ) = (C.helpers.card : ℝ) - C.mandatoryPairs + C.pathCount s := by
  have h : ((C.unused s).card : ℝ) + C.mandatoryPairs =
      (C.helpers.card : ℝ) + C.pathCount s := by
    exact_mod_cast C.unused_card_balance s
  linarith

/-- Two distinct attachments rule out every used helper when `r < 2`. -/
theorem used_eq_empty_of_rank_lt_two {r : ℕ} (hr : r < 2)
    (hdegree : ∀ v ∈ C.helpers, C.helperDegree v ≤ r) (s : State) : C.used s = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hsub : C.attachments s v ⊆ C.helperNeighbors v := by
    intro t ht
    exact C.mem_helperNeighbors.mpr
      ⟨C.attachments_subset s v hv ht, C.attachments_adjacent s v hv t ht⟩
  have hcard := Finset.card_le_card hsub
  rw [C.attachments_pair s v hv] at hcard
  have hbound := hdegree v (C.used_subset s hv)
  change (C.helperNeighbors v).card ≤ r at hbound
  omega

/-- Minimum of the potential among covers with exactly this used-helper set. -/
def UsedMinimum (s : State) : Prop :=
  ∀ s', C.used s' = C.used s → C.potential s ≤ C.potential s'

/-- First minimize path count; among all ties, minimize endpoint potential. -/
structure LexMinimum (s : State) : Prop where
  paths : ∀ s', C.pathCount s ≤ C.pathCount s'
  potential : ∀ s', C.pathCount s' = C.pathCount s → C.potential s ≤ C.potential s'

/-- A genuine two-stage finite minimization, with no numerical minimum premise. -/
theorem exists_lexMinimum : ∃ s, C.LexMinimum s := by
  classical
  let : Nonempty State := C.nonempty
  obtain ⟨s₀, _, hs₀⟩ := Finset.univ.exists_min_image C.pathCount Finset.univ_nonempty
  let ties := Finset.univ.filter (fun s => C.pathCount s = C.pathCount s₀)
  have hne : ties.Nonempty := ⟨s₀, by simp [ties]⟩
  obtain ⟨s, hs, hmin⟩ := ties.exists_min_image C.potential hne
  have heq : C.pathCount s = C.pathCount s₀ := (Finset.mem_filter.mp hs).2
  refine ⟨s, ⟨?_, ?_⟩⟩
  · intro s'
    rw [heq]
    exact hs₀ s' (Finset.mem_univ _)
  · intro s' hp
    exact hmin s' (by simp [ties, hp, heq])

/-- Finite potential minimization in any prescribed feasible used-set fiber. -/
theorem exists_usedMinimum (s₀ : State) :
    ∃ s, C.used s = C.used s₀ ∧ C.UsedMinimum s := by
  classical
  let fiber := Finset.univ.filter (fun s => C.used s = C.used s₀)
  obtain ⟨s, hs, hmin⟩ := fiber.exists_min_image C.potential ⟨s₀, by simp [fiber]⟩
  have heq : C.used s = C.used s₀ := (Finset.mem_filter.mp hs).2
  refine ⟨s, heq, ?_⟩
  intro s' hused
  exact hmin s' (by simp [fiber, hused, heq])

lemma LexMinimum.usedMinimum {s : State} (h : C.LexMinimum s) : C.UsedMinimum s := by
  intro s' hused
  exact h.potential s' (C.pathCount_eq_of_used_eq hused)

/-- Exact finite-sum change when precisely one endpoint is replaced and the
used-helper set stays fixed. The inserted endpoint must not be a fixed one. -/
theorem potential_replace {s s' : State} {e z : T}
    (he : e ∈ C.endpoints s) (hu : C.used s' = C.used s)
    (hz : z ∉ (C.endpoints s).erase e)
    (hend : C.endpoints s' = insert z ((C.endpoints s).erase e)) :
    C.potential s' + C.usedDegree s e = C.potential s + C.usedDegree s z := by
  classical
  have hsum := Finset.sum_erase_add (C.endpoints s) (C.usedDegree s) he
  have hnew : C.potential s' = C.usedDegree s z +
      ∑ t ∈ (C.endpoints s).erase e, C.usedDegree s t := by
    simp only [potential, hend, C.usedDegree_eq_of_used_eq hu, Finset.sum_insert hz]
  rw [hnew]
  unfold potential
  omega

end CoverSystem

variable (C : CoverSystem T U State)

/-- Legal pointed-state rotations, supplied by a future application. These are
input properties, not consequences of finite incidence data alone. -/
structure Rotations where
  step : (State × T) → (State × T) → Prop
  source_endpoint : ∀ {q q'}, step q q' → q.2 ∈ C.endpoints q.1
  used_preserved : ∀ {q q'}, step q q' → C.used q'.1 = C.used q.1
  paths_preserved : ∀ {q q'}, step q q' → C.pathCount q'.1 = C.pathCount q.1
  fresh : ∀ {q q'}, step q q' → q'.2 ∉ C.endpoints q.1
  endpoints_replace : ∀ {q q'}, step q q' →
    C.endpoints q'.1 = insert q'.2 ((C.endpoints q.1).erase q.2)
  change_exposes : ∀ {q q'}, step q q' → ∀ v ∈ C.used q.1,
    C.attachments q.1 v ≠ C.attachments q'.1 v → q'.2 ∈ C.attachments q.1 v
  rotate : ∀ s e, e ∈ C.endpoints s → ∀ v ∈ C.used s, C.adjacent e v →
    ∃ q', step (s, e) q' ∧ q'.2 ∈ C.attachments s v

namespace Rotations

variable {C} (R : Rotations C)

include R

/-- The full invariant along a rotation sequence: all other endpoint vertices
are fixed, the moving endpoint is separate from them, and `S` and `p` agree. -/
theorem reachable_invariants {s : State} {e : T} (he : e ∈ C.endpoints s)
    {q : State × T} (hq : Relation.ReflTransGen R.step (s, e) q) :
    C.used q.1 = C.used s ∧ C.pathCount q.1 = C.pathCount s ∧
    C.endpoints q.1 = insert q.2 ((C.endpoints s).erase e) ∧
    q.2 ∉ (C.endpoints s).erase e := by
  induction hq with
  | refl => exact ⟨rfl, rfl, (Finset.insert_erase he).symm, Finset.notMem_erase _ _⟩
  | @tail a b ha hab ih =>
    obtain ⟨hu, hp, hend, hfresh⟩ := ih
    refine ⟨(R.used_preserved hab).trans hu, (R.paths_preserved hab).trans hp, ?_, ?_⟩
    · rw [R.endpoints_replace hab, hend, Finset.erase_insert hfresh]
    · intro hb
      exact R.fresh hab (hend ▸ Finset.mem_insert_of_mem hb)

lemma reachable_endpoint {s : State} {e : T} (he : e ∈ C.endpoints s)
    {q : State × T} (hq : Relation.ReflTransGen R.step (s, e) q) :
    q.2 ∈ C.endpoints q.1 := by
  rw [(R.reachable_invariants he hq).2.2.1]
  exact Finset.mem_insert_self _ _

/-- Restrict steps to the initial used-set fiber. `Dynamics.change_exposes`
quantifies over all its steps (not just reachable ones), so this restriction is
needed even though reachable base rotations already preserve the used set. -/
def fiberStep (s : State) (q q' : State × T) : Prop :=
  R.step q q' ∧ C.used q.1 = C.used s

lemma forget_fiber_reachable {s : State} {e : T} {q : State × T}
    (hq : Relation.ReflTransGen (R.fiberStep s) (s, e) q) :
    Relation.ReflTransGen R.step (s, e) q :=
  Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ hq

/-- Restricting to the fiber loses no rotation sequence from the chosen root. -/
lemma lift_fiber_reachable {s : State} {e : T} (he : e ∈ C.endpoints s)
    {q : State × T} (hq : Relation.ReflTransGen R.step (s, e) q) :
    Relation.ReflTransGen (R.fiberStep s) (s, e) q := by
  induction hq with
  | refl => exact Relation.ReflTransGen.refl
  | tail ha hab ih => exact ih.tail ⟨hab, (R.reachable_invariants he ha).1⟩

/-- Construct the previous module's dynamics for *every* endpoint, including
its original-endpoint exclusion, from the one-endpoint step invariant. -/
def dynamics (s : State) (e : T) (he : e ∈ C.endpoints s) :
    RotationClosure.Dynamics (C.attachmentSystem s) (State × T) where
  step := R.fiberStep s
  moving := Prod.snd
  current := fun q => C.attachments q.1
  initial := (s, e)
  initial_attachments := fun _ _ => rfl
  initial_endpoint := he
  moving_mem := fun _ hq => C.endpoints_subset _ (R.reachable_endpoint he (R.forget_fiber_reachable hq))
  only_initial_endpoint := by
    intro q hq hmem
    by_contra hne
    exact (R.reachable_invariants he (R.forget_fiber_reachable hq)).2.2.2
      (Finset.mem_erase.mpr ⟨hne, hmem⟩)
  change_exposes := by
    intro q q' hstep v hv hchange
    apply R.change_exposes hstep.1 v _ hchange
    rw [hstep.2]
    exact hv
  rotate := by
    intro q hq v hv hadj
    have hraw := R.forget_fiber_reachable hq
    have hu := (R.reachable_invariants he hraw).1
    have hv' : v ∈ C.used q.1 := by rw [hu]; exact hv
    obtain ⟨q', hstep, hmem⟩ := R.rotate q.1 q.2 (R.reachable_endpoint he hraw) v hv' hadj
    exact ⟨q', ⟨hstep, hu⟩, hmem⟩

/-- A reachable low-degree moving endpoint cannot improve a potential minimum. -/
theorem usedDegree_le_reachable {s : State} (hmin : C.UsedMinimum s)
    {e : T} (he : e ∈ C.endpoints s) {q : State × T}
    (hq : Relation.ReflTransGen R.step (s, e) q) :
    C.usedDegree s e ≤ C.usedDegree s q.2 := by
  obtain ⟨hu, _, hend, hz⟩ := R.reachable_invariants he hq
  have hpot := C.potential_replace he hu hz hend
  have hle := hmin q.1 hu
  omega

/-- Simultaneous endpoint balance. For `r ≥ 2` the low-degree witness is
returned by `RotationClosure`; for `r < 2` pair attachments force `used = ∅`. -/
theorem endpoint_balance {r : ℕ}
    (hdegree : ∀ v ∈ C.helpers, C.helperDegree v ≤ r)
    {s : State} (hmin : C.UsedMinimum s) :
    ∀ e ∈ C.endpoints s, C.usedDegree s e ≤ r - 2 := by
  intro e he
  by_cases hr : 2 ≤ r
  · obtain ⟨q, hq, hlow⟩ := (R.dynamics s e he).exists_reachable_low_degree
      (C.pairComplete s) hr (fun v hv => hdegree v (C.used_subset s hv))
    exact (R.usedDegree_le_reachable hmin he (R.forget_fiber_reachable hq)).trans hlow
  · have hu := C.used_eq_empty_of_rank_lt_two (by omega : r < 2) hdegree s
    have hz : C.usedNeighbors s e = ∅ := by
      ext v
      simp only [C.mem_usedNeighbors, hu, Finset.notMem_empty, false_and]
    simp only [CoverSystem.usedDegree, hz, Finset.card_empty, Nat.zero_le]

/-- In particular, every lexicographic minimum is balanced at every endpoint. -/
theorem lexMinimum_endpoint_balance {r : ℕ}
    (hdegree : ∀ v ∈ C.helpers, C.helperDegree v ≤ r)
    {s : State} (hmin : C.LexMinimum s) :
    ∀ e ∈ C.endpoints s, C.usedDegree s e ≤ r - 2 :=
  R.endpoint_balance hdegree (hmin.usedMinimum C)

/-- The fixed-used-set version of simultaneous balancing. -/
theorem exists_balanced_same_used {r : ℕ}
    (hdegree : ∀ v ∈ C.helpers, C.helperDegree v ≤ r) (s₀ : State) :
    ∃ s, C.used s = C.used s₀ ∧ C.pathCount s = C.pathCount s₀ ∧
      ∀ e ∈ C.endpoints s, C.usedDegree s e ≤ r - 2 := by
  obtain ⟨s, hu, hmin⟩ := C.exists_usedMinimum s₀
  exact ⟨s, hu, C.pathCount_eq_of_used_eq hu, R.endpoint_balance hdegree hmin⟩

end Rotations

/-- The merge assumption is an input property of the abstract cover system.
Only existence of a smaller admissible state is required; it is not inferred
from incidence data or postulated as a new logical axiom. -/
def MergeProperty : Prop :=
  ∀ s e, e ∈ C.endpoints s → ∀ f, f ∈ C.endpoints s →
    C.path s e ≠ C.path s f → ∀ v ∈ C.unused s,
    C.adjacent e v → C.adjacent f v → ∃ s', C.pathCount s' < C.pathCount s

namespace CoverSystem

variable {C}

/-- Minimum path count rules out shared unused neighbors across distinct paths. -/
theorem disjoint_unusedNeighbors (hmerge : MergeProperty C) {s : State}
    (hmin : ∀ s', C.pathCount s ≤ C.pathCount s') {e f : T}
    (he : e ∈ C.endpoints s) (hf : f ∈ C.endpoints s)
    (hpath : C.path s e ≠ C.path s f) :
    Disjoint (C.unusedNeighbors s e) (C.unusedNeighbors s f) := by
  apply Finset.disjoint_left.mpr
  intro v heV hfV
  obtain ⟨hv, ha⟩ := C.mem_unusedNeighbors.mp heV
  obtain ⟨_, hb⟩ := C.mem_unusedNeighbors.mp hfV
  obtain ⟨s', hs'⟩ := hmerge s e he f hf hpath v hv ha hb
  exact (not_lt_of_ge (hmin s')) hs'

/-- Distinct representatives label distinct paths, so their neighborhoods form
an actual pairwise-disjoint family of finite sets. -/
theorem representative_neighbors_pairwiseDisjoint (hmerge : MergeProperty C) {s : State}
    (hmin : ∀ s', C.pathCount s ≤ C.pathCount s') :
    (C.representatives s : Set T).PairwiseDisjoint (C.unusedNeighbors s) := by
  intro e he f hf hne
  apply disjoint_unusedNeighbors hmerge hmin (C.representatives_subset s he)
    (C.representatives_subset s hf)
  simpa only [C.path_representative s e he, C.path_representative s f hf] using hne

/-- The exact disjoint-union count behind the path-cover estimate. -/
theorem representative_neighbors_card (hmerge : MergeProperty C) {s : State}
    (hmin : ∀ s', C.pathCount s ≤ C.pathCount s') :
    ((C.representatives s).biUnion (C.unusedNeighbors s)).card =
      ∑ e ∈ C.representatives s, (C.unusedNeighbors s e).card :=
  Finset.card_biUnion (representative_neighbors_pairwiseDisjoint hmerge hmin)

/-- Count the union inside the actual unused helper supply. -/
theorem sum_unusedNeighbors_le (hmerge : MergeProperty C) {s : State}
    (hmin : ∀ s', C.pathCount s ≤ C.pathCount s') :
    ∑ e ∈ C.representatives s, (C.unusedNeighbors s e).card ≤ (C.unused s).card := by
  rw [← representative_neighbors_card hmerge hmin]
  apply Finset.card_le_card
  apply Finset.biUnion_subset.mpr
  intro e _ v hv
  exact (C.mem_unusedNeighbors.mp hv).1

/-- Natural-number version of the actual disjoint-neighborhood count. -/
theorem count_unused_nat (hmerge : MergeProperty C) {s : State}
    (hmin : ∀ s', C.pathCount s ≤ C.pathCount s') {a b : ℕ}
    (hdegree : ∀ t ∈ C.terminals, a ≤ C.degree t)
    (hbalance : ∀ e ∈ C.endpoints s, C.usedDegree s e ≤ b) :
    C.pathCount s * (a - b) ≤ (C.unused s).card := by
  calc
    C.pathCount s * (a - b) = ∑ _e ∈ C.representatives s, (a - b) := by
      simp [pathCount]
    _ ≤ ∑ e ∈ C.representatives s, (C.unusedNeighbors s e).card := by
      apply Finset.sum_le_sum
      intro e he
      have hend := C.representatives_subset s he
      have hd := hdegree e (C.endpoints_subset s hend)
      have hb := hbalance e hend
      have hs := C.degree_split s e
      omega
    _ ≤ (C.unused s).card := sum_unusedNeighbors_le hmerge hmin

/-- A real lower degree bound is useful for future filtered incidence graphs;
its proof still sums actual finite neighborhood cardinalities. -/
theorem count_unused_real (hmerge : MergeProperty C) {s : State}
    (hmin : ∀ s', C.pathCount s ≤ C.pathCount s') {a : ℝ} {b : ℕ}
    (hdegree : ∀ t ∈ C.terminals, a ≤ (C.degree t : ℝ))
    (hbalance : ∀ e ∈ C.endpoints s, C.usedDegree s e ≤ b) :
    (C.pathCount s : ℝ) * (a - b) ≤ (C.unused s).card := by
  calc
    (C.pathCount s : ℝ) * (a - b) = ∑ _e ∈ C.representatives s, (a - b) := by
      simp [pathCount, mul_sub]
    _ ≤ ∑ e ∈ C.representatives s, ((C.unusedNeighbors s e).card : ℝ) := by
      apply Finset.sum_le_sum
      intro e he
      have hend := C.representatives_subset s he
      have hd := hdegree e (C.endpoints_subset s hend)
      have hb : (C.usedDegree s e : ℝ) ≤ b := by exact_mod_cast hbalance e hend
      have hs : (C.usedDegree s e : ℝ) + (C.unusedNeighbors s e).card = C.degree e := by
        exact_mod_cast C.degree_split s e
      linarith
    _ ≤ (C.unused s).card := by exact_mod_cast sum_unusedNeighbors_le hmerge hmin

end CoverSystem

/-- Natural subtraction is exactly the nonnegative cutoff in HP, even for
helper degree bounds zero and one. -/
theorem cutoff_cast (r : ℕ) : ((r - 2 : ℕ) : ℝ) = max 0 ((r : ℝ) - 2) := by
  by_cases hr : 2 ≤ r
  · rw [Nat.cast_sub hr, Nat.cast_ofNat]
    have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    exact (max_eq_right (by linarith)).symm
  · have hr' : (r : ℝ) ≤ 2 := by exact_mod_cast (by omega : r ≤ 2)
    rw [Nat.sub_eq_zero_of_le (by omega : r ≤ 2)]
    simp only [Nat.cast_zero, max_eq_left (by linarith : (r : ℝ) - 2 ≤ 0)]

namespace CoverSystem

variable {C} (R : Rotations C) (hmerge : MergeProperty C)

include R hmerge

/-- The HP inequality at a lexicographic minimum. The endpoint balance and the
pairwise-disjoint counts are conclusions, not assumed scalar inequalities. -/
theorem LexMinimum.count_bound {s : State} (hmin : C.LexMinimum s) {r : ℕ}
    (hupper : ∀ v ∈ C.helpers, C.helperDegree v ≤ r) {a : ℝ}
    (hlower : ∀ t ∈ C.terminals, a ≤ (C.degree t : ℝ)) :
    (C.pathCount s : ℝ) * (a - max 0 ((r : ℝ) - 2)) ≤
      (C.helpers.card : ℝ) - C.mandatoryPairs + C.pathCount s := by
  rw [← cutoff_cast r, ← C.unused_card_real s]
  exact count_unused_real hmerge hmin.paths hlower (R.lexMinimum_endpoint_balance hupper hmin)

/-- The simpler division bound uses `|unused| ≤ u`, not a potentially
truncated natural-number rearrangement of `u - m + p`. -/
theorem LexMinimum.div_bound {s : State} (hmin : C.LexMinimum s) {r : ℕ}
    (hupper : ∀ v ∈ C.helpers, C.helperDegree v ≤ r) {a : ℝ}
    (hlower : ∀ t ∈ C.terminals, a ≤ (C.degree t : ℝ))
    (hpositive : 0 < a - max 0 ((r : ℝ) - 2)) :
    (C.pathCount s : ℝ) ≤ (C.helpers.card : ℝ) / (a - max 0 ((r : ℝ) - 2)) := by
  apply (le_div_iff₀ hpositive).mpr
  have h := count_unused_real hmerge hmin.paths hlower
    (R.lexMinimum_endpoint_balance hupper hmin)
  rw [cutoff_cast r] at h
  have hsub : (C.unused s).card ≤ C.helpers.card := Finset.card_le_card Finset.sdiff_subset
  exact h.trans (by exact_mod_cast hsub)

/-- Natural-number floor-division form, with a positive natural denominator. -/
theorem LexMinimum.nat_div_bound {s : State} (hmin : C.LexMinimum s) {r a : ℕ}
    (hupper : ∀ v ∈ C.helpers, C.helperDegree v ≤ r)
    (hlower : ∀ t ∈ C.terminals, a ≤ C.degree t) (hpositive : 0 < a - (r - 2)) :
    C.pathCount s ≤ C.helpers.card / (a - (r - 2)) := by
  apply (Nat.le_div_iff_mul_le hpositive).mpr
  exact (count_unused_nat hmerge hmin.paths hlower
    (R.lexMinimum_endpoint_balance hupper hmin)).trans
      (Finset.card_le_card Finset.sdiff_subset)

/-- A simultaneously minimum-path, minimum-potential, endpoint-balanced and
counted state exists in every finite system supplying the two legal operations. -/
theorem exists_balanced_counted {r : ℕ}
    (hupper : ∀ v ∈ C.helpers, C.helperDegree v ≤ r) {a : ℝ}
    (hlower : ∀ t ∈ C.terminals, a ≤ (C.degree t : ℝ)) :
    ∃ s, C.LexMinimum s ∧
      (∀ e ∈ C.endpoints s, C.usedDegree s e ≤ r - 2) ∧
      (C.pathCount s : ℝ) * (a - max 0 ((r : ℝ) - 2)) ≤
        (C.helpers.card : ℝ) - C.mandatoryPairs + C.pathCount s := by
  obtain ⟨s, hs⟩ := C.exists_lexMinimum
  exact ⟨s, hs, R.lexMinimum_endpoint_balance hupper hs,
    hs.count_bound R hmerge hupper hlower⟩

/-- The positive-denominator existence theorem, retaining the stronger count
and all-endpoint balance in addition to the requested ratio bound. -/
theorem exists_pathCover_bound {r : ℕ}
    (hupper : ∀ v ∈ C.helpers, C.helperDegree v ≤ r) {a : ℝ}
    (hlower : ∀ t ∈ C.terminals, a ≤ (C.degree t : ℝ))
    (hpositive : 0 < a - max 0 ((r : ℝ) - 2)) :
    ∃ s, C.LexMinimum s ∧
      (∀ e ∈ C.endpoints s, C.usedDegree s e ≤ r - 2) ∧
      (C.pathCount s : ℝ) * (a - max 0 ((r : ℝ) - 2)) ≤
        (C.helpers.card : ℝ) - C.mandatoryPairs + C.pathCount s ∧
      (C.pathCount s : ℝ) ≤ (C.helpers.card : ℝ) / (a - max 0 ((r : ℝ) - 2)) := by
  obtain ⟨s, hs, hb, hc⟩ := exists_balanced_counted R hmerge hupper hlower
  exact ⟨s, hs, hb, hc, hs.div_bound R hmerge hupper hlower hpositive⟩

end CoverSystem

end PathCoverCounting
