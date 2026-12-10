import FormalConjecturesUtil

/-!
# A finite online token store and its immutable ledger

This module is independent of graphs. A token has a source, an auxiliary key, and
an immutable finite resource footprint. A step may emit one nonempty good batch
of stored tokens, and then creates exactly one token of a fresh source. Resource
freshness is always checked against **all created tokens**, never just the store.

The structural invariant records an exact partition of history into the store
and disjoint emitted batches. The weighted invariant charges each emitted batch
at least a fixed real threshold. Finite runs expose actual source coverage, not
an assumed final decomposition.
-/

namespace TokenStore

universe uT uE uI uK

/-- History, the current store, and the (unordered) collection of emitted batches. -/
structure State (T : Type uT) where
  created : Finset T
  stored : Finset T
  emitted : Finset (Finset T)

variable {T : Type uT} {E : Type uE} {I : Type uI} {K : Type uK}

namespace State

/-- No tokens have yet been created. -/
def empty : State T := ⟨∅, ∅, ∅⟩

@[simp] theorem empty_created : (empty : State T).created = ∅ := rfl
@[simp] theorem empty_stored : (empty : State T).stored = ∅ := rfl
@[simp] theorem empty_emitted : (empty : State T).emitted = ∅ := rfl

variable [DecidableEq T]

/-- Tokens permanently spent in emitted batches. -/
def spent (s : State T) : Finset T := s.emitted.biUnion id

/-- Emit a batch. Validity requires that it is a nonempty subset of the store. -/
def emit (s : State T) (B : Finset T) : State T :=
  ⟨s.created, s.stored \ B, insert B s.emitted⟩

/-- Create one token. Validity requires a fresh source, key, and footprint. -/
def insert (s : State T) (t : T) : State T :=
  ⟨Insert.insert t s.created, Insert.insert t s.stored, s.emitted⟩

@[simp] theorem empty_spent : (empty : State T).spent = ∅ := by simp [spent, empty]
@[simp] theorem emit_created (s : State T) (B : Finset T) :
    (s.emit B).created = s.created := rfl
@[simp] theorem emit_stored (s : State T) (B : Finset T) :
    (s.emit B).stored = s.stored \ B := rfl
@[simp] theorem emit_emitted (s : State T) (B : Finset T) :
    (s.emit B).emitted = Insert.insert B s.emitted := rfl
@[simp] theorem emit_spent (s : State T) (B : Finset T) :
    (s.emit B).spent = B ∪ s.spent := by simp [spent, emit]
@[simp] theorem insert_created (s : State T) (t : T) :
    (s.insert t).created = Insert.insert t s.created := rfl
@[simp] theorem insert_stored (s : State T) (t : T) :
    (s.insert t).stored = Insert.insert t s.stored := rfl
@[simp] theorem insert_emitted (s : State T) (t : T) :
    (s.insert t).emitted = s.emitted := rfl
@[simp] theorem insert_spent (s : State T) (t : T) :
    (s.insert t).spent = s.spent := rfl

end State

variable [DecidableEq T]

/-- All invariants are about actual finite sets. In particular, source and
resource injectivity concern the entire immutable creation history. -/
structure Valid (source : T → I) (key : T → K) (resources : T → Finset E)
    (GoodBatch : Finset T → Prop) (w : T → ℝ) (τ : ℝ) (s : State T) : Prop where
  partition : s.stored ∪ s.spent = s.created
  stored_disjoint_spent : Disjoint s.stored s.spent
  batches_pairwise : (s.emitted : Set (Finset T)).PairwiseDisjoint id
  batches_nonempty : ∀ B ∈ s.emitted, B.Nonempty
  batches_good : ∀ B ∈ s.emitted, GoodBatch B
  batches_heavy : ∀ B ∈ s.emitted, τ ≤ ∑ t ∈ B, w t
  source_injective : Set.InjOn source (s.created : Set T)
  key_injective : Set.InjOn key (s.stored : Set T)
  resource_pairwise : (s.created : Set T).PairwiseDisjoint resources

variable {source : T → I} {key : T → K} {resources : T → Finset E}
  {GoodBatch : Finset T → Prop} {w : T → ℝ} {τ : ℝ} {s : State T}

namespace Valid

/-- The empty state satisfies every instance of the invariant. -/
theorem empty : Valid source key resources GoodBatch w τ (State.empty : State T) := by
  constructor <;> simp [State.empty, State.spent, Set.InjOn]

variable (h : Valid source key resources GoodBatch w τ s)

include h

/-- Every currently stored token was created. -/
theorem stored_subset_created : s.stored ⊆ s.created := by
  rw [← h.partition]
  exact Finset.subset_union_left

/-- Emitted tokens remain in the creation history. -/
theorem spent_subset_created : s.spent ⊆ s.created := by
  rw [← h.partition]
  exact Finset.subset_union_right

/-- Stored tokens inherit the global pairwise resource-disjointness invariant. -/
theorem stored_resource_pairwise : (s.stored : Set T).PairwiseDisjoint resources :=
  h.resource_pairwise.subset h.stored_subset_created

/-- Each emitted batch is contained in the creation history. -/
theorem batch_subset_created {B : Finset T} (hB : B ∈ s.emitted) : B ⊆ s.created := by
  intro t ht
  exact h.spent_subset_created (Finset.mem_biUnion.mpr ⟨B, hB, ht⟩)

/-- No current token belongs to an already emitted batch. -/
theorem stored_disjoint_batch {B : Finset T} (hB : B ∈ s.emitted) :
    Disjoint s.stored B := by
  apply Finset.disjoint_left.mpr
  intro t ht htB
  exact Finset.disjoint_left.mp h.stored_disjoint_spent ht
    (Finset.mem_biUnion.mpr ⟨B, hB, htB⟩)

/-- A nonempty subset of the current store is not an old emitted batch. -/
theorem batch_fresh {B : Finset T} (hB : B ⊆ s.stored) (hne : B.Nonempty) :
    B ∉ s.emitted := by
  intro he
  obtain ⟨t, ht⟩ := hne
  exact Finset.disjoint_left.mp (h.stored_disjoint_batch he) (hB ht) ht

/-- A genuine emission increases the batch count by exactly one. -/
theorem emit_emitted_card {B : Finset T} (hB : B ⊆ s.stored) (hne : B.Nonempty) :
    (s.emit B).emitted.card = s.emitted.card + 1 :=
  Finset.card_insert_of_notMem (h.batch_fresh hB hne)

/-- Emission preserves history and every invariant. -/
theorem emit {B : Finset T} (hB : B ⊆ s.stored) (hne : B.Nonempty)
    (hgood : GoodBatch B) (hheavy : τ ≤ ∑ t ∈ B, w t) :
    Valid source key resources GoodBatch w τ (s.emit B) := by
  refine
    { partition := ?_
      stored_disjoint_spent := ?_
      batches_pairwise := ?_
      batches_nonempty := ?_
      batches_good := ?_
      batches_heavy := ?_
      source_injective := h.source_injective
      key_injective := ?_
      resource_pairwise := h.resource_pairwise }
  · simp only [State.emit_stored, State.emit_spent, State.emit_created]
    rw [← Finset.union_assoc, Finset.sdiff_union_of_subset hB, h.partition]
  · apply Finset.disjoint_left.mpr
    intro t ht hs
    simp only [State.emit_stored, Finset.mem_sdiff] at ht
    simp only [State.emit_spent, Finset.mem_union] at hs
    rcases hs with hs | hs
    · exact ht.2 hs
    · exact Finset.disjoint_left.mp h.stored_disjoint_spent ht.1 hs
  · change (↑(Insert.insert B s.emitted) : Set (Finset T)).PairwiseDisjoint id
    rw [Finset.coe_insert]
    apply h.batches_pairwise.insert
    intro C hC _
    exact (h.stored_disjoint_batch hC).mono_left hB
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact hne
    · exact h.batches_nonempty C hC
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact hgood
    · exact h.batches_good C hC
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact hheavy
    · exact h.batches_heavy C hC
  · exact h.key_injective.mono (by
      intro t ht
      exact (Finset.mem_sdiff.mp ht).1)

variable [DecidableEq I] [DecidableEq K]

omit h [DecidableEq T] in
/-- Freshness of the source implies freshness of the token itself. -/
theorem token_fresh {t : T} (hsource : source t ∉ s.created.image source) :
    t ∉ s.created := by
  intro ht
  exact hsource (Finset.mem_image_of_mem source ht)

/-- Insertion preserves the invariant. Resource freshness is against all history. -/
theorem insert {t : T} (hsource : source t ∉ s.created.image source)
    (hkey : key t ∉ s.stored.image key)
    (hresources : ∀ u ∈ s.created, Disjoint (resources t) (resources u)) :
    Valid source key resources GoodBatch w τ (s.insert t) := by
  have ht : t ∉ s.created := token_fresh hsource
  refine
    { partition := ?_
      stored_disjoint_spent := ?_
      batches_pairwise := h.batches_pairwise
      batches_nonempty := h.batches_nonempty
      batches_good := h.batches_good
      batches_heavy := h.batches_heavy
      source_injective := ?_
      key_injective := ?_
      resource_pairwise := ?_ }
  · simpa only [State.insert_stored, State.insert_spent, State.insert_created,
      Finset.insert_union] using congrArg (Insert.insert t) h.partition
  · apply Finset.disjoint_left.mpr
    intro u hu hs
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ht (h.spent_subset_created hs)
    · exact Finset.disjoint_left.mp h.stored_disjoint_spent hu hs
  · intro u hu v hv huv
    simp only [State.insert_created, Finset.mem_coe, Finset.mem_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · rfl
    · exact False.elim (hsource (huv.symm ▸ Finset.mem_image_of_mem source hv))
    · exact False.elim (hsource (huv ▸ Finset.mem_image_of_mem source hu))
    · exact h.source_injective hu hv huv
  · intro u hu v hv huv
    simp only [State.insert_stored, Finset.mem_coe, Finset.mem_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · rfl
    · exact False.elim (hkey (huv.symm ▸ Finset.mem_image_of_mem key hv))
    · exact False.elim (hkey (huv ▸ Finset.mem_image_of_mem key hu))
    · exact h.key_injective hu hv huv
  · change (↑(Insert.insert t s.created) : Set T).PairwiseDisjoint resources
    rw [Finset.coe_insert]
    exact h.resource_pairwise.insert (fun u hu _ => hresources u hu)

omit [DecidableEq I] in
/-- If a current occupant of a key is emitted, the key is free afterwards. -/
theorem key_free_after_emit {B : Finset T} (hB : B ⊆ s.stored) {t u : T}
    (hu : u ∈ B) (hkey : key t = key u) : key t ∉ (s.stored \ B).image key := by
  intro ht
  obtain ⟨v, hv, hvt⟩ := Finset.mem_image.mp ht
  have hvu : v = u := h.key_injective (Finset.mem_sdiff.mp hv).1 (hB hu)
    (hvt.trans hkey)
  exact (Finset.mem_sdiff.mp hv).2 (hvu.symm ▸ hu)

end Valid

variable [DecidableEq I] [DecidableEq K]

/-- An online step: optionally emit exactly one nonempty batch, then create
exactly one token of the indexed new source. No validity or graph conclusion is
hidden in this relation; preservation is a theorem. -/
inductive Step (source : T → I) (key : T → K) (resources : T → Finset E)
    (GoodBatch : Finset T → Prop) (w : T → ℝ) (τ : ℝ) :
    State T → I → State T → Prop
  | store (s : State T) (t : T)
      (source_fresh : source t ∉ s.created.image source)
      (key_fresh : key t ∉ s.stored.image key)
      (resource_fresh : ∀ u ∈ s.created, Disjoint (resources t) (resources u)) :
      Step source key resources GoodBatch w τ s (source t) (s.insert t)
  | emitStore (s : State T) (t : T) (B : Finset T)
      (source_fresh : source t ∉ s.created.image source)
      (batch_subset : B ⊆ s.stored) (batch_nonempty : B.Nonempty)
      (batch_good : GoodBatch B) (batch_heavy : τ ≤ ∑ u ∈ B, w u)
      (key_fresh : key t ∉ (s.stored \ B).image key)
      (resource_fresh : ∀ u ∈ s.created, Disjoint (resources t) (resources u)) :
      Step source key resources GoodBatch w τ s (source t) ((s.emit B).insert t)

namespace Step

variable {i : I} {s' : State T}
  (hs : Step source key resources GoodBatch w τ s i s')

include hs

/-- Every legal online step preserves the full invariant. -/
theorem valid (h : Valid source key resources GoodBatch w τ s) :
    Valid source key resources GoodBatch w τ s' := by
  cases hs with
  | store t hf hk hr => exact h.insert hf hk hr
  | emitStore t B hf hb hn hg hw hk hr =>
      exact (h.emit hb hn hg hw).insert hf hk hr

/-- The new token has a source absent from the entire prior history. -/
theorem source_fresh : i ∉ s.created.image source := by
  cases hs <;> assumption

/-- A step extends, rather than replaces or mutates, creation history. -/
theorem created_mono : s.created ⊆ s'.created := by
  cases hs <;> exact Finset.subset_insert _ _

/-- Emission history is immutable. -/
theorem emitted_mono : s.emitted ⊆ s'.emitted := by
  cases hs with
  | store => exact Finset.Subset.refl _
  | emitStore => exact Finset.subset_insert _ _

/-- Exactly one new source is added at a step. -/
theorem source_image : s'.created.image source = insert i (s.created.image source) := by
  cases hs <;> simp

/-- A step never makes an already emitted token unspent again. -/
theorem spent_mono : s.spent ⊆ s'.spent := by
  intro t ht
  obtain ⟨B, hB, htB⟩ := Finset.mem_biUnion.mp ht
  exact Finset.mem_biUnion.mpr ⟨B, hs.emitted_mono hB, htB⟩

/-- Explicit witness for the single newly created token. -/
theorem created_eq_insert :
    ∃ t, source t = i ∧ t ∉ s.created ∧ s'.created = insert t s.created := by
  cases hs with
  | store t hf hk hr => exact ⟨t, rfl, Valid.token_fresh hf, rfl⟩
  | emitStore t B hf hb hn hg hw hk hr => exact ⟨t, rfl, Valid.token_fresh hf, rfl⟩

/-- At most one batch is emitted at a step; in the emitting case the batch is new. -/
theorem emitted_card_le (h : Valid source key resources GoodBatch w τ s) :
    s'.emitted.card ≤ s.emitted.card + 1 := by
  cases hs with
  | store t hf hk hr => simp
  | emitStore t B hf hb hn hg hw hk hr =>
      rw [State.insert_emitted, h.emit_emitted_card hb hn]

/-- Exactly one fresh token is created, whether or not a batch is emitted. -/
theorem created_card : s'.created.card = s.created.card + 1 := by
  cases hs with
  | store t hf hk hr =>
      exact Finset.card_insert_of_notMem (Valid.token_fresh hf)
  | emitStore t B hf hb hn hg hw hk hr =>
      exact Finset.card_insert_of_notMem (Valid.token_fresh hf)

omit hs in
/-- Inserting at a key occupied by the emitted batch is a legal emitting step. -/
theorem emit_at_key (h : Valid source key resources GoodBatch w τ s)
    (t : T) (B : Finset T)
    (hsource : source t ∉ s.created.image source)
    (hB : B ⊆ s.stored) (hne : B.Nonempty) (hgood : GoodBatch B)
    (hheavy : τ ≤ ∑ u ∈ B, w u)
    (hkey : ∃ u ∈ B, key t = key u)
    (hresources : ∀ u ∈ s.created, Disjoint (resources t) (resources u)) :
    Step source key resources GoodBatch w τ s (source t) ((s.emit B).insert t) := by
  obtain ⟨u, hu, hku⟩ := hkey
  exact Step.emitStore s t B hsource hB hne hgood hheavy
    (h.key_free_after_emit hB hu hku) hresources

end Step


/-- A finite sequence of online steps, in the stated source order. -/
inductive Run (source : T → I) (key : T → K) (resources : T → Finset E)
    (GoodBatch : Finset T → Prop) (w : T → ℝ) (τ : ℝ) :
    State T → List I → State T → Prop
  | nil (s : State T) : Run source key resources GoodBatch w τ s [] s
  | cons {s₀ s₁ s₂ : State T} {i : I} {is : List I}
      (step : Step source key resources GoodBatch w τ s₀ i s₁)
      (tail : Run source key resources GoodBatch w τ s₁ is s₂) :
      Run source key resources GoodBatch w τ s₀ (i :: is) s₂

namespace Run

variable {s' s'' : State T} {ids ids' : List I}
  (hr : Run source key resources GoodBatch w τ s ids s')

include hr

/-- Finite runs preserve the complete ledger invariant. -/
theorem valid (h : Valid source key resources GoodBatch w τ s) :
    Valid source key resources GoodBatch w τ s' := by
  induction hr with
  | nil => exact h
  | cons step tail ih => exact ih (step.valid h)

/-- Creation history only grows during a run. -/
theorem created_mono : s.created ⊆ s'.created := by
  induction hr with
  | nil => exact Finset.Subset.refl _
  | cons step tail ih => exact step.created_mono.trans ih

/-- Old emitted batches are never removed from the ledger. -/
theorem emitted_mono : s.emitted ⊆ s'.emitted := by
  induction hr with
  | nil => exact Finset.Subset.refl _
  | cons step tail ih => exact step.emitted_mono.trans ih

/-- Emitted tokens remain permanently spent throughout a run. -/
theorem spent_mono : s.spent ⊆ s'.spent := by
  intro t ht
  obtain ⟨B, hB, htB⟩ := Finset.mem_biUnion.mp ht
  exact Finset.mem_biUnion.mpr ⟨B, hr.emitted_mono hB, htB⟩

/-- Actual source coverage, computed from the steps rather than assumed. -/
theorem source_image : s'.created.image source = s.created.image source ∪ ids.toFinset := by
  induction hr with
  | nil => simp
  | @cons s₀ s₁ s₂ i is step tail ih =>
      rw [ih, step.source_image]
      simp only [List.toFinset_cons, Finset.insert_union, Finset.union_insert]

/-- A run creates exactly one token per processed source. -/
theorem created_card : s'.created.card = s.created.card + ids.length := by
  induction hr with
  | nil => simp
  | cons step tail ih =>
      rw [ih, step.created_card, List.length_cons]
      omega

/-- Concatenate two finite runs. -/
theorem append (hr' : Run source key resources GoodBatch w τ s' ids' s'') :
    Run source key resources GoodBatch w τ s (ids ++ ids') s'' := by
  induction hr with
  | nil => exact hr'
  | cons step tail ih => exact Run.cons step (ih hr')

omit hr in
/-- The final state of a run from empty carries its full ledger and exact source coverage. -/
theorem final_ledger
    (hr : Run source key resources GoodBatch w τ State.empty ids s') :
    Valid source key resources GoodBatch w τ s' ∧
      s'.created.image source = ids.toFinset ∧ s'.created.card = ids.length := by
  refine ⟨hr.valid Valid.empty, ?_, ?_⟩
  · simpa using hr.source_image
  · simpa using hr.created_card

end Run

/-- A prefix-aware local existence hypothesis. Only the initial segment of
sources and a valid *current* state are supplied; no final ledger or graph
partition is part of the hypothesis. The explicit freshness argument follows
from `Nodup` in the run-existence theorem. -/
def CanProcess (source : T → I) (key : T → K) (resources : T → Finset E)
    (GoodBatch : Finset T → Prop) (w : T → ℝ) (τ : ℝ) (ids : List I) : Prop :=
  ∀ (pre : List I) (i : I) (suffix : List I) (s : State T),
    ids = pre ++ i :: suffix →
    Valid source key resources GoodBatch w τ s →
    s.created.image source = pre.toFinset →
    i ∉ s.created.image source →
    ∃ s', Step source key resources GoodBatch w τ s i s'

/-- Process the unprocessed suffix of a fixed nodup source schedule. -/
theorem exists_run_from {ids : List I}
    (hnext : CanProcess source key resources GoodBatch w τ ids) (hnd : ids.Nodup)
    (pre todo : List I) (heq : ids = pre ++ todo) (s : State T)
    (hvalid : Valid source key resources GoodBatch w τ s)
    (hsource : s.created.image source = pre.toFinset) :
    ∃ s', Run source key resources GoodBatch w τ s todo s' := by
  induction todo generalizing pre s with
  | nil => exact ⟨s, Run.nil s⟩
  | cons i todo ih =>
      have hnd' : (pre ++ i :: todo).Nodup := heq ▸ hnd
      have hf : i ∉ s.created.image source := by
        rw [hsource, List.mem_toFinset]
        intro hi
        exact (List.nodup_append.mp hnd').2.2 i hi i (by simp) rfl
      obtain ⟨smid, hstep⟩ := hnext pre i todo s heq hvalid hsource hf
      have hsource' : smid.created.image source = (pre ++ [i]).toFinset := by
        rw [hstep.source_image, hsource]
        simp
      have heq' : ids = (pre ++ [i]) ++ todo := by
        simpa only [List.append_assoc, List.singleton_append] using heq
      obtain ⟨sfinal, hrun⟩ := ih (pre ++ [i]) heq' smid (hstep.valid hvalid) hsource'
      exact ⟨sfinal, Run.cons hstep hrun⟩

/-- A local online transition theorem gives an actual finite run from the empty store. -/
theorem exists_run (ids : List I) (hnd : ids.Nodup)
    (hnext : CanProcess source key resources GoodBatch w τ ids) :
    ∃ s, Run source key resources GoodBatch w τ State.empty ids s := by
  exact exists_run_from hnext hnd [] ids (by simp) State.empty Valid.empty (by simp)

/-- Run existence with the full final ledger, exact source coverage and token count. -/
theorem exists_run_ledger (ids : List I) (hnd : ids.Nodup)
    (hnext : CanProcess source key resources GoodBatch w τ ids) :
    ∃ s, Run source key resources GoodBatch w τ State.empty ids s ∧
      Valid source key resources GoodBatch w τ s ∧
      s.created.image source = ids.toFinset ∧ s.created.card = ids.length := by
  obtain ⟨s, hr⟩ := exists_run ids hnd hnext
  exact ⟨s, hr, hr.final_ledger⟩


namespace Valid

variable (h : Valid source key resources GoodBatch w τ s)

include h

omit [DecidableEq I] [DecidableEq K] in
/-- Exact conservation of any additive token quantity. No sign assumptions are needed. -/
theorem sum_partition {A : Type*} [AddCommMonoid A] (f : T → A) :
    (∑ t ∈ s.stored, f t) + (∑ B ∈ s.emitted, ∑ t ∈ B, f t) =
      ∑ t ∈ s.created, f t := by
  calc
    _ = (∑ t ∈ s.stored, f t) + (∑ t ∈ s.spent, f t) := by
      rw [State.spent, Finset.sum_biUnion h.batches_pairwise]
      rfl
    _ = ∑ t ∈ s.stored ∪ s.spent, f t :=
      (Finset.sum_union h.stored_disjoint_spent).symm
    _ = _ := by rw [h.partition]

omit [DecidableEq I] [DecidableEq K] in
/-- Exact token-count ledger, including the unspent store. -/
theorem card_partition : s.stored.card + (∑ B ∈ s.emitted, B.card) = s.created.card := by
  simpa using h.sum_partition (fun _ => (1 : ℕ))

omit [DecidableEq I] [DecidableEq K] in
/-- Nonempty, disjoint batches cannot outnumber the created tokens. -/
theorem emitted_card_le_created : s.emitted.card ≤ s.created.card := by
  have hn : s.emitted.card ≤ ∑ B ∈ s.emitted, B.card := by
    calc
      _ = ∑ _B ∈ s.emitted, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun B hB => Finset.card_pos.mpr (h.batches_nonempty B hB))
  have hp := h.card_partition
  omega

omit [DecidableEq I] [DecidableEq K] in
/-- Amortized charge plus remaining potential is bounded by all inserted weight.
This stronger potential inequality does not require nonnegative token weights. -/
theorem cost_add_stored_le :
    (s.emitted.card : ℝ) * τ + (∑ t ∈ s.stored, w t) ≤ ∑ t ∈ s.created, w t := by
  have hb : (s.emitted.card : ℝ) * τ ≤ ∑ B ∈ s.emitted, ∑ t ∈ B, w t := by
    calc
      _ = ∑ _B ∈ s.emitted, τ := by simp
      _ ≤ _ := Finset.sum_le_sum h.batches_heavy
  have hp := h.sum_partition w
  linarith

omit [DecidableEq I] [DecidableEq K] in
/-- The number of emitted batches times the charge threshold is at most total
created weight. Only the unspent store needs nonnegative weights. -/
theorem cost_le_of_stored_nonneg (hw : ∀ t ∈ s.stored, 0 ≤ w t) :
    (s.emitted.card : ℝ) * τ ≤ ∑ t ∈ s.created, w t := by
  have hs : 0 ≤ ∑ t ∈ s.stored, w t := Finset.sum_nonneg hw
  linarith [h.cost_add_stored_le]

omit [DecidableEq I] [DecidableEq K] in
/-- Weighted global bound: an emitted token can never be charged again. -/
theorem cost_le (hw : ∀ t ∈ s.created, 0 ≤ w t) :
    (s.emitted.card : ℝ) * τ ≤ ∑ t ∈ s.created, w t :=
  h.cost_le_of_stored_nonneg (fun t ht => hw t (h.stored_subset_created ht))

omit [DecidableEq I] [DecidableEq K] in
/-- With constant per-token credit the bound becomes a token-count bound. -/
theorem cost_le_constant (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ t ∈ s.created, w t = c) :
    (s.emitted.card : ℝ) * τ ≤ (s.created.card : ℝ) * c := by
  calc
    _ ≤ ∑ t ∈ s.created, w t := h.cost_le (fun t ht => by rw [hw t ht]; exact hc)
    _ = ∑ _t ∈ s.created, c := Finset.sum_congr rfl hw
    _ = _ := by simp

omit [DecidableEq K] in
/-- Source injectivity plus actual coverage is a bijection, not merely a bound. -/
theorem source_bijOn {processed : Finset I}
    (hcoverage : s.created.image source = processed) :
    Set.BijOn source (s.created : Set T) (processed : Set I) := by
  rw [← hcoverage, Finset.coe_image]
  exact h.source_injective.bijOn_image

omit [DecidableEq K] in
/-- Sum source-dependent credits once each, using source injectivity on history. -/
theorem sum_source_credit {A : Type*} [AddCommMonoid A] (credit : I → A) :
    (∑ t ∈ s.created, credit (source t)) =
      ∑ i ∈ s.created.image source, credit i :=
  (Finset.sum_image h.source_injective).symm

omit [DecidableEq K] in
/-- Rewrite total created weight as exactly the credits of the processed sources. -/
theorem sum_eq_source_credit (credit : I → ℝ) {processed : Finset I}
    (hcoverage : s.created.image source = processed)
    (hw : ∀ t ∈ s.created, w t = credit (source t)) :
    (∑ t ∈ s.created, w t) = ∑ i ∈ processed, credit i := by
  calc
    _ = ∑ t ∈ s.created, credit (source t) := Finset.sum_congr rfl hw
    _ = ∑ i ∈ s.created.image source, credit i := h.sum_source_credit credit
    _ = _ := by rw [hcoverage]

omit [DecidableEq K] in
/-- Final source-credit bound. The premise is coverage of source IDs only;
no final graph or resource decomposition is assumed. -/
theorem cost_le_source_credit (credit : I → ℝ) {processed : Finset I}
    (hcoverage : s.created.image source = processed)
    (hw : ∀ t ∈ s.created, w t = credit (source t))
    (hcredit : ∀ i ∈ processed, 0 ≤ credit i) :
    (s.emitted.card : ℝ) * τ ≤ ∑ i ∈ processed, credit i := by
  rw [← h.sum_eq_source_credit credit hcoverage hw]
  apply h.cost_le
  intro t ht
  rw [hw t ht]
  apply hcredit
  rw [← hcoverage]
  exact Finset.mem_image_of_mem source ht

end Valid

omit [DecidableEq T] in
/-- A batch of old tokens at scales at most `R` has reciprocal-scale weight
at least `card / R`. In particular, a size threshold pays a fixed charge `τ`. -/
theorem heavy_of_reciprocal_bound (B : Finset T) (scale : T → ℝ) (R τ : ℝ)
    (hR : 0 < R) (hpos : ∀ t ∈ B, 0 < scale t)
    (hle : ∀ t ∈ B, scale t ≤ R) (hsize : τ * R ≤ (B.card : ℝ)) :
    τ ≤ ∑ t ∈ B, 1 / scale t := by
  calc
    τ ≤ (B.card : ℝ) / R := (le_div_iff₀ hR).mpr hsize
    _ = ∑ _t ∈ B, 1 / R := by simp [div_eq_mul_inv]
    _ ≤ _ := Finset.sum_le_sum (fun t ht => one_div_le_one_div_of_le (hpos t ht) (hle t ht))

omit [DecidableEq T] [DecidableEq I] in
/-- Increasing-scale wrapper. The batch may consist entirely of earlier tokens;
it need not contain any token from the current source/scale. -/
theorem heavy_of_increasing_scale [Preorder I] (scale : I → ℝ) (hmono : Monotone scale)
    (i : I) (B : Finset T) (hscale : 0 < scale i)
    (hpos : ∀ t ∈ B, 0 < scale (source t))
    (hold : ∀ t ∈ B, source t ≤ i) (hsize : τ * scale i ≤ (B.card : ℝ)) :
    τ ≤ ∑ t ∈ B, 1 / scale (source t) :=
  heavy_of_reciprocal_bound B (fun t => scale (source t)) (scale i) τ hscale hpos
    (fun t ht => hmono (hold t ht)) hsize

namespace Run

/-- Weighted count for an actual run, started from the empty ledger. -/
theorem cost_le {ids : List I}
    (hr : Run source key resources GoodBatch w τ State.empty ids s)
    (hw : ∀ t ∈ s.created, 0 ≤ w t) :
    (s.emitted.card : ℝ) * τ ≤ ∑ t ∈ s.created, w t :=
  (hr.valid Valid.empty).cost_le hw

/-- Source-credit bound for an actual run; source coverage is deduced from the run. -/
theorem cost_le_source_credit {ids : List I}
    (hr : Run source key resources GoodBatch w τ State.empty ids s)
    (credit : I → ℝ) (hw : ∀ t ∈ s.created, w t = credit (source t))
    (hcredit : ∀ i ∈ ids, 0 ≤ credit i) :
    (s.emitted.card : ℝ) * τ ≤ ∑ i ∈ ids.toFinset, credit i := by
  apply (hr.valid Valid.empty).cost_le_source_credit credit hr.final_ledger.2.1 hw
  intro i hi
  exact hcredit i (List.mem_toFinset.mp hi)

end Run

/-- Main weighted online engine. Local insertion/emission choices produce a
finite run with the complete final ledger, the exact source bijection, and the
weighted count bound. Every created token's weight is its source credit. -/
theorem exists_run_weighted (ids : List I) (hnd : ids.Nodup) (credit : I → ℝ)
    (hcredit : ∀ i ∈ ids, 0 ≤ credit i)
    (hnext : CanProcess source key resources GoodBatch (fun t => credit (source t)) τ ids) :
    ∃ s, Run source key resources GoodBatch (fun t => credit (source t)) τ
        State.empty ids s ∧
      Valid source key resources GoodBatch (fun t => credit (source t)) τ s ∧
      s.created.image source = ids.toFinset ∧ s.created.card = ids.length ∧
      (s.emitted.card : ℝ) * τ ≤ ∑ i ∈ ids.toFinset, credit i := by
  obtain ⟨s, hr⟩ := exists_run ids hnd hnext
  exact ⟨s, hr, hr.final_ledger.1, hr.final_ledger.2.1, hr.final_ledger.2.2,
    hr.cost_le_source_credit credit (by intros; rfl) hcredit⟩

section Resources

variable [DecidableEq E]

omit [DecidableEq T] in
/-- Disjoint token subfamilies have disjoint resource unions, provided the whole
creation history has pairwise disjoint token footprints. -/
theorem disjoint_resource_unions {history A B : Finset T}
    (hresources : (history : Set T).PairwiseDisjoint resources)
    (hA : A ⊆ history) (hB : B ⊆ history) (hdisj : Disjoint A B) :
    Disjoint (A.biUnion resources) (B.biUnion resources) := by
  rw [Finset.disjoint_biUnion_left]
  intro a ha
  rw [Finset.disjoint_biUnion_right]
  intro b hb
  exact hresources (hA ha) (hB hb) (Finset.disjoint_iff_ne.mp hdisj a ha b hb)

namespace Valid

variable (h : Valid source key resources GoodBatch w τ s)

include h

omit [DecidableEq I] [DecidableEq K] in
/-- Exact original-resource partition induced by the exact token ledger. -/
theorem resources_partition : s.created.biUnion resources =
    s.stored.biUnion resources ∪ s.emitted.biUnion (fun B => B.biUnion resources) := by
  rw [← h.partition, Finset.union_biUnion, State.spent, Finset.biUnion_biUnion]
  rfl

omit [DecidableEq I] [DecidableEq K] in
/-- The remaining store is resource-disjoint from all emitted batches together. -/
theorem stored_resources_disjoint_emitted :
    Disjoint (s.stored.biUnion resources)
      (s.emitted.biUnion (fun B => B.biUnion resources)) := by
  have hd := disjoint_resource_unions h.resource_pairwise h.stored_subset_created
    h.spent_subset_created h.stored_disjoint_spent
  simpa only [State.spent, Finset.biUnion_biUnion, id_eq] using hd

omit [DecidableEq I] [DecidableEq K] in
/-- Emitted batches have globally pairwise disjoint original-resource footprints. -/
theorem emitted_resources_pairwise :
    (s.emitted : Set (Finset T)).PairwiseDisjoint (fun B => B.biUnion resources) := by
  intro B hB C hC hne
  exact disjoint_resource_unions h.resource_pairwise (h.batch_subset_created hB)
    (h.batch_subset_created hC) (h.batches_pairwise hB hC hne)

omit [DecidableEq I] [DecidableEq K] in
/-- All original-resource ledger facts in one conjunction. -/
theorem resource_ledger :
    s.created.biUnion resources =
      s.stored.biUnion resources ∪ s.emitted.biUnion (fun B => B.biUnion resources) ∧
    Disjoint (s.stored.biUnion resources)
      (s.emitted.biUnion (fun B => B.biUnion resources)) ∧
    (s.emitted : Set (Finset T)).PairwiseDisjoint (fun B => B.biUnion resources) :=
  ⟨h.resources_partition, h.stored_resources_disjoint_emitted, h.emitted_resources_pairwise⟩

omit [DecidableEq I] [DecidableEq K] in
/-- A batch of nonempty footprints has a nonempty original-resource footprint. -/
theorem emitted_resources_nonempty
    (hne : ∀ t ∈ s.created, (resources t).Nonempty) {B : Finset T} (hB : B ∈ s.emitted) :
    (B.biUnion resources).Nonempty := by
  obtain ⟨t, ht⟩ := h.batches_nonempty B hB
  exact Finset.biUnion_nonempty.mpr ⟨t, ht, hne t (h.batch_subset_created hB ht)⟩

omit [DecidableEq I] [DecidableEq K] in
/-- Mapping batches to concrete output objects never increases the count, and
preserves the exact resource union and pairwise resource-disjointness whenever
the output object has exactly its batch's resources. The map need not be injective. -/
theorem mapped_outputs {O : Type*} [DecidableEq O]
    (build : Finset T → O) (outputResources : O → Finset E)
    (hbuild : ∀ B ∈ s.emitted, outputResources (build B) = B.biUnion resources) :
    (s.emitted.image build).card ≤ s.emitted.card ∧
    (s.emitted.image build).biUnion outputResources =
      s.emitted.biUnion (fun B => B.biUnion resources) ∧
    (s.emitted.image build : Set O).PairwiseDisjoint outputResources := by
  refine ⟨Finset.card_image_le, ?_, ?_⟩
  · rw [Finset.image_biUnion]
    exact Finset.biUnion_congr rfl hbuild
  · intro x hx y hy hxy
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hy
    change Disjoint (outputResources (build B)) (outputResources (build C))
    rw [hbuild B hB, hbuild C hC]
    exact h.emitted_resources_pairwise hB hC (fun hBC => hxy (congrArg build hBC))

end Valid

omit [DecidableEq T] in
/-- Source coverage and per-token middle/spokes identities give the exact union
of all original middle resources with precisely the consumed spokes. This does
not require a pre-existing final resource decomposition. -/
theorem resource_union_eq {created : Finset T} {processed : Finset I}
    (middle : I → Finset E) (spokes : T → Finset E)
    (hcoverage : created.image source = processed)
    (hresources : ∀ t ∈ created, resources t = middle (source t) ∪ spokes t) :
    created.biUnion resources = processed.biUnion middle ∪ created.biUnion spokes := by
  calc
    _ = created.biUnion (fun t => middle (source t) ∪ spokes t) :=
      Finset.biUnion_congr rfl hresources
    _ = created.biUnion (fun t => middle (source t)) ∪ created.biUnion spokes :=
      Finset.biUnion_union
    _ = (created.image source).biUnion middle ∪ created.biUnion spokes := by
      rw [Finset.image_biUnion]
    _ = _ := by rw [hcoverage]

end Resources

end TokenStore
