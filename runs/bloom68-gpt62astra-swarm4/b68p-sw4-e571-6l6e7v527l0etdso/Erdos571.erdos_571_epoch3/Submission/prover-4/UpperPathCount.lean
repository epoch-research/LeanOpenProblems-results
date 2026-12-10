import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Tauto

/-!
# Counting coordinate paths in a finite simple graph

A tuple indexed by `Fin (k + 1)` records an **oriented** path of `k` edges. `IsWalk`
requires adjacency at consecutive positions; `IsPath` also requires injectivity.
`slice` restricts to a contiguous block, with its own `Fin` indexing. `card_pathSet_succ`
counts paths by prepending an unused neighbor. `card_walk_family_le` counts from any
nonempty set of fixed positions; contiguous-block and ordered-pair bounds are special cases.
-/

open Finset

namespace Erdos571.UpperPathCount

variable {V : Type*} (G : SimpleGraph V) {k j : ℕ}

/-- A walk of length `k` in coordinates, allowing repeated vertices. -/
def IsWalk (p : Fin (k + 1) → V) : Prop :=
  ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)

/-- An oriented simple path: no coordinate is repeated, and successors are adjacent. -/
def IsPath (p : Fin (k + 1) → V) : Prop := Function.Injective p ∧ IsWalk G p

/-- The given vertex occurs at a position other than both endpoints. -/
abbrev HitsInternal (p : Fin (k + 1) → V) (w : V) : Prop :=
  ∃ i : Fin (k + 1), i ≠ 0 ∧ i ≠ Fin.last k ∧ p i = w

/-- The positions of a length-`j` subpath starting at slot `s` of a length-`k` path. -/
def slot (s : ℕ) (h : s + j ≤ k) : Fin (j + 1) ↪ Fin (k + 1) where
  toFun i := ⟨s + i.val, by have := i.isLt; omega⟩
  inj' := fun a b hab => Fin.ext (Nat.add_left_cancel (Fin.mk.inj hab))

@[simp] theorem slot_val (s : ℕ) (h : s + j ≤ k) (i : Fin (j + 1)) :
    (slot s h i).val = s + i.val := rfl

/-- Extract the `j + 1` consecutive coordinates starting at `s`. -/
def slice (p : Fin (k + 1) → V) (s : ℕ) (h : s + j ≤ k) : Fin (j + 1) → V :=
  p ∘ slot s h

@[simp] theorem slice_apply (p : Fin (k + 1) → V) (s : ℕ) (h : s + j ≤ k) (i : Fin (j + 1)) :
    slice p s h i = p (slot s h i) := rfl

/-- A slice of a slice is the slice at the sum of the two offsets. -/
theorem slice_slice {l : ℕ} (p : Fin (k + 1) → V) (s : ℕ) (h : s + j ≤ k)
    (t : ℕ) (h' : t + l ≤ j) :
    slice (slice p s h) t h' = slice p (s + t) (j := l) (by omega) := by
  funext i
  exact congrArg p (Fin.ext (by simp [Nat.add_assoc]))

/-- Version of `slice` with the choice of starting slot itself indexed by `Fin`. -/
def sliceAt (p : Fin (k + 1) → V) (hj : j ≤ k) (s : Fin (k - j + 1)) : Fin (j + 1) → V :=
  slice p s.val (by have := s.isLt; omega)

variable {G} in
theorem IsWalk.slice {p : Fin (k + 1) → V} (hp : IsWalk G p) (s : ℕ) (h : s + j ≤ k) :
    IsWalk G (slice p s h) :=
  fun i => hp ⟨s + i.val, by have := i.isLt; omega⟩

variable {G} in
theorem IsPath.slice {p : Fin (k + 1) → V} (hp : IsPath G p) (s : ℕ) (h : s + j ≤ k) :
    IsPath G (slice p s h) :=
  ⟨hp.1.comp (slot s h).injective, hp.2.slice s h⟩

/-- Prepending a vertex to a walk adds exactly one adjacency requirement. -/
theorem isWalk_cons_iff (v : V) (p : Fin (k + 1) → V) :
    IsWalk G (Fin.cons v p) ↔ G.Adj (p 0) v ∧ IsWalk G p := by
  change (∀ i : Fin (k + 1), _) ↔ _
  rw [Fin.forall_iff_succ]
  simp [Fin.castSucc_succ, IsWalk, G.adj_comm (v := v)]

/-- A prepended vertex must be an unused neighbor of the first vertex. -/
theorem isPath_cons_iff (v : V) (p : Fin (k + 1) → V) :
    IsPath G (Fin.cons v p) ↔ IsPath G p ∧ G.Adj (p 0) v ∧ v ∉ Set.range p := by
  rw [IsPath, Fin.cons_injective_iff, isWalk_cons_iff, IsPath]
  tauto

section Finite
variable [Fintype V]

/-- The finite set of length-`k` coordinate walks. -/
noncomputable def walkSet (k : ℕ) : Finset (Fin (k + 1) → V) := by
  classical
  exact univ.filter (IsWalk G)

/-- The finite set of oriented length-`k` coordinate paths. -/
noncomputable def pathSet (k : ℕ) : Finset (Fin (k + 1) → V) := by
  classical
  exact univ.filter (IsPath G)

@[simp] theorem mem_walkSet {p : Fin (k + 1) → V} : p ∈ walkSet G k ↔ IsWalk G p := by
  simp [walkSet]

@[simp] theorem mem_pathSet {p : Fin (k + 1) → V} : p ∈ pathSet G k ↔ IsPath G p := by
  simp [pathSet]

theorem pathSet_subset_walkSet (k : ℕ) : pathSet G k ⊆ walkSet G k :=
  fun _ hp => (mem_walkSet G).2 ((mem_pathSet G).1 hp).2

/-- In particular slicing a member of the path finset gives a member at the new length. -/
theorem slice_mem_pathSet {p : Fin (k + 1) → V} (hp : p ∈ pathSet G k) (s : ℕ) (h : s + j ≤ k) :
    slice p s h ∈ pathSet G j := (mem_pathSet G).2 (((mem_pathSet G).1 hp).slice s h)

theorem sliceAt_mem_pathSet {p : Fin (k + 1) → V} (hp : p ∈ pathSet G k) (hj : j ≤ k)
    (s : Fin (k - j + 1)) : sliceAt p hj s ∈ pathSet G j := slice_mem_pathSet G hp _ _

@[simp] theorem card_pathSet_zero : (pathSet G 0).card = Fintype.card V := by
  have he : pathSet G 0 = univ := by
    apply eq_univ_of_forall
    intro p
    exact (mem_pathSet G).2 ⟨fun a b _ => @Subsingleton.elim (Fin 1) _ a b, fun i => i.elim0⟩
  rw [he, card_univ]
  exact Fintype.card_congr (Equiv.funUnique (Fin 1) V)

variable [DecidableRel G.Adj]

/-- All possible new first vertices, avoiding every vertex used by the old path. -/
noncomputable def prependChoices (p : Fin (k + 1) → V) : Finset V := by
  classical
  exact G.neighborFinset (p 0) \ univ.image p

@[simp] theorem mem_prependChoices (p : Fin (k + 1) → V) {v : V} :
    v ∈ prependChoices G p ↔ G.Adj (p 0) v ∧ v ∉ Set.range p := by
  classical
  simp [prependChoices, Set.mem_range]

variable [DecidableEq V] in
/-- A tail fiber is in bijection with the unused neighbors of its first vertex. -/
theorem card_tail_fiber (p : Fin (k + 1) → V) (hp : IsPath G p) :
    ((pathSet G (k + 1)).filter (fun q => Fin.tail q = p)).card = (prependChoices G p).card := by
  apply card_nbij' (fun q => q 0) (fun v => Fin.cons v p)
  · intro q hq
    obtain ⟨hpath, htail⟩ := mem_filter.mp hq
    have h := (mem_pathSet G).1 hpath
    rw [← Fin.cons_self_tail q, isPath_cons_iff, htail] at h
    exact (mem_prependChoices G p).2 h.2
  · intro v hv
    exact mem_filter.mpr ⟨(mem_pathSet G).2 ((isPath_cons_iff G v p).2
      ⟨hp, (mem_prependChoices G p).1 hv⟩), Fin.tail_cons ..⟩
  · intro q hq
    rw [← (mem_filter.mp hq).2]
    exact Fin.cons_self_tail q
  · intro v _
    exact Fin.cons_zero ..

/-- Exact one-step recurrence, also when there are no paths. -/
theorem card_pathSet_succ (k : ℕ) : (pathSet G (k + 1)).card =
    ∑ p ∈ pathSet G k, (prependChoices G p).card := by
  classical
  have hm : Set.MapsTo (fun q : Fin (k + 1 + 1) → V => Fin.tail q) ↑(pathSet G (k + 1))
      ↑(pathSet G k) := by
    intro q hq
    have h := (mem_pathSet G).1 hq
    rw [← Fin.cons_self_tail q, isPath_cons_iff] at h
    exact (mem_pathSet G).2 h.1
  rw [card_eq_sum_card_fiberwise hm]
  exact sum_congr rfl fun p hp => card_tail_fiber G p ((mem_pathSet G).1 hp)

/-- A minimum-degree lower bound. Natural subtraction makes the statement valid for
all `k`, without separate assumptions of positive degree or a nonempty vertex type. -/
theorem le_card_pathSet (k : ℕ) :
    Fintype.card V * (G.minDegree - k) ^ k ≤ (pathSet G k).card := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have hav (p : Fin (k + 1) → V) : G.minDegree - (k + 1) ≤ (prependChoices G p).card := by
      have him : (univ.image p).card ≤ k + 1 := card_image_le.trans_eq (by simp)
      have hd := G.minDegree_le_degree (p 0)
      have hs := le_card_sdiff (univ.image p) (G.neighborFinset (p 0))
      change G.degree (p 0) - (univ.image p).card ≤ (prependChoices G p).card at hs
      omega
    calc
      _ = (Fintype.card V * (G.minDegree - (k + 1)) ^ k) * (G.minDegree - (k + 1)) := by
        rw [pow_succ, Nat.mul_assoc]
      _ ≤ (pathSet G k).card * (G.minDegree - (k + 1)) := by
        apply Nat.mul_le_mul_right
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)).trans ih
      _ = ∑ _p ∈ pathSet G k, (G.minDegree - (k + 1)) := by simp
      _ ≤ _ := by rw [card_pathSet_succ]; exact sum_le_sum fun p _ => hav p

/-- A formulation using a supplied lower bound for the minimum degree. -/
theorem le_card_pathSet_of_le_minDegree (k : ℕ) {d : ℕ} (hd : d ≤ G.minDegree) :
    Fintype.card V * (d - k) ^ k ≤ (pathSet G k).card :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)).trans (le_card_pathSet G k)

/-! ### Walk families with prescribed coordinates -/

/-- A nontrivial cut of the positions of a tuple crosses a pair of consecutive positions. -/
private lemma exists_crossing (F : Finset (Fin (k + 1))) (hne : F.Nonempty)
    (hout : ∃ i, i ∉ F) : ∃ i : Fin k,
      (i.castSucc ∉ F ∧ i.succ ∈ F) ∨ (i.succ ∉ F ∧ i.castSucc ∈ F) := by
  by_contra hn
  have hstep (i : Fin k) : i.castSucc ∈ F ↔ i.succ ∈ F := by
    constructor
    · intro hc
      by_contra hs
      exact hn ⟨i, Or.inr ⟨hs, hc⟩⟩
    · intro hs
      by_contra hc
      exact hn ⟨i, Or.inl ⟨hc, hs⟩⟩
  have hall (i : Fin (k + 1)) : i ∈ F ↔ 0 ∈ F :=
    Fin.induction (motive := fun l => l ∈ F ↔ 0 ∈ F) Iff.rfl (fun l ih => (hstep l).symm.trans ih) i
  obtain ⟨i, hi⟩ := hne
  obtain ⟨r, hr⟩ := hout
  exact hr ((hall r).2 ((hall i).1 hi))

/-- If only the coordinates in `F` may vary, and at least one coordinate is fixed,
then each free coordinate costs at most one factor of the maximum degree. -/
private lemma card_le_of_free (F : Finset (Fin (k + 1))) (T : Finset (Fin (k + 1) → V))
    (hout : ∃ i, i ∉ F) (hw : ∀ p ∈ T, IsWalk G p)
    (hfix : ∀ i ∉ F, ∀ p ∈ T, ∀ q ∈ T, p i = q i) : T.card ≤ G.maxDegree ^ F.card := by
  classical
  induction F using Finset.strongInductionOn generalizing T with
  | _ F ih =>
    obtain rfl | hne := F.eq_empty_or_nonempty
    · rw [card_empty, pow_zero, card_le_one]
      exact fun p hp q hq => funext fun i => hfix i (notMem_empty i) p hp q hq
    obtain rfl | ⟨q, hq⟩ := T.eq_empty_or_nonempty
    · simp
    -- Expose a free coordinate `b` adjacent to an already determined one `a`.
    obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∉ F, ∃ b ∈ F, ∀ p ∈ T, G.Adj (p a) (p b) := by
      obtain ⟨l, h | h⟩ := exists_crossing F hne hout
      · exact ⟨_, h.1, _, h.2, fun p hp => hw p hp l⟩
      · exact ⟨_, h.1, _, h.2, fun p hp => (hw p hp l).symm⟩
    have hm : ∀ p ∈ T, p b ∈ G.neighborFinset (q a) := by
      intro p hp
      rw [G.mem_neighborFinset, ← hfix a ha p hp q hq]
      exact hab p hp
    calc
      T.card ≤ G.maxDegree ^ (F.erase b).card * (G.neighborFinset (q a)).card := by
        apply card_le_mul_card_image_of_maps_to (f := fun p => p b) hm
        intro v _
        refine ih (F.erase b) (erase_ssubset hb) _ ⟨a, fun h => ha (mem_of_mem_erase h)⟩
          (fun p hp => hw p (mem_filter.mp hp).1) ?_
        intro i hi p hp r hr
        obtain ⟨hpT, hpv⟩ := mem_filter.mp hp
        obtain ⟨hrT, hrv⟩ := mem_filter.mp hr
        by_cases hib : i = b
        · subst i
          exact hpv.trans hrv.symm
        · exact hfix i (fun h => hi (mem_erase.mpr ⟨hib, h⟩)) p hpT r hrT
      _ ≤ G.maxDegree ^ (F.erase b).card * G.maxDegree :=
        Nat.mul_le_mul_left _ (G.degree_le_maxDegree _)
      _ = _ := by rw [← pow_succ, card_erase_add_one hb]

/-- General pinned-walk estimate. In a finite family of walks agreeing on a
nonempty set `S` of positions, there are at most `Δ ^ (k + 1 - |S|)` tuples. The
positions need not be consecutive and the common values need not be distinct. -/
theorem card_walk_family_le (S : Finset (Fin (k + 1))) (hS : S.Nonempty)
    (T : Finset (Fin (k + 1) → V)) (hT : T ⊆ walkSet G k)
    (hfix : ∀ i ∈ S, ∀ p ∈ T, ∀ q ∈ T, p i = q i) :
    T.card ≤ G.maxDegree ^ (k + 1 - S.card) := by
  obtain ⟨r, hr⟩ := hS
  simpa only [card_compl, Fintype.card_fin] using card_le_of_free G Sᶜ T
    ⟨r, notMem_compl.2 hr⟩ (fun p hp => (mem_walkSet G).1 (hT hp))
    (fun i hi => hfix i (notMem_compl.1 hi))

variable [DecidableEq V]

/-- Walks with any one specified position pinned. -/
theorem card_walk_pin_le (i : Fin (k + 1)) (v : V) :
    ((walkSet G k).filter (fun p => p i = v)).card ≤ G.maxDegree ^ k := by
  let S : Finset (Fin (k + 1)) := {i}
  have h : k + 1 - S.card = k := by simp [S]
  calc
    _ ≤ G.maxDegree ^ (k + 1 - S.card) := by
      apply card_walk_family_le G S (singleton_nonempty i) _ (filter_subset ..)
      intro x hx p hp q hq
      obtain rfl := mem_singleton.mp hx
      exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    _ = _ := by rw [h]

/-- With no prescribed position, choose the first vertex in at most `|V|` ways. -/
theorem card_walkSet_le (k : ℕ) :
    (walkSet G k).card ≤ Fintype.card V * G.maxDegree ^ k := by
  classical
  simpa only [card_univ, Nat.mul_comm] using card_le_mul_card_image_of_maps_to
    (f := fun p : Fin (k + 1) → V => p 0) (fun _ _ => mem_univ _) _
    (fun v _ => card_walk_pin_le G 0 v)

/-- At most the maximum degree many choices for each new coordinate of a path. -/
theorem card_pathSet_le (k : ℕ) :
    (pathSet G k).card ≤ Fintype.card V * G.maxDegree ^ k :=
  (card_le_card (pathSet_subset_walkSet G k)).trans (card_walkSet_le G k)

/-- Number of walks extending an arbitrary fixed block in a fixed slot. -/
theorem card_walk_slice_le (s : ℕ) (h : s + j ≤ k) (q : Fin (j + 1) → V) :
    ((walkSet G k).filter (fun p => slice p s h = q)).card ≤ G.maxDegree ^ (k - j) := by
  let S := univ.map (slot s h)
  have hS : S.Nonempty := univ_nonempty.map
  have hc : S.card = j + 1 := by simp [S]
  have he : k - j = k + 1 - S.card := by rw [hc]; omega
  rw [he]
  apply card_walk_family_le G S hS _ (filter_subset ..)
  intro x hx p hp r hr
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  exact congrFun ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm) i

/-- Number of paths extending an arbitrary fixed block in a fixed slot. -/
theorem card_slice_le (s : ℕ) (h : s + j ≤ k) (q : Fin (j + 1) → V) :
    ((pathSet G k).filter (fun p => slice p s h = q)).card ≤ G.maxDegree ^ (k - j) :=
  (card_le_card (filter_subset_filter _ (pathSet_subset_walkSet G k))).trans
    (card_walk_slice_le G s h q)

/-- Fin-indexed form of the fixed-slot extension bound. -/
theorem card_sliceAt_le (hj : j ≤ k) (s : Fin (k - j + 1)) (q : Fin (j + 1) → V) :
    ((pathSet G k).filter (fun p => sliceAt p hj s = q)).card ≤ G.maxDegree ^ (k - j) :=
  card_slice_le G s.val _ q

/-- Any of a finite family of prescribed subpaths, at any possible slot. -/
theorem card_contains_slice_le (hj : j ≤ k) (Q : Finset (Fin (j + 1) → V)) :
    ((pathSet G k).filter (fun p => ∃ s, sliceAt p hj s ∈ Q)).card ≤
      (k - j + 1) * (Q.card * G.maxDegree ^ (k - j)) := by
  let B (s : Fin (k - j + 1)) := (pathSet G k).filter (fun p => sliceAt p hj s ∈ Q)
  have hslot (s) : (B s).card ≤ Q.card * G.maxDegree ^ (k - j) := by
    rw [Nat.mul_comm]
    apply card_le_mul_card_image_of_maps_to (f := fun p => sliceAt p hj s)
      (fun _ hp => (mem_filter.mp hp).2)
    exact fun q _ => (card_le_card (filter_subset_filter _ (filter_subset ..))).trans
      (card_sliceAt_le G hj s q)
  calc
    _ ≤ (univ.biUnion B).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hpath, s, hs⟩ := mem_filter.mp hp
      exact mem_biUnion.mpr ⟨s, mem_univ _, mem_filter.mpr ⟨hpath, hs⟩⟩
    _ ≤ _ := by simpa only [card_univ, Fintype.card_fin] using
        card_biUnion_le_card_mul univ B _ (fun s _ => hslot s)

/-- Walks with two distinct positions pinned, including the case of equal prescribed values. -/
theorem card_walk_pair_le {i l : Fin (k + 1)} (hil : i ≠ l) (v w : V) :
    ((walkSet G k).filter (fun p => p i = v ∧ p l = w)).card ≤ G.maxDegree ^ (k - 1) := by
  let S : Finset (Fin (k + 1)) := {i, l}
  have hc : k - 1 = k + 1 - S.card := by rw [show S.card = 2 from card_pair hil]; omega
  rw [hc]
  apply card_walk_family_le G S ⟨i, mem_insert_self ..⟩ _ (filter_subset ..)
  intro x hx p hp q hq
  obtain ⟨hpv, hpw⟩ := (mem_filter.mp hp).2
  obtain ⟨hqv, hqw⟩ := (mem_filter.mp hq).2
  rcases mem_insert.mp hx with rfl | hx
  · exact hpv.trans hqv.symm
  · obtain rfl := mem_singleton.mp hx
    exact hpw.trans hqw.symm

/-- Length-`k` paths with two specified entries. There is no factor of `|V|`. -/
theorem card_pair_le {i l : Fin (k + 1)} (hil : i ≠ l) (v w : V) :
    ((pathSet G k).filter (fun p => p i = v ∧ p l = w)).card ≤ G.maxDegree ^ (k - 1) :=
  (card_le_card (filter_subset_filter _ (pathSet_subset_walkSet G k))).trans
    (card_walk_pair_le G hil v w)

/-- With one entry pinned, walks meeting `w` at any *other* entry. The pinned
entry can be either endpoint (or any internal position). -/
theorem card_walk_hit_le (i : Fin (k + 1)) (v w : V) :
    ((walkSet G k).filter (fun p => p i = v ∧ ∃ l ≠ i, p l = w)).card ≤
      k * G.maxDegree ^ (k - 1) := by
  let J := univ.erase i
  let B (l : Fin (k + 1)) := (walkSet G k).filter (fun p => p i = v ∧ p l = w)
  have hcover : (walkSet G k).filter (fun p => p i = v ∧ ∃ l ≠ i, p l = w) ⊆ J.biUnion B := by
    intro p hp
    obtain ⟨hwalk, hv, l, hli, hw⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨l, mem_erase.mpr ⟨hli, mem_univ _⟩, mem_filter.mpr ⟨hwalk, hv, hw⟩⟩
  calc
    _ ≤ (J.biUnion B).card := card_le_card hcover
    _ ≤ J.card * G.maxDegree ^ (k - 1) := card_biUnion_le_card_mul J B _ fun l hl =>
      card_walk_pair_le G (mem_erase.mp hl).1.symm v w
    _ = _ := by simp [J, card_erase_of_mem]

/-- With one entry pinned, paths meeting a forbidden vertex somewhere else. -/
theorem card_hit_le (i : Fin (k + 1)) (v w : V) :
    ((pathSet G k).filter (fun p => p i = v ∧ ∃ l ≠ i, p l = w)).card ≤
      k * G.maxDegree ^ (k - 1) :=
  (card_le_card (filter_subset_filter _ (pathSet_subset_walkSet G k))).trans
    (card_walk_hit_le G i v w)

/-- Either endpoint can be pinned while a prescribed forbidden vertex occurs internally. -/
theorem card_internal_hit_le (e : Fin (k + 1)) (he : e = 0 ∨ e = Fin.last k) (v w : V) :
    ((pathSet G k).filter (fun p => p e = v ∧ HitsInternal p w)).card ≤
      k * G.maxDegree ^ (k - 1) := by
  refine (card_le_card ?_).trans (card_hit_le G e v w)
  intro p hp
  obtain ⟨hpath, hv, i, hi₀, hi₁, hw⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hpath, hv, i, he.elim (fun h => h ▸ hi₀) (fun h => h ▸ hi₁), hw⟩

/-- Union bound for a finite set of forbidden internal vertices and a pinned endpoint. -/
theorem card_internal_hit_set_le (e : Fin (k + 1)) (he : e = 0 ∨ e = Fin.last k) (v : V)
    (W : Finset V) :
    ((pathSet G k).filter (fun p => p e = v ∧ ∃ w ∈ W, HitsInternal p w)).card ≤
      W.card * (k * G.maxDegree ^ (k - 1)) := by
  let B (w : V) := (pathSet G k).filter (fun p => p e = v ∧ HitsInternal p w)
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul W B _
    (fun w _ => card_internal_hit_le G e he v w))
  intro p hp
  obtain ⟨hpath, hv, w, hw, hit⟩ := mem_filter.mp hp
  exact mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨hpath, hv, hit⟩⟩

end Finite
end Erdos571.UpperPathCount
