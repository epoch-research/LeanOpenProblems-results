import Submission.GreedyUpper184

/-!
# Endpoint reselection and a saturated core

This file is partial work toward Erdős 184.  It formalizes an irreversible
first/last-available endpoint selection, not a solution of the conjecture.
-/

open SimpleGraph
set_option linter.style.openClassical false
open scoped Classical

namespace Erdos184.EndpointBalance

universe u

noncomputable section

/- ## The one-path order calculation -/

/-- The first available index, with the arbitrary default `0` for an empty set. -/
def firstIndex (A : Finset ℕ) : ℕ :=
  if h : A.Nonempty then A.min' h else 0

/-- The last available index, with the same default for an empty set. -/
def lastIndex (A : Finset ℕ) : ℕ :=
  if h : A.Nonempty then A.max' h else 0

/-- An index set gives a nonempty retained path exactly when its two extremal
available indices are distinct. -/
def accepted (A : Finset ℕ) : Prop := firstIndex A < lastIndex A

theorem firstIndex_mem {A : Finset ℕ} (h : A.Nonempty) : firstIndex A ∈ A := by
  simp only [firstIndex, dif_pos h]
  exact A.min'_mem h

theorem lastIndex_mem {A : Finset ℕ} (h : A.Nonempty) : lastIndex A ∈ A := by
  simp only [lastIndex, dif_pos h]
  exact A.max'_mem h

theorem first_le_of_mem {A : Finset ℕ} {i : ℕ} (hi : i ∈ A) :
    firstIndex A ≤ i := by
  have h : A.Nonempty := ⟨i, hi⟩
  simpa [firstIndex, h] using A.min'_le i hi

theorem le_last_of_mem {A : Finset ℕ} {i : ℕ} (hi : i ∈ A) :
    i ≤ lastIndex A := by
  have h : A.Nonempty := ⟨i, hi⟩
  simpa [lastIndex, h] using A.le_max' i hi

theorem first_le_last (A : Finset ℕ) : firstIndex A ≤ lastIndex A := by
  by_cases h : A.Nonempty
  · simpa [firstIndex, lastIndex, h] using A.min'_le_max' h
  · simp [firstIndex, lastIndex, h]

theorem accepted_nonempty {A : Finset ℕ} (h : accepted A) : A.Nonempty := by
  by_contra hn
  simp [accepted, firstIndex, lastIndex, hn] at h

theorem accepted_iff_card (A : Finset ℕ) : accepted A ↔ 2 ≤ A.card := by
  constructor
  · intro h
    have hn := accepted_nonempty h
    have hm := firstIndex_mem hn
    have hM := lastIndex_mem hn
    have hne : firstIndex A ≠ lastIndex A := Nat.ne_of_lt h
    have hc := Finset.one_lt_card.mpr ⟨firstIndex A, hm, lastIndex A, hM, hne⟩
    omega
  · intro h
    have hn : A.Nonempty := Finset.card_pos.mp (by omega)
    have hlt := A.min'_lt_max'_of_card (by omega : 1 < A.card)
    simpa [accepted, firstIndex, lastIndex, hn] using hlt

theorem mem_eq_first_of_not_accepted {A : Finset ℕ} (h : ¬ accepted A)
    {i : ℕ} (hi : i ∈ A) : i = firstIndex A := by
  have h₁ := first_le_of_mem hi
  have h₂ := le_last_of_mem hi
  have h₃ := first_le_last A
  dsimp [accepted] at h
  omega

/-- The indices of the edges retained between the two selected vertices. -/
def keptIndices (A : Finset ℕ) : Finset ℕ :=
  if accepted A then Finset.Ico (firstIndex A) (lastIndex A) else ∅

/-- The two possible boundary indices.  In the rejected case they are the
edges incident with the unique available vertex, if there is one. -/
def boundaryIndices (A : Finset ℕ) : Finset ℕ :=
  if accepted A then {firstIndex A - 1, lastIndex A}
  else {firstIndex A - 1, firstIndex A}

theorem boundaryIndices_card (A : Finset ℕ) : (boundaryIndices A).card ≤ 2 := by
  by_cases h : accepted A
  · rw [boundaryIndices, if_pos h]
    have hh := Finset.card_insert_le (firstIndex A - 1) ({lastIndex A} : Finset ℕ)
    simpa using hh
  · rw [boundaryIndices, if_neg h]
    have hh := Finset.card_insert_le (firstIndex A - 1) ({firstIndex A} : Finset ℕ)
    simpa using hh

theorem keptIndices_subset (A : Finset ℕ) {n : ℕ}
    (hA : ∀ i ∈ A, i ≤ n) : keptIndices A ⊆ Finset.range n := by
  intro j hj
  by_cases ha : accepted A
  · have hn := accepted_nonempty ha
    have hb := hA (lastIndex A) (lastIndex_mem hn)
    simp only [keptIndices, if_pos ha, Finset.mem_Ico] at hj
    exact Finset.mem_range.mpr (by omega)
  · simp [keptIndices, ha] at hj

/-- If an edge is erased, its two consecutive indices cannot both be
available.  This is purely an order fact, independent of the graph. -/
theorem erased_not_both_available (A : Finset ℕ) (j : ℕ)
    (he : j ∉ keptIndices A) : ¬ (j ∈ A ∧ j + 1 ∈ A) := by
  rintro ⟨hj, hj1⟩
  by_cases ha : accepted A
  · have h₁ := first_le_of_mem hj
    have h₂ := le_last_of_mem hj1
    apply he
    simp only [keptIndices, if_pos ha, Finset.mem_Ico]
    omega
  · have h₁ := mem_eq_first_of_not_accepted ha hj
    have h₂ := mem_eq_first_of_not_accepted ha hj1
    omega

/-- Every erased edge incident to an available vertex is one of at most two
boundary edges. -/
theorem erased_available_mem_boundary (A : Finset ℕ) (j : ℕ)
    (he : j ∉ keptIndices A) (ha : j ∈ A ∨ j + 1 ∈ A) :
    j ∈ boundaryIndices A := by
  by_cases hs : accepted A
  · simp only [keptIndices, if_pos hs, Finset.mem_Ico, not_and_or] at he
    simp only [boundaryIndices, if_pos hs, Finset.mem_insert, Finset.mem_singleton]
    rcases ha with hj | hj
    · have h₁ := first_le_of_mem hj
      have h₂ := le_last_of_mem hj
      omega
    · have h₁ := first_le_of_mem hj
      have h₂ := le_last_of_mem hj
      omega
  · simp only [boundaryIndices, if_neg hs, Finset.mem_insert, Finset.mem_singleton]
    rcases ha with hj | hj
    · have h := mem_eq_first_of_not_accepted hs hj
      omega
    · have h := mem_eq_first_of_not_accepted hs hj
      omega

/- ## Sequential selection on actual simple graph walks -/

/-- A nontrivial simple path, including its ambient graph and its ordered
walk.  The input family will be indexed by `Fin p` in processing order. -/
structure InputPath {V : Type u} (G : SimpleGraph V) where
  start : V
  finish : V
  walk : G.Walk start finish
  simple : walk.IsPath
  nontrivial : 0 < walk.length

variable {V : Type u} {G : SimpleGraph V}

/-- Indices of vertices whose current load is below the capacity. -/
def available (P : InputPath G) (r : ℕ) (load : V → ℕ) : Finset ℕ :=
  (Finset.range (P.walk.length + 1)).filter (fun j ↦ load (P.walk.getVert j) < r)

@[simp] theorem mem_available (P : InputPath G) (r : ℕ) (load : V → ℕ) (j : ℕ) :
    j ∈ available P r load ↔ j ≤ P.walk.length ∧ load (P.walk.getVert j) < r := by
  simp [available]

/-- The two distinct chosen endpoints, or the empty set if the path is
rejected.  Each chosen endpoint receives one unit of load. -/
def endpointSet (P : InputPath G) (r : ℕ) (load : V → ℕ) : Finset V :=
  let A := available P r load
  if accepted A then {P.walk.getVert (firstIndex A), P.walk.getVert (lastIndex A)}
  else ∅

theorem selected_vertices_ne (P : InputPath G) (r : ℕ) (load : V → ℕ)
    (h : accepted (available P r load)) :
    P.walk.getVert (firstIndex (available P r load)) ≠
      P.walk.getVert (lastIndex (available P r load)) := by
  let A := available P r load
  have hn : A.Nonempty := accepted_nonempty h
  have hfirst : firstIndex A ≤ P.walk.length := (mem_available P r load _).mp
    (firstIndex_mem hn) |>.1
  have hlast : lastIndex A ≤ P.walk.length := (mem_available P r load _).mp
    (lastIndex_mem hn) |>.1
  intro heq
  have heq' : firstIndex A = lastIndex A := P.simple.getVert_injOn hfirst hlast heq
  have hlt : firstIndex A < lastIndex A := h
  omega

theorem endpointSet_card (P : InputPath G) (r : ℕ) (load : V → ℕ) :
    (endpointSet P r load).card = if accepted (available P r load) then 2 else 0 := by
  by_cases h : accepted (available P r load)
  · simp [endpointSet, h, selected_vertices_ne P r load h]
  · simp [endpointSet, h]

theorem endpointSet_available (P : InputPath G) (r : ℕ) (load : V → ℕ)
    {v : V} (hv : v ∈ endpointSet P r load) : load v < r := by
  let A := available P r load
  by_cases h : accepted A
  · have hn := accepted_nonempty h
    have hf : load (P.walk.getVert (firstIndex A)) < r :=
      ((mem_available P r load _).mp (firstIndex_mem hn)).2
    have hl : load (P.walk.getVert (lastIndex A)) < r :=
      ((mem_available P r load _).mp (lastIndex_mem hn)).2
    have hv' : v = P.walk.getVert (firstIndex A) ∨ v = P.walk.getVert (lastIndex A) := by
      simpa [endpointSet, A, h] using hv
    rcases hv' with rfl | rfl <;> assumption
  · simp [endpointSet, A, h] at hv

/-- Process one path, leaving loads unchanged except at its selected endpoints. -/
def stepLoad (P : InputPath G) (r : ℕ) (load : V → ℕ) (v : V) : ℕ :=
  load v + if v ∈ endpointSet P r load then 1 else 0

theorem stepLoad_monotone (P : InputPath G) (r : ℕ) (load : V → ℕ) (v : V) :
    load v ≤ stepLoad P r load v := by
  simp [stepLoad]

theorem stepLoad_bounded (P : InputPath G) (r : ℕ) (load : V → ℕ)
    (hload : ∀ v, load v ≤ r) (v : V) : stepLoad P r load v ≤ r := by
  by_cases hv : v ∈ endpointSet P r load
  · have ha := endpointSet_available P r load hv
    simp [stepLoad, hv]
    omega
  · simpa [stepLoad, hv] using hload v

theorem stepLoad_sum [Fintype V] (P : InputPath G) (r : ℕ) (load : V → ℕ) :
    (∑ v : V, stepLoad P r load v) =
      (∑ v : V, load v) + (if accepted (available P r load) then 2 else 0) := by
  classical
  simp only [stepLoad, Finset.sum_add_distrib]
  rw [Finset.sum_boole]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id, endpointSet_card]

/-- `loadAt P r n` is the load immediately before processing index `n`.
For `n ≥ p` it stays constant; the initial load is zero. -/
def loadAt {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) : ℕ → V → ℕ
  | 0 => fun _ ↦ 0
  | n + 1 =>
      if h : n < p then stepLoad (P ⟨n, h⟩) r (loadAt P r n)
      else loadAt P r n

/-- Whether a given natural index is in range and is retained. -/
def chosenAt {p : ℕ} (P : Fin p → InputPath G) (r n : ℕ) : Prop :=
  ∃ h : n < p, accepted (available (P ⟨n, h⟩) r (loadAt P r n))

/-- Whether the path at this index contributes an endpoint occurrence at `v`. -/
def chargedAt {p : ℕ} (P : Fin p → InputPath G) (r n : ℕ) (v : V) : Prop :=
  ∃ h : n < p, v ∈ endpointSet (P ⟨n, h⟩) r (loadAt P r n)

/-- Number of retained paths among the first `n` processing slots. -/
def chosenCount {p : ℕ} (P : Fin p → InputPath G) (r n : ℕ) : ℕ :=
  ((Finset.range n).filter (chosenAt P r)).card

/-- The endpoint load calculated from the actual selected paths. -/
def endpointCount {p : ℕ} (P : Fin p → InputPath G) (r n : ℕ) (v : V) : ℕ :=
  ((Finset.range n).filter (fun k ↦ chargedAt P r k v)).card

@[simp] theorem chosenAt_of_lt {p : ℕ} (P : Fin p → InputPath G) (r n : ℕ) (h : n < p) :
    chosenAt P r n ↔ accepted (available (P ⟨n, h⟩) r (loadAt P r n)) := by
  simp [chosenAt, h]

@[simp] theorem chargedAt_of_lt {p : ℕ} (P : Fin p → InputPath G) (r n : ℕ) (v : V)
    (h : n < p) :
    chargedAt P r n v ↔ v ∈ endpointSet (P ⟨n, h⟩) r (loadAt P r n) := by
  simp [chargedAt, h]

theorem chosenCount_succ {p : ℕ} (P : Fin p → InputPath G) (r n : ℕ) :
    chosenCount P r (n + 1) = chosenCount P r n + (if chosenAt P r n then 1 else 0) := by
  simp only [chosenCount, Finset.card_filter, Finset.sum_range_succ]

theorem endpointCount_succ {p : ℕ} (P : Fin p → InputPath G) (r n : ℕ) (v : V) :
    endpointCount P r (n + 1) v =
      endpointCount P r n v + (if chargedAt P r n v then 1 else 0) := by
  simp only [endpointCount, Finset.card_filter, Finset.sum_range_succ]

/-- The recursive load is exactly the number of selected endpoint occurrences. -/
theorem loadAt_eq_endpointCount {p : ℕ} (P : Fin p → InputPath G) (r n : ℕ) (v : V) :
    loadAt P r n v = endpointCount P r n v := by
  induction n with
  | zero => simp [loadAt, endpointCount]
  | succ n ih =>
    rw [loadAt, endpointCount_succ]
    by_cases h : n < p
    · simp only [dif_pos h, chargedAt_of_lt P r n v h, stepLoad, ih]
    · have hc : ¬ chargedAt P r n v := by simp [chargedAt, h]
      simp [h, hc, ih]

theorem loadAt_le_succ {p : ℕ} (P : Fin p → InputPath G) (r n : ℕ) (v : V) :
    loadAt P r n v ≤ loadAt P r (n + 1) v := by
  rw [loadAt]
  by_cases h : n < p
  · simpa only [dif_pos h] using stepLoad_monotone (P ⟨n, h⟩) r (loadAt P r n) v
  · simp [h]

theorem loadAt_mono {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) (v : V) :
    Monotone (fun n ↦ loadAt P r n v) :=
  monotone_nat_of_le_succ (fun n ↦ loadAt_le_succ P r n v)

theorem loadAt_bounded {p : ℕ} (P : Fin p → InputPath G) (r n : ℕ) (v : V) :
    loadAt P r n v ≤ r := by
  induction n generalizing v with
  | zero => simp [loadAt]
  | succ n ih =>
    rw [loadAt]
    by_cases h : n < p
    · rw [dif_pos h]
      exact stepLoad_bounded (P ⟨n, h⟩) r (loadAt P r n)
        (fun w ↦ ih w) v
    · simpa [h] using ih v

/-- Every retained path contributes exactly two endpoint occurrences. -/
theorem loadAt_sum [Fintype V] {p : ℕ} (P : Fin p → InputPath G) (r n : ℕ) :
    (∑ v : V, loadAt P r n v) = 2 * chosenCount P r n := by
  induction n with
  | zero => simp [loadAt, chosenCount]
  | succ n ih =>
    simp only [loadAt, chosenCount_succ]
    by_cases h : n < p
    · simp only [dif_pos h, chosenAt_of_lt P r n h, stepLoad_sum, ih]
      split_ifs <;> omega
    · have hc : ¬ chosenAt P r n := by simp [chosenAt, h]
      simp [h, hc, ih]

theorem chosenCount_le {p : ℕ} (P : Fin p → InputPath G) (r n : ℕ) :
    chosenCount P r n ≤ n := by
  simpa [chosenCount] using Finset.card_filter_le (s := Finset.range n) (p := chosenAt P r)

/-- The final saturated vertices. -/
def saturated [Fintype V] {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) : Finset V :=
  Finset.univ.filter (fun v ↦ loadAt P r p v = r)

@[simp] theorem mem_saturated [Fintype V] {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) (v : V) :
    v ∈ saturated P r ↔ loadAt P r p v = r := by
  simp [saturated]

theorem not_saturated_lt [Fintype V] {p : ℕ} (P : Fin p → InputPath G) (r : ℕ)
    {v : V} (h : v ∉ saturated P r) : loadAt P r p v < r := by
  have hb := loadAt_bounded P r p v
  have hn : loadAt P r p v ≠ r := by simpa using h
  omega

/-- Saturation charging: `r * |S| ≤ 2q ≤ 2p`. -/
theorem saturated_charge [Fintype V] {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) :
    r * (saturated P r).card ≤ 2 * chosenCount P r p ∧ chosenCount P r p ≤ p := by
  have hs : (∑ v ∈ saturated P r, loadAt P r p v) = (saturated P r).card * r := by
    calc
      _ = ∑ _v ∈ saturated P r, r := by
        apply Finset.sum_congr rfl
        intro v hv
        exact (mem_saturated P r v).mp hv
      _ = _ := by simp
  have hsub : (∑ v ∈ saturated P r, loadAt P r p v) ≤
      ∑ v : V, loadAt P r p v :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  rw [hs, loadAt_sum] at hsub
  exact ⟨by simpa [Nat.mul_comm] using hsub, chosenCount_le P r p⟩

/-- A vertex which is not saturated at the end was available whenever any
of its positions was processed. -/
theorem available_of_not_saturated [Fintype V] {p : ℕ}
    (P : Fin p → InputPath G) (r : ℕ) (i : Fin p) (j : ℕ)
    (hj : j ≤ (P i).walk.length) (hv : (P i).walk.getVert j ∉ saturated P r) :
    j ∈ available (P i) r (loadAt P r i.val) := by
  apply (mem_available _ _ _ _).mpr
  refine ⟨hj, ?_⟩
  exact lt_of_le_of_lt (loadAt_mono P r _ (Nat.le_of_lt i.isLt))
    (not_saturated_lt P r hv)

/- ## Erased and retained edges -/

/-- The edge at position `j` of the original ordered walk. -/
def edgeAt (P : InputPath G) (j : ℕ) : Sym2 V :=
  s(P.walk.getVert j, P.walk.getVert (j + 1))

theorem edgeAt_mem_walk (P : InputPath G) {j : ℕ} (hj : j < P.walk.length) :
    edgeAt P j ∈ P.walk.edgeSet := by
  change s(P.walk.getVert j, P.walk.getVert (j + 1)) ∈ P.walk.edges
  exact (P.walk.mk_mem_edges_iff_exists).mpr ⟨j, hj, rfl⟩

theorem edgeAt_mem_graph (P : InputPath G) {j : ℕ} (hj : j < P.walk.length) :
    edgeAt P j ∈ G.edgeSet :=
  P.walk.edges_subset_edgeSet (edgeAt_mem_walk P hj)

/-- On a simple path, the original edge index is uniquely determined by the
unordered edge. -/
theorem edgeAt_injective (P : InputPath G) {j k : ℕ}
    (hj : j < P.walk.length) (hk : k < P.walk.length)
    (he : edgeAt P j = edgeAt P k) : j = k := by
  have hj' : j < P.walk.edges.length := by simpa using hj
  have hk' : k < P.walk.edges.length := by simpa using hk
  have he' : P.walk.edges[j]'hj' = P.walk.edges[k]'hk' := by
    simpa only [Walk.getElem_edges, edgeAt] using he
  exact (P.simple.isTrail.edges_nodup.getElem_inj_iff).mp he'

/-- Available vertex positions as seen immediately before the `i`-th path. -/
def availableAt {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) (i : Fin p) : Finset ℕ :=
  available (P i) r (loadAt P r i.val)

/-- Positions of the kept edges of the `i`-th path. -/
def keptAt {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) (i : Fin p) : Finset ℕ :=
  keptIndices (availableAt P r i)

/-- Positions erased from the `i`-th path. -/
def erasedAt {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) (i : Fin p) : Finset ℕ :=
  Finset.range (P i).walk.length \ keptAt P r i

theorem keptAt_subset_range {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) (i : Fin p) :
    keptAt P r i ⊆ Finset.range (P i).walk.length := by
  apply keptIndices_subset
  intro j hj
  exact ((mem_available _ _ _ _).mp hj).1

@[simp] theorem mem_erasedAt {p : ℕ} (P : Fin p → InputPath G) (r : ℕ)
    (i : Fin p) (j : ℕ) :
    j ∈ erasedAt P r i ↔ j < (P i).walk.length ∧ j ∉ keptAt P r i := by
  simp [erasedAt]

/-- All edges of an input path, as a finite set. -/
def pathEdges (P : InputPath G) : Finset (Sym2 V) :=
  (Finset.range P.walk.length).image (edgeAt P)

/-- The edges kept on a single original path. -/
def retainedEdgesAt {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) (i : Fin p) :
    Finset (Sym2 V) := (keptAt P r i).image (edgeAt (P i))

/-- The edges erased from a single original path. -/
def erasedEdgesAt {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) (i : Fin p) :
    Finset (Sym2 V) := (erasedAt P r i).image (edgeAt (P i))

/-- Union of the edges of the input paths. -/
def originalEdges {p : ℕ} (P : Fin p → InputPath G) : Finset (Sym2 V) :=
  Finset.univ.biUnion (fun i ↦ pathEdges (P i))

/-- Union of the retained path edges. -/
def retainedEdges {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) : Finset (Sym2 V) :=
  Finset.univ.biUnion (retainedEdgesAt P r)

/-- Union of the erased path edges. -/
def erasedEdges {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) : Finset (Sym2 V) :=
  Finset.univ.biUnion (erasedEdgesAt P r)

theorem pathEdges_eq_walk (P : InputPath G) : (pathEdges P : Set (Sym2 V)) = P.walk.edgeSet := by
  ext e
  simp only [Finset.mem_coe, pathEdges, Finset.mem_image, Finset.mem_range, Walk.mem_edgeSet]
  induction e using Sym2.ind with
  | h u v =>
    simpa [edgeAt] using (P.walk.mk_mem_edges_iff_exists (u' := u) (v' := v)).symm

theorem erasedEdges_subset_graph {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) :
    (erasedEdges P r : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨i, _, he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
  exact edgeAt_mem_graph (P i) ((mem_erasedAt P r i j).mp hj).1

/-- Before using edge-disjointness, the retained and erased edges together
cover exactly the original edges. -/
theorem originalEdges_eq_union {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) :
    originalEdges P = retainedEdges P r ∪ erasedEdges P r := by
  ext e
  simp only [originalEdges, retainedEdges, erasedEdges, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and, pathEdges, retainedEdgesAt, erasedEdgesAt, Finset.mem_image]
  constructor
  · rintro ⟨i, j, hj, rfl⟩
    by_cases hk : j ∈ keptAt P r i
    · exact Or.inl ⟨i, j, hk, rfl⟩
    · exact Or.inr ⟨i, j, (mem_erasedAt P r i j).mpr ⟨Finset.mem_range.mp hj, hk⟩, rfl⟩
  · rintro (⟨i, j, hj, rfl⟩ | ⟨i, j, hj, rfl⟩)
    · exact ⟨i, j, keptAt_subset_range P r i hj, rfl⟩
    · exact ⟨i, j, Finset.mem_range.mpr ((mem_erasedAt P r i j).mp hj).1, rfl⟩

/-- The stated hypothesis that different input paths have disjoint edge sets. -/
def EdgeDisjointPaths {p : ℕ} (P : Fin p → InputPath G) : Prop :=
  ∀ i j, i ≠ j → Disjoint (P i).walk.edgeSet (P j).walk.edgeSet

/-- For edge-disjoint input paths, no erased edge is also retained. -/
theorem retained_disjoint_erased {p : ℕ} (P : Fin p → InputPath G) (r : ℕ)
    (hd : EdgeDisjointPaths P) : Disjoint (retainedEdges P r) (erasedEdges P r) := by
  apply Finset.disjoint_left.mpr
  intro e hk he
  obtain ⟨i, _, hk⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp hk
  obtain ⟨i', _, he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨k, hk, hkEq⟩ := Finset.mem_image.mp he
  have hjb : j < (P i).walk.length := Finset.mem_range.mp (keptAt_subset_range P r i hj)
  have hkb : k < (P i').walk.length := ((mem_erasedAt P r i' k).mp hk).1
  by_cases hii : i = i'
  · subst i'
    have heq : edgeAt (P i) j = edgeAt (P i) k := hjEq.trans hkEq.symm
    have hjk := edgeAt_injective (P i) hjb hkb heq
    subst k
    exact ((mem_erasedAt P r i j).mp hk).2 hj
  · have hdis := hd i i' hii
    have he1 : e ∈ (P i).walk.edgeSet := hjEq ▸ edgeAt_mem_walk (P i) hjb
    have he2 : e ∈ (P i').walk.edgeSet := hkEq ▸ edgeAt_mem_walk (P i') hkb
    exact Set.disjoint_left.mp hdis he1 he2

/-- An erased edge has at least one saturated endpoint. -/
theorem erased_index_has_saturated_endpoint [Fintype V] {p : ℕ}
    (P : Fin p → InputPath G) (r : ℕ) (i : Fin p) (j : ℕ)
    (hj : j ∈ erasedAt P r i) :
    (P i).walk.getVert j ∈ saturated P r ∨ (P i).walk.getVert (j + 1) ∈ saturated P r := by
  have hj' := (mem_erasedAt P r i j).mp hj
  by_contra hn
  have hn1 : (P i).walk.getVert j ∉ saturated P r := fun h ↦ hn (Or.inl h)
  have hn2 : (P i).walk.getVert (j + 1) ∉ saturated P r := fun h ↦ hn (Or.inr h)
  have ha1 : j ∈ availableAt P r i :=
    available_of_not_saturated P r i j (by omega) hn1
  have ha2 : j + 1 ∈ availableAt P r i :=
    available_of_not_saturated P r i (j + 1) (by omega) hn2
  exact erased_not_both_available (availableAt P r i) j hj'.2 ⟨ha1, ha2⟩

/-- An erased edge with a nonsaturated endpoint has one of the two possible
boundary indices for that path. -/
theorem erased_index_at_boundary [Fintype V] {p : ℕ}
    (P : Fin p → InputPath G) (r : ℕ) (i : Fin p) (j : ℕ)
    (hj : j ∈ erasedAt P r i)
    (hn : (P i).walk.getVert j ∉ saturated P r ∨
      (P i).walk.getVert (j + 1) ∉ saturated P r) :
    j ∈ boundaryIndices (availableAt P r i) := by
  have hj' := (mem_erasedAt P r i j).mp hj
  apply erased_available_mem_boundary (availableAt P r i) j hj'.2
  rcases hn with h | h
  · exact Or.inl (available_of_not_saturated P r i j (by omega) h)
  · exact Or.inr (available_of_not_saturated P r i (j + 1) (by omega) h)

/-- Edges inside the saturated core. -/
def interiorEdges [Fintype V] {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) : Finset (Sym2 V) :=
  (erasedEdges P r).filter (fun e ↦ ∀ v ∈ e, v ∈ saturated P r)

/-- Precisely the erased edges having at least one endpoint outside the core.
The theorem below shows that their other endpoint is in the core. -/
def crossingEdges [Fintype V] {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) : Finset (Sym2 V) :=
  (erasedEdges P r).filter (fun e ↦ ∃ v ∈ e, v ∉ saturated P r)

/-- A finite superset of all crossing edges, with two candidate indices for
each original path.  Some candidates may not be actual graph edges. -/
def boundaryEdges {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) : Finset (Sym2 V) :=
  Finset.univ.biUnion (fun i ↦ (boundaryIndices (availableAt P r i)).image (edgeAt (P i)))

theorem erased_has_saturated_endpoint [Fintype V] {p : ℕ}
    (P : Fin p → InputPath G) (r : ℕ) {e : Sym2 V} (he : e ∈ erasedEdges P r) :
    ∃ v ∈ e, v ∈ saturated P r := by
  obtain ⟨i, _, he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
  rcases erased_index_has_saturated_endpoint P r i j hj with h | h
  · exact ⟨(P i).walk.getVert j, by simp [edgeAt], h⟩
  · exact ⟨(P i).walk.getVert (j + 1), by simp [edgeAt], h⟩

theorem crossingEdges_subset_boundary [Fintype V] {p : ℕ}
    (P : Fin p → InputPath G) (r : ℕ) : crossingEdges P r ⊆ boundaryEdges P r := by
  intro e he
  obtain ⟨he, v, hv, hn⟩ := Finset.mem_filter.mp he
  obtain ⟨i, _, he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
  have hv' : v = (P i).walk.getVert j ∨ v = (P i).walk.getVert (j + 1) := by
    simpa [edgeAt, Sym2.mem_iff] using hv
  have hn' : (P i).walk.getVert j ∉ saturated P r ∨
      (P i).walk.getVert (j + 1) ∉ saturated P r := by
    rcases hv' with rfl | rfl
    · exact Or.inl hn
    · exact Or.inr hn
  have hb := erased_index_at_boundary P r i j hj hn'
  apply Finset.mem_biUnion.mpr
  exact ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, hb, rfl⟩⟩

/-- There are at most two crossing edges per original path. -/
theorem crossingEdges_card [Fintype V] {p : ℕ}
    (P : Fin p → InputPath G) (r : ℕ) : (crossingEdges P r).card ≤ 2 * p := by
  calc
    (crossingEdges P r).card ≤ (boundaryEdges P r).card :=
      Finset.card_le_card (crossingEdges_subset_boundary P r)
    _ ≤ ∑ _i : Fin p, 2 := by
      calc
        _ ≤ ∑ i : Fin p, ((boundaryIndices (availableAt P r i)).image (edgeAt (P i))).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin p, 2 := by
          apply Finset.sum_le_sum
          intro i hi
          exact Finset.card_image_le.trans (boundaryIndices_card _)
    _ = 2 * p := by simp [Nat.mul_comm]

/-- The decomposition into core edges and precisely the crossing edges is
disjoint and covers all erased edges. -/
theorem erased_partition [Fintype V] {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) :
    erasedEdges P r = interiorEdges P r ∪ crossingEdges P r ∧
      Disjoint (interiorEdges P r) (crossingEdges P r) := by
  constructor
  · ext e
    simp only [interiorEdges, crossingEdges, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      by_cases hi : ∀ v ∈ e, v ∈ saturated P r
      · exact Or.inl ⟨he, hi⟩
      · push Not at hi
        exact Or.inr ⟨he, hi⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  · apply Finset.disjoint_left.mpr
    intro e hi hx
    have hi' := (Finset.mem_filter.mp hi).2
    obtain ⟨v, hv, hn⟩ := (Finset.mem_filter.mp hx).2
    exact hn (hi' v hv)

/-- Each exceptional edge actually crosses the saturated cut; there are no
erased edges entirely outside the saturated set. -/
theorem crossingEdges_cross [Fintype V] {p : ℕ} (P : Fin p → InputPath G) (r : ℕ)
    {e : Sym2 V} (he : e ∈ crossingEdges P r) :
    (∃ v ∈ e, v ∈ saturated P r) ∧ (∃ v ∈ e, v ∉ saturated P r) := by
  obtain ⟨hed, ho⟩ := Finset.mem_filter.mp he
  exact ⟨erased_has_saturated_endpoint P r hed, ho⟩

/-- The erased-edge graph, with precisely the erased edges and no new edges. -/
def erasedGraph {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (erasedEdges P r : Set (Sym2 V))

theorem edgeSet_erasedGraph {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) :
    (erasedGraph P r).edgeSet = (erasedEdges P r : Set (Sym2 V)) := by
  rw [erasedGraph, edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact fun he ↦ he.1
  · intro he
    exact ⟨he, G.edgeSet_subset_compl_diagSet (erasedEdges_subset_graph P r he)⟩

theorem erasedGraph_le {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) : erasedGraph P r ≤ G := by
  rw [← edgeSet_subset_edgeSet, edgeSet_erasedGraph]
  exact erasedEdges_subset_graph P r

/- ## The retained interval is an actual nontrivial simple subwalk -/

/-- The contiguous portion of a path from its `a`-th to its `b`-th vertex. -/
def segment (P : InputPath G) (a b : ℕ) (hab : a ≤ b) :
    G.Walk (P.walk.getVert a) (P.walk.getVert b) :=
  ((P.walk.drop a).take (b - a)).copy rfl (by
    rw [Walk.drop_getVert]
    congr 1
    omega)

theorem segment_getVert (P : InputPath G) (a b : ℕ) (hab : a ≤ b) (k : ℕ)
    (hk : k ≤ b - a) :
    (segment P a b hab).getVert k = P.walk.getVert (a + k) := by
  simp [segment, Walk.take_getVert, Walk.drop_getVert, Nat.min_eq_right hk]

theorem segment_length (P : InputPath G) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ P.walk.length) : (segment P a b hab).length = b - a := by
  have hh : b - a ≤ P.walk.length - a := by omega
  simp [segment, Nat.min_eq_left hh]

theorem segment_isPath (P : InputPath G) (a b : ℕ) (hab : a ≤ b) :
    (segment P a b hab).IsPath := by
  simpa only [segment, Walk.isPath_copy] using (P.simple.drop a).take (b - a)

theorem segment_isSubwalk (P : InputPath G) (a b : ℕ) (hab : a ≤ b) :
    (segment P a b hab).IsSubwalk P.walk := by
  have hh := ((P.walk.drop a).isSubwalk_take (b - a)).trans (P.walk.isSubwalk_drop a)
  simpa only [segment, Walk.copy_rfl_rfl] using hh.copy rfl
    (show (P.walk.drop a).getVert (b - a) = P.walk.getVert b by
      rw [Walk.drop_getVert]
      congr 1
      omega) rfl rfl

/-- The edge set of a segment is exactly its half-open interval of edge
indices, with no appeal to edge-disjointness between paths. -/
theorem segment_edgeSet (P : InputPath G) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ P.walk.length) :
    (segment P a b hab).edgeSet = ((Finset.Ico a b).image (edgeAt P) : Set (Sym2 V)) := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    simp only [Walk.mem_edgeSet, Walk.mk_mem_edges_iff_exists, Finset.mem_coe,
      Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨k, hk, he⟩
      have hk' : k < b - a := by simpa [segment_length P a b hab hb] using hk
      have hv0 := segment_getVert P a b hab k (by omega)
      have hv1 := segment_getVert P a b hab (k + 1) (by omega)
      refine ⟨a + k, ⟨by omega, by omega⟩, ?_⟩
      simpa [edgeAt, hv0, hv1, Nat.add_assoc] using he
    · rintro ⟨j, ⟨haj, hjb⟩, he⟩
      have h0 : j - a ≤ b - a := by omega
      have h1 : j - a + 1 ≤ b - a := by omega
      refine ⟨j - a, ?_, ?_⟩
      · rw [segment_length P a b hab hb]
        omega
      · have hv0 := segment_getVert P a b hab (j - a) h0
        have hv1 := segment_getVert P a b hab (j - a + 1) h1
        have hj0 : a + (j - a) = j := by omega
        have hj1 : a + (j - a + 1) = j + 1 := by omega
        simpa [edgeAt, hv0, hv1, hj0, hj1] using he

/-- The selected contiguous subpath, indexed by a proof that this path was
accepted.  Its endpoints are exactly the first and last available vertices. -/
def selectedSegment {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) (i : Fin p)
    (h : accepted (availableAt P r i)) :
    G.Walk ((P i).walk.getVert (firstIndex (availableAt P r i)))
      ((P i).walk.getVert (lastIndex (availableAt P r i))) :=
  segment (P i) (firstIndex (availableAt P r i)) (lastIndex (availableAt P r i))
    (Nat.le_of_lt h)

/-- A selected segment is a nontrivial simple contiguous subwalk, and its
edge set is exactly the set declared retained by the algorithm. -/
theorem selectedSegment_spec {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) (i : Fin p)
    (h : accepted (availableAt P r i)) :
    (selectedSegment P r i h).IsPath ∧
      (selectedSegment P r i h).IsSubwalk (P i).walk ∧
      0 < (selectedSegment P r i h).length ∧
      (selectedSegment P r i h).edgeSet = (retainedEdgesAt P r i : Set (Sym2 V)) := by
  let A := availableAt P r i
  have hn : A.Nonempty := accepted_nonempty h
  have hl : lastIndex A ≤ (P i).walk.length :=
    ((mem_available _ _ _ _).mp (lastIndex_mem hn)).1
  have hs : firstIndex A < lastIndex A := h
  have hle : firstIndex A ≤ lastIndex A := Nat.le_of_lt hs
  refine ⟨segment_isPath (P i) _ _ hle, segment_isSubwalk (P i) _ _ hle, ?_, ?_⟩
  · change 0 < (segment (P i) (firstIndex A) (lastIndex A) hle).length
    rw [segment_length _ _ _ hle hl]
    omega
  · change (segment (P i) (firstIndex A) (lastIndex A) hle).edgeSet = _
    rw [segment_edgeSet _ _ _ hle hl]
    simp [retainedEdgesAt, keptAt, keptIndices, A, h]

/-- If fewer than two vertices were available, the entire path is erased. -/
theorem rejected_path_erased {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) (i : Fin p)
    (h : ¬ accepted (availableAt P r i)) :
    retainedEdgesAt P r i = ∅ ∧ erasedEdgesAt P r i = pathEdges (P i) := by
  simp [retainedEdgesAt, erasedEdgesAt, erasedAt, keptAt, keptIndices, pathEdges, h]

/-- Retained portions belonging to different input paths remain edge-disjoint. -/
theorem retainedPaths_pairwise_disjoint {p : ℕ} (P : Fin p → InputPath G) (r : ℕ)
    (hd : EdgeDisjointPaths P) {i j : Fin p} (hij : i ≠ j) :
    Disjoint (retainedEdgesAt P r i) (retainedEdgesAt P r j) := by
  apply Finset.disjoint_left.mpr
  intro e hi hj
  obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hi
  obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hj
  have ha' : a < (P i).walk.length := Finset.mem_range.mp (keptAt_subset_range P r i ha)
  have hb' : b < (P j).walk.length := Finset.mem_range.mp (keptAt_subset_range P r j hb)
  exact Set.disjoint_left.mp (hd i j hij) (haeq ▸ edgeAt_mem_walk (P i) ha')
    (hbeq ▸ edgeAt_mem_walk (P j) hb')

/-- `chosenCount` is the cardinality of the accepted paths in `Fin p`. -/
theorem chosenCount_eq_card_fin {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) :
    chosenCount P r p = (Finset.univ.filter (fun i : Fin p ↦ accepted (availableAt P r i))).card := by
  unfold chosenCount
  apply Finset.card_bij (fun n hn ↦ ⟨n, Finset.mem_range.mp (Finset.mem_filter.mp hn).1⟩)
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnp : n < p := Finset.mem_range.mp hn'.1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (chosenAt_of_lt P r n hnp).mp hn'.2
  · intro n hn m hm he
    exact congrArg Fin.val he
  · intro i hi
    have hi' : accepted (availableAt P r i) := (Finset.mem_filter.mp hi).2
    refine ⟨i.val, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
        (chosenAt_of_lt P r i.val i.isLt).mpr hi'⟩
    · exact Fin.ext rfl

/-- The final load counts exactly the retained path endpoints at each vertex. -/
theorem endpointCount_eq_card_fin {p : ℕ} (P : Fin p → InputPath G) (r : ℕ) (v : V) :
    endpointCount P r p v = (Finset.univ.filter (fun i : Fin p ↦
      v ∈ endpointSet (P i) r (loadAt P r i.val))).card := by
  unfold endpointCount
  apply Finset.card_bij (fun n hn ↦ ⟨n, Finset.mem_range.mp (Finset.mem_filter.mp hn).1⟩)
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnp : n < p := Finset.mem_range.mp hn'.1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (chargedAt_of_lt P r n v hnp).mp hn'.2
  · intro n hn m hm he
    exact congrArg Fin.val he
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    refine ⟨i.val, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
        (chargedAt_of_lt P r i.val v i.isLt).mpr hi'⟩
    · exact Fin.ext rfl

theorem saturated_card_le_div [Fintype V] {p : ℕ} (P : Fin p → InputPath G)
    (r : ℕ) (hr : 0 < r) : (saturated P r).card ≤ (2 * p) / r := by
  apply (Nat.le_div_iff_mul_le hr).mpr
  have hc := saturated_charge P r
  have hq := Nat.mul_le_mul_left 2 hc.2
  simpa [Nat.mul_comm] using hc.1.trans hq

/-- All interior edges are ambient graph edges and both their endpoints are
in the saturated core. -/
theorem interiorEdges_spec [Fintype V] {p : ℕ} (P : Fin p → InputPath G) (r : ℕ)
    {e : Sym2 V} (he : e ∈ interiorEdges P r) :
    e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ saturated P r := by
  have h := Finset.mem_filter.mp he
  exact ⟨erasedEdges_subset_graph P r h.1, h.2⟩

/-- The saturated-core lemma for the actual sequential algorithm.  The
separate `selectedSegment_spec`, `rejected_path_erased`, and
`endpointCount_eq_card_fin` identify the kept edges with the stated contiguous
subpaths and their counted endpoint occurrences. -/
theorem saturated_core [Fintype V] {p : ℕ} (P : Fin p → InputPath G) (r : ℕ)
    (hd : EdgeDisjointPaths P) :
    (∀ v, endpointCount P r p v ≤ r) ∧
    r * (saturated P r).card ≤ 2 * chosenCount P r p ∧
    chosenCount P r p ≤ p ∧
    originalEdges P = retainedEdges P r ∪ erasedEdges P r ∧
    Disjoint (retainedEdges P r) (erasedEdges P r) ∧
    erasedEdges P r = interiorEdges P r ∪ crossingEdges P r ∧
    Disjoint (interiorEdges P r) (crossingEdges P r) ∧
    (∀ e ∈ erasedEdges P r, ∃ v ∈ e, v ∈ saturated P r) ∧
    (∀ e ∈ crossingEdges P r,
      (∃ v ∈ e, v ∈ saturated P r) ∧ (∃ v ∈ e, v ∉ saturated P r)) ∧
    (crossingEdges P r).card ≤ 2 * p := by
  refine ⟨?_, (saturated_charge P r).1, (saturated_charge P r).2,
    originalEdges_eq_union P r, retained_disjoint_erased P r hd,
    (erased_partition P r).1, (erased_partition P r).2, ?_, ?_, crossingEdges_card P r⟩
  · intro v
    rw [← loadAt_eq_endpointCount]
    exact loadAt_bounded P r p v
  · intro e he
    exact erased_has_saturated_endpoint P r he
  · intro e he
    exact crossingEdges_cross P r he

/- ## Decomposing an induced core plus crossing singletons -/

/-- A canonical one-edge piece with exactly the prescribed edge. -/
theorem exists_standard_single {W : Type u} (D : SimpleGraph W) (e : D.edgeSet) :
    ∃ K : D.Subgraph, Independent.IsStandardPiece D K ∧ K.edgeSet = {e.val} := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h v w =>
    have hvw : D.Adj v w := D.mem_edgeSet.mp he
    exact ⟨D.subgraphOfAdj hvw, Or.inr ⟨v, w, hvw, rfl⟩, edgeSet_subgraphOfAdj hvw⟩

/-- The chosen single-edge piece. -/
def standardSingle {W : Type u} (D : SimpleGraph W) (e : D.edgeSet) : D.Subgraph :=
  Classical.choose (exists_standard_single D e)

theorem standardSingle_good {W : Type u} (D : SimpleGraph W) (e : D.edgeSet) :
    Independent.IsStandardPiece D (standardSingle D e) :=
  (Classical.choose_spec (exists_standard_single D e)).1

theorem standardSingle_edgeSet {W : Type u} (D : SimpleGraph W) (e : D.edgeSet) :
    (standardSingle D e).edgeSet = {e.val} :=
  (Classical.choose_spec (exists_standard_single D e)).2

/-- Injective graph homomorphisms carry canonical cycles and edges to
canonical cycles and edges. -/
theorem standard_piece_map_injective {U W : Type u} {H : SimpleGraph U} {D : SimpleGraph W}
    (f : H →g D) (hf : Function.Injective f) (K : H.Subgraph)
    (hK : Independent.IsStandardPiece H K) : Independent.IsStandardPiece D (K.map f) := by
  rcases hK with ⟨v, c, hc, rfl⟩ | ⟨v, w, hvw, rfl⟩
  · exact Or.inl ⟨f v, c.map f, hc.map hf, Walk.toSubgraph_map f c⟩
  · exact Or.inr ⟨f v, f w, f.map_adj hvw, (map_subgraphOfAdj f hvw).symm⟩

/-- An edge whose endpoints are in `S` comes from the graph induced on `S`. -/
theorem exists_induced_edge {W : Type u} (D : SimpleGraph W) (S : Finset W)
    {e : Sym2 W} (he : e ∈ D.edgeSet) (hin : ∀ v ∈ e, v ∈ S) :
    ∃ e' ∈ (D.induce (S : Set W)).edgeSet, Sym2.map Subtype.val e' = e := by
  induction e using Sym2.ind with
  | h v w =>
    have hv : v ∈ S := hin v (by simp)
    have hw : w ∈ S := hin w (by simp)
    let v' : (S : Set W) := ⟨v, hv⟩
    let w' : (S : Set W) := ⟨w, hw⟩
    refine ⟨s(v', w'), ?_, ?_⟩
    · exact he
    · rfl

/-- Every edge of a mapped subgraph of an induced graph has both endpoints in
the inducing vertex set. -/
theorem mapped_induced_edge_inside {W : Type u} (D : SimpleGraph W) (S : Finset W)
    (K : (D.induce (S : Set W)).Subgraph) {e : Sym2 W}
    (he : e ∈ (K.map (Embedding.induce (S : Set W)).toHom).edgeSet) :
    ∀ v ∈ e, v ∈ S := by
  rw [Subgraph.edgeSet_map] at he
  obtain ⟨e', _, rfl⟩ := he
  induction e' using Sym2.ind with
  | h v w =>
    simp only [Sym2.map_mk, Sym2.mem_iff]
    intro x hx
    rcases hx with rfl | rfl
    · exact v.property
    · exact w.property

/-- If every edge outside an induced core is explicitly listed in `X`, then a
standard decomposition of the core, together with singletons for `X`, gives
an exact standard decomposition of the entire graph.  The condition on `X`
is what makes the union edge-disjoint. -/
theorem decompose_core_and_crossings {W : Type u} [Fintype W]
    (D : SimpleGraph W) (S : Finset W) (X : Finset (Sym2 W)) (B : ℕ)
    (hX : ∀ e ∈ X, e ∈ D.edgeSet)
    (hout : ∀ e ∈ X, ∃ v ∈ e, v ∉ S)
    (hcover : ∀ e ∈ D.edgeSet, (∀ v ∈ e, v ∈ S) ∨ e ∈ X)
    (hcore : GreedyUpper.HasStandardDecomposition (D.induce (S : Set W)) B) :
    GreedyUpper.HasStandardDecomposition D (B + X.card) := by
  classical
  obtain ⟨DC, hgoodC, hdC, hcardC⟩ := hcore
  let f : D.induce (S : Set W) →g D := (Embedding.induce (S : Set W)).toHom
  let lift : (D.induce (S : Set W)).Subgraph → D.Subgraph := fun K ↦ K.map f
  let M : Finset D.Subgraph := DC.image lift
  let single : {e // e ∈ X} → D.Subgraph :=
    fun e ↦ standardSingle D ⟨e.val, hX e.val e.property⟩
  let T : Finset D.Subgraph := X.attach.image single
  have hf : Function.Injective f := Subtype.val_injective
  have hMgood : ∀ K ∈ M, Independent.IsStandardPiece D K := by
    intro K hK
    obtain ⟨K', hK', rfl⟩ := Finset.mem_image.mp hK
    exact standard_piece_map_injective f hf K' (hgoodC K' hK')
  have hTgood : ∀ K ∈ T, Independent.IsStandardPiece D K := by
    intro K hK
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hK
    exact standardSingle_good D _
  have hMinside : ∀ K ∈ M, ∀ e ∈ K.edgeSet, ∀ v ∈ e, v ∈ S := by
    intro K hK e he
    obtain ⟨K', hK', rfl⟩ := Finset.mem_image.mp hK
    exact mapped_induced_edge_inside D S K' he
  have hMdisj : (M : Set D.Subgraph).PairwiseDisjoint (fun K ↦ K.edgeSet) := by
    intro K hK L hL hKL
    obtain ⟨K', hK', rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hL
    have hne : K' ≠ L' := fun h ↦ hKL (congrArg lift h)
    change Disjoint (K'.map f).edgeSet (L'.map f).edgeSet
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective hf) (hdC.1 hK' hL' hne)
  have hTdisj : (T : Set D.Subgraph).PairwiseDisjoint (fun K ↦ K.edgeSet) := by
    intro K hK L hL hKL
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp hL
    change Disjoint (single e).edgeSet (single e').edgeSet
    simp only [single, standardSingle_edgeSet, Set.disjoint_singleton]
    intro heq
    apply hKL
    exact congrArg single (Subtype.ext heq)
  have hcross : ∀ K ∈ M, ∀ L ∈ T, Disjoint K.edgeSet L.edgeSet := by
    intro K hK L hL
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hL
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have hx' : x = e.val := by simpa [single, standardSingle_edgeSet] using hx'
    subst x
    obtain ⟨v, hv, hn⟩ := hout e.val e.property
    exact hn (hMinside K hK e.val hx v hv)
  refine ⟨M ∪ T, ?_, ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_union.mp hK with hK | hK
    · exact hMgood K hK
    · exact hTgood K hK
  · constructor
    · intro K hK L hL hKL
      rcases Finset.mem_union.mp hK with hK | hK <;>
        rcases Finset.mem_union.mp hL with hL | hL
      · exact hMdisj hK hL hKL
      · exact hcross K hK L hL
      · exact (hcross L hL K hK).symm
      · exact hTdisj hK hL hKL
    · ext e
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨K, _, he⟩
        exact K.edgeSet_subset he
      · intro he
        rcases hcover e he with hin | hx
        · obtain ⟨e', he', heq⟩ := exists_induced_edge D S he hin
          have heC : e' ∈ ⋃ K ∈ DC, K.edgeSet := hdC.2.symm ▸ he'
          simp only [Set.mem_iUnion] at heC
          obtain ⟨K', hK', heK⟩ := heC
          refine ⟨lift K', Finset.mem_union_left _ (Finset.mem_image.mpr ⟨K', hK', rfl⟩), ?_⟩
          change e ∈ (K'.map f).edgeSet
          rw [Subgraph.edgeSet_map]
          exact ⟨e', heK, heq⟩
        · let e' : {e // e ∈ X} := ⟨e, hx⟩
          refine ⟨single e', Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨e', Finset.mem_attach X e', rfl⟩), ?_⟩
          simp [single, standardSingle_edgeSet, e']
  · calc
      (M ∪ T).card ≤ M.card + T.card := Finset.card_union_le _ _
      _ ≤ DC.card + X.card := Nat.add_le_add Finset.card_image_le (by
        simpa [T] using (Finset.card_image_le : (X.attach.image single).card ≤ X.attach.card))
      _ ≤ B + X.card := Nat.add_le_add_right hcardC _

/-- The explicit core cost supplied by the greedy `n log n` theorem. -/
def greedyCoreCost (k : ℕ) : ℕ := k * (2 * Nat.log2 (k + 2) + 3)

/-- The erased-edge graph can be partitioned into simple cycles and single
edges at cost at most `2p` plus the greedy cost on the saturated core. -/
theorem erased_decomposition_bound [Fintype V] {p : ℕ}
    (P : Fin p → InputPath G) (r : ℕ) :
    GreedyUpper.HasStandardDecomposition (erasedGraph P r)
      (2 * p + greedyCoreCost (saturated P r).card) := by
  classical
  let D := erasedGraph P r
  let S := saturated P r
  let X := crossingEdges P r
  have hX : ∀ e ∈ X, e ∈ D.edgeSet := by
    intro e he
    have he' : e ∈ erasedEdges P r := (Finset.mem_filter.mp he).1
    rw [show D = erasedGraph P r from rfl, edgeSet_erasedGraph]
    exact he'
  have hout : ∀ e ∈ X, ∃ v ∈ e, v ∉ S := by
    intro e he
    exact (Finset.mem_filter.mp he).2
  have hcover : ∀ e ∈ D.edgeSet, (∀ v ∈ e, v ∈ S) ∨ e ∈ X := by
    intro e he
    have he' : e ∈ erasedEdges P r := by
      simpa only [D, edgeSet_erasedGraph, Finset.mem_coe] using he
    have hsplit : e ∈ interiorEdges P r ∪ crossingEdges P r := by
      rw [← (erased_partition P r).1]
      exact he'
    rcases Finset.mem_union.mp hsplit with hi | hx
    · exact Or.inl (Finset.mem_filter.mp hi).2
    · exact Or.inr hx
  have hcore : GreedyUpper.HasStandardDecomposition (D.induce (S : Set V))
      (greedyCoreCost S.card) := by
    let H := D.induce (S : Set V)
    obtain ⟨DC, hgood, hd, hcard⟩ := GreedyUpper.all_graphs_have_nlogn_decomposition H
    obtain ⟨DC', hgood', hd', hcard'⟩ := Independent.normalize_decomposition H DC hd hgood
    refine ⟨DC', hgood', hd', ?_⟩
    simpa [H, greedyCoreCost, Fintype.card_coe] using hcard'.trans hcard
  obtain ⟨A, hgood, hd, hcard⟩ :=
    decompose_core_and_crossings D S X (greedyCoreCost S.card) hX hout hcover hcore
  refine ⟨A, hgood, hd, ?_⟩
  have hxcard : X.card ≤ 2 * p := crossingEdges_card P r
  change A.card ≤ 2 * p + greedyCoreCost S.card
  omega

/-- The capacity chosen to absorb the greedy core cost.  It is logarithmic in
`p`, with a slightly larger constant than the research note because the
available Lean greedy theorem has the factor `2 log₂(k+2)+3`. -/
def logCapacity (p : ℕ) : ℕ := 2 * Nat.log2 (2 * p + 2) + 3

theorem logCapacity_pos (p : ℕ) : 0 < logCapacity p := by
  dsimp [logCapacity]
  omega

/-- With logarithmic capacity, the greedy cycle/singleton decomposition of
the core uses at most `2p` pieces. -/
theorem greedyCoreCost_le_two_mul [Fintype V] {p : ℕ} (P : Fin p → InputPath G) :
    greedyCoreCost (saturated P (logCapacity p)).card ≤ 2 * p := by
  let r := logCapacity p
  let k := (saturated P r).card
  have hr : 1 ≤ r := logCapacity_pos p
  have hcharge : r * k ≤ 2 * p := by
    have hc := saturated_charge P r
    exact hc.1.trans (Nat.mul_le_mul_left 2 hc.2)
  have hk : k ≤ 2 * p := by
    calc
      k = 1 * k := by simp
      _ ≤ r * k := Nat.mul_le_mul_right k hr
      _ ≤ 2 * p := hcharge
  have hlog : Nat.log2 (k + 2) ≤ Nat.log2 (2 * p + 2) := by
    simp only [Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)
  have hfactor : 2 * Nat.log2 (k + 2) + 3 ≤ r := by
    dsimp [r, logCapacity]
    omega
  calc
    greedyCoreCost k = k * (2 * Nat.log2 (k + 2) + 3) := rfl
    _ ≤ k * r := Nat.mul_le_mul_left k hfactor
    _ = r * k := Nat.mul_comm _ _
    _ ≤ 2 * p := hcharge

/-- **Partial progress, not the conjecture:** the erased-edge graph itself has
an exact partition into at most `4p` simple cycles and individual edges,
while the retained path endpoint capacity is logarithmic.  Edges of different
original paths may be mixed in the new cycles. -/
theorem erased_decomposition_linear [Fintype V] {p : ℕ} (P : Fin p → InputPath G) :
    GreedyUpper.HasStandardDecomposition (erasedGraph P (logCapacity p)) (4 * p) := by
  obtain ⟨D, hg, hd, hc⟩ := erased_decomposition_bound P (logCapacity p)
  refine ⟨D, hg, hd, ?_⟩
  have hcore := greedyCoreCost_le_two_mul P
  omega

/-- The `4p`-piece erased-edge partition can be regarded as a family of
subgraphs of the original ambient graph; its union contains no extra edges. -/
theorem erased_decomposition_ambient [Fintype V] {p : ℕ}
    (P : Fin p → InputPath G) :
    ∃ C : Finset G.Subgraph,
      (∀ K ∈ C, Independent.IsStandardPiece G K) ∧
      (C : Set G.Subgraph).PairwiseDisjoint (fun K ↦ K.edgeSet) ∧
      (⋃ K ∈ C, K.edgeSet) = (erasedEdges P (logCapacity p) : Set (Sym2 V)) ∧
      C.card ≤ 4 * p := by
  classical
  let r := logCapacity p
  let D := erasedGraph P r
  let hDG : D ≤ G := erasedGraph_le P r
  let lift : D.Subgraph → G.Subgraph := fun K ↦ K.map (Hom.ofLE hDG)
  obtain ⟨A, hgood, hd, hcard⟩ := erased_decomposition_linear P
  have hLiftEdge (K : D.Subgraph) : (lift K).edgeSet = K.edgeSet := by
    exact GreedyUpper.edgeSet_map_of_le hDG K
  refine ⟨A.image lift, ?_, ?_, ?_, Finset.card_image_le.trans hcard⟩
  · intro K hK
    obtain ⟨K', hK', rfl⟩ := Finset.mem_image.mp hK
    exact GreedyUpper.standard_piece_map_of_le hDG K' (hgood K' hK')
  · intro K hK L hL hKL
    obtain ⟨K', hK', rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hL
    have hne : K' ≠ L' := fun h ↦ hKL (congrArg lift h)
    change Disjoint (lift K').edgeSet (lift L').edgeSet
    rw [hLiftEdge, hLiftEdge]
    exact hd.1 hK' hL' hne
  · calc
      (⋃ K ∈ A.image lift, K.edgeSet) = ⋃ K ∈ A, K.edgeSet := by
        ext e
        simp only [Set.mem_iUnion, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨K, hK, rfl⟩, he⟩
          exact ⟨K, hK, (hLiftEdge K) ▸ he⟩
        · rintro ⟨K, hK, he⟩
          exact ⟨lift K, ⟨K, hK, rfl⟩, (hLiftEdge K).symm ▸ he⟩
      _ = D.edgeSet := hd.2
      _ = (erasedEdges P r : Set (Sym2 V)) := edgeSet_erasedGraph P r

/-- Every repacked erased-edge piece is disjoint from the retained edges. -/
theorem retained_disjoint_from_erased_piece [Fintype V] {p : ℕ}
    (P : Fin p → InputPath G) (r : ℕ) (hd : EdgeDisjointPaths P)
    (C : Finset G.Subgraph)
    (hcover : (⋃ K ∈ C, K.edgeSet) = (erasedEdges P r : Set (Sym2 V)))
    (K : G.Subgraph) (hK : K ∈ C) :
    Disjoint (retainedEdges P r : Set (Sym2 V)) K.edgeSet := by
  apply Set.disjoint_left.mpr
  intro e heR heK
  have heU : e ∈ ⋃ L ∈ C, L.edgeSet := by
    simp only [Set.mem_iUnion]
    exact ⟨K, hK, heK⟩
  rw [hcover] at heU
  exact Finset.disjoint_left.mp (retained_disjoint_erased P r hd) heR heU

/-- A single theorem packages the reselection, its exact partition, its
saturated-core estimates, and the globally repacked erased-edge pieces.  This
leaves the retained paths open; it is not an Erdős 184 decomposition. -/
theorem reselection_logarithmic_linear [Fintype V] {p : ℕ}
    (P : Fin p → InputPath G) (hd : EdgeDisjointPaths P) :
    let r := logCapacity p
    ∃ C : Finset G.Subgraph,
      (∀ i (h : accepted (availableAt P r i)),
        (selectedSegment P r i h).IsPath ∧
        (selectedSegment P r i h).IsSubwalk (P i).walk ∧
        0 < (selectedSegment P r i h).length ∧
        (selectedSegment P r i h).edgeSet = (retainedEdgesAt P r i : Set (Sym2 V))) ∧
      (∀ i, ¬ accepted (availableAt P r i) →
        retainedEdgesAt P r i = ∅ ∧ erasedEdgesAt P r i = pathEdges (P i)) ∧
      (∀ v, (Finset.univ.filter (fun i : Fin p ↦
        v ∈ endpointSet (P i) r (loadAt P r i.val))).card ≤ r) ∧
      r * (saturated P r).card ≤ 2 * chosenCount P r p ∧
      chosenCount P r p ≤ p ∧
      originalEdges P = retainedEdges P r ∪ erasedEdges P r ∧
      Disjoint (retainedEdges P r) (erasedEdges P r) ∧
      (∀ i j, i ≠ j → Disjoint (retainedEdgesAt P r i) (retainedEdgesAt P r j)) ∧
      (erasedEdges P r = interiorEdges P r ∪ crossingEdges P r) ∧
      Disjoint (interiorEdges P r) (crossingEdges P r) ∧
      (∀ e ∈ interiorEdges P r, e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ saturated P r) ∧
      (∀ e ∈ crossingEdges P r,
        (∃ v ∈ e, v ∈ saturated P r) ∧ (∃ v ∈ e, v ∉ saturated P r)) ∧
      (crossingEdges P r).card ≤ 2 * p ∧
      (∀ K ∈ C, Independent.IsStandardPiece G K) ∧
      (C : Set G.Subgraph).PairwiseDisjoint (fun K ↦ K.edgeSet) ∧
      (∀ K ∈ C, Disjoint (retainedEdges P r : Set (Sym2 V)) K.edgeSet) ∧
      (⋃ K ∈ C, K.edgeSet) = (erasedEdges P r : Set (Sym2 V)) ∧
      C.card ≤ 4 * p := by
  dsimp only
  obtain ⟨C, hCgood, hCdisj, hCcover, hCcard⟩ := erased_decomposition_ambient P
  refine ⟨C, ?_, ?_, ?_, (saturated_charge P _).1, (saturated_charge P _).2,
    originalEdges_eq_union P _, retained_disjoint_erased P _ hd, ?_,
    (erased_partition P _).1, (erased_partition P _).2, ?_, ?_, crossingEdges_card P _,
    hCgood, hCdisj, ?_, hCcover, hCcard⟩
  · intro i h
    exact selectedSegment_spec P _ i h
  · intro i h
    exact rejected_path_erased P _ i h
  · intro v
    rw [← endpointCount_eq_card_fin, ← loadAt_eq_endpointCount]
    exact loadAt_bounded P _ p v
  · intro i j hij
    exact retainedPaths_pairwise_disjoint P _ hd hij
  · intro e he
    exact interiorEdges_spec P _ he
  · intro e he
    exact crossingEdges_cross P _ he
  · intro K hK
    exact retained_disjoint_from_erased_piece P _ hd C hCcover K hK

/-- The explicit capacity is genuinely `O(log(p+2))`, including the small
and empty cases. -/
theorem logCapacity_isBigO :
    (fun p : ℕ ↦ (logCapacity p : ℝ)) =O[Filter.atTop]
      (fun p : ℕ ↦ Real.log ((p : ℝ) + 2)) := by
  apply Asymptotics.IsBigO.of_bound (7 / Real.log 2)
  filter_upwards with p
  let L := Nat.log2 (2 * p + 2)
  have hp : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpowN : 2 ^ L ≤ 2 * p + 2 := by
    dsimp [L]
    rw [Nat.log2_eq_log_two]
    apply Nat.pow_log_le_self
    omega
  have hpowR : (2 : ℝ) ^ L ≤ 2 * (p : ℝ) + 2 := by exact_mod_cast hpowN
  have hpowlog : (L : ℝ) * Real.log 2 ≤ Real.log (2 * (p : ℝ) + 2) := by
    have h := Real.log_le_log (show (0 : ℝ) < (2 : ℝ) ^ L by positivity) hpowR
    simpa [Real.log_pow] using h
  have hquad : 2 * (p : ℝ) + 2 ≤ ((p : ℝ) + 2) ^ 2 := by nlinarith
  have hshift : Real.log (2 * (p : ℝ) + 2) ≤ 2 * Real.log ((p : ℝ) + 2) := by
    have h := Real.log_le_log (show (0 : ℝ) < 2 * (p : ℝ) + 2 by linarith) hquad
    simpa [Real.log_pow] using h
  have hbase : Real.log 2 ≤ Real.log ((p : ℝ) + 2) := by
    exact Real.log_le_log (by norm_num) (by linarith)
  have hL : (L : ℝ) ≤ (2 * Real.log ((p : ℝ) + 2)) / Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    exact hpowlog.trans hshift
  have hratio : (1 : ℝ) ≤ Real.log ((p : ℝ) + 2) / Real.log 2 := by
    exact (one_le_div hlog2).mpr hbase
  have hL' : (L : ℝ) ≤ 2 * (Real.log ((p : ℝ) + 2) / Real.log 2) := by
    simpa only [mul_div_assoc] using hL
  have hbudget : 2 * (L : ℝ) + 3 ≤ 7 * (Real.log ((p : ℝ) + 2) / Real.log 2) := by
    linarith
  have hlogpos : 0 ≤ Real.log ((p : ℝ) + 2) := by
    apply Real.log_nonneg
    linarith
  calc
    ‖(logCapacity p : ℝ)‖ = 2 * (L : ℝ) + 3 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      simp [logCapacity, L]
    _ ≤ 7 * (Real.log ((p : ℝ) + 2) / Real.log 2) := hbudget
    _ = (7 / Real.log 2) * ‖Real.log ((p : ℝ) + 2)‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg hlogpos]
      ring

/-- Explicitly: no erased edge has both endpoints outside the saturated
core. -/
theorem no_erased_edge_outside [Fintype V] {p : ℕ} (P : Fin p → InputPath G)
    (r : ℕ) {v w : V} (hv : v ∉ saturated P r) (hw : w ∉ saturated P r) :
    s(v, w) ∉ erasedEdges P r := by
  intro he
  obtain ⟨x, hx, hxs⟩ := erased_has_saturated_endpoint P r he
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact hv hxs
  · exact hw hxs

/-- The interior erased edges really are edges of the induced ambient graph
on the saturated vertices, after the canonical inclusion of edge types. -/
theorem interiorEdges_in_induced_graph [Fintype V] {p : ℕ}
    (P : Fin p → InputPath G) (r : ℕ) {e : Sym2 V} (he : e ∈ interiorEdges P r) :
    ∃ e' ∈ (G.induce (saturated P r : Set V)).edgeSet, Sym2.map Subtype.val e' = e := by
  have h := interiorEdges_spec P r he
  exact exists_induced_edge G (saturated P r) h.1 h.2

/- ## Vertex-level interpretation and boundary checks -/

/-- The set of distinct currently available vertices on a path. -/
def availableVertices (P : InputPath G) (r : ℕ) (load : V → ℕ) : Finset V :=
  P.walk.support.toFinset.filter (fun v ↦ load v < r)

theorem availableVertices_eq_image (P : InputPath G) (r : ℕ) (load : V → ℕ) :
    availableVertices P r load = (available P r load).image P.walk.getVert := by
  ext v
  constructor
  · intro hv
    obtain ⟨hv, hlt⟩ := Finset.mem_filter.mp hv
    have hv' : v ∈ P.walk.support := List.mem_toFinset.mp hv
    obtain ⟨j, hjv, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hv'
    refine Finset.mem_image.mpr ⟨j, (mem_available P r load j).mpr ⟨hj, ?_⟩, hjv⟩
    simpa [hjv] using hlt
  · intro hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (P.walk.getVert_mem_support j),
      ((mem_available P r load j).mp hj).2⟩

/-- On a simple path, available positions and distinct available vertices
have the same cardinality. -/
theorem availableVertices_card (P : InputPath G) (r : ℕ) (load : V → ℕ) :
    (availableVertices P r load).card = (available P r load).card := by
  rw [availableVertices_eq_image]
  apply Finset.card_image_of_injOn
  intro a ha b hb heq
  have ha' : a ≤ P.walk.length := ((mem_available P r load a).mp ha).1
  have hb' : b ≤ P.walk.length := ((mem_available P r load b).mp hb).1
  exact P.simple.getVert_injOn ha' hb' heq

/-- The actual algorithm accepts exactly when at least two distinct vertices,
not merely two indices, are available. -/
theorem accepted_iff_two_available_vertices (P : InputPath G) (r : ℕ) (load : V → ℕ) :
    accepted (available P r load) ↔ 2 ≤ (availableVertices P r load).card := by
  rw [availableVertices_card]
  exact accepted_iff_card _

/-- For an accepted path, the endpoints are available and bound every other
available vertex position from the left and right. -/
theorem selected_are_first_last (P : InputPath G) (r : ℕ) (load : V → ℕ)
    (h : accepted (available P r load)) :
    let A := available P r load
    firstIndex A < lastIndex A ∧ firstIndex A ∈ A ∧ lastIndex A ∈ A ∧
      ∀ j ∈ A, firstIndex A ≤ j ∧ j ≤ lastIndex A := by
  have hn := accepted_nonempty h
  exact ⟨h, firstIndex_mem hn, lastIndex_mem hn, fun _ hj ↦ ⟨first_le_of_mem hj, le_last_of_mem hj⟩⟩

/-- Empty input has no retained or erased edges and no endpoint occurrences. -/
theorem empty_family_check (P : Fin 0 → InputPath G) (r : ℕ) :
    originalEdges P = ∅ ∧ retainedEdges P r = ∅ ∧ erasedEdges P r = ∅ ∧
      chosenCount P r 0 = 0 ∧ ∀ v, endpointCount P r 0 v = 0 := by
  simp [originalEdges, retainedEdges, erasedEdges, chosenCount, endpointCount]

/-- At capacity zero no vertex is available, and every input path is erased.
The main positive-capacity lemma also handles this degenerate case. -/
theorem zero_capacity_check {p : ℕ} (P : Fin p → InputPath G) (i : Fin p) :
    retainedEdgesAt P 0 i = ∅ ∧ erasedEdgesAt P 0 i = pathEdges (P i) := by
  apply rejected_path_erased
  simp [availableAt, available, accepted, firstIndex, lastIndex]

/-- With positive capacity, the first nontrivial input path is kept in full,
since every vertex is initially available. -/
theorem first_path_kept_check {p : ℕ} (P : Fin p → InputPath G) (hp : 0 < p)
    (r : ℕ) (hr : 0 < r) :
    let i : Fin p := ⟨0, hp⟩
    accepted (availableAt P r i) ∧ retainedEdgesAt P r i = pathEdges (P i) ∧
      erasedEdgesAt P r i = ∅ := by
  let i : Fin p := ⟨0, hp⟩
  let n := (P i).walk.length
  have hav : availableAt P r i = Finset.range (n + 1) := by
    ext j
    simp [availableAt, available, loadAt, i, n, hr]
  have hn : (Finset.range (n + 1)).Nonempty := ⟨0, by simp⟩
  have hf : firstIndex (Finset.range (n + 1)) = 0 := by
    rw [firstIndex, dif_pos hn]
    apply (Finset.min'_eq_iff _ hn _).mpr
    exact ⟨by simp, fun _ _ ↦ Nat.zero_le _⟩
  have hl : lastIndex (Finset.range (n + 1)) = n := by
    rw [lastIndex, dif_pos hn]
    apply (Finset.max'_eq_iff _ hn _).mpr
    refine ⟨by simp, ?_⟩
    intro j hj
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have ha : accepted (availableAt P r i) := by
    simp only [accepted, hav, hf, hl]
    exact (P i).nontrivial
  have hk : keptAt P r i = Finset.range n := by
    unfold keptAt keptIndices
    rw [if_pos ha, hav, hf, hl, Nat.Ico_zero_eq_range]
  change accepted (availableAt P r i) ∧ retainedEdgesAt P r i = pathEdges (P i) ∧
    erasedEdgesAt P r i = ∅
  refine ⟨ha, ?_, ?_⟩
  · change (keptAt P r i).image (edgeAt (P i)) =
      (Finset.range n).image (edgeAt (P i))
    rw [hk]
  · change ((Finset.range n \ keptAt P r i).image (edgeAt (P i))) = ∅
    rw [hk]
    simp

/- ## Membership API for the finite edge families -/

@[simp] theorem mem_originalEdges_iff {p : ℕ} (P : Fin p → InputPath G) (e : Sym2 V) :
    e ∈ originalEdges P ↔ ∃ i, e ∈ pathEdges (P i) := by
  simp [originalEdges]

@[simp] theorem mem_retainedEdges_iff {p : ℕ} (P : Fin p → InputPath G) (r : ℕ)
    (e : Sym2 V) : e ∈ retainedEdges P r ↔ ∃ i, e ∈ retainedEdgesAt P r i := by
  simp [retainedEdges]

@[simp] theorem mem_erasedEdges_iff {p : ℕ} (P : Fin p → InputPath G) (r : ℕ)
    (e : Sym2 V) : e ∈ erasedEdges P r ↔ ∃ i, e ∈ erasedEdgesAt P r i := by
  simp [erasedEdges]

@[simp] theorem mem_interiorEdges_iff [Fintype V] {p : ℕ}
    (P : Fin p → InputPath G) (r : ℕ) (e : Sym2 V) :
    e ∈ interiorEdges P r ↔ e ∈ erasedEdges P r ∧ ∀ v ∈ e, v ∈ saturated P r := by
  simp only [interiorEdges, Finset.mem_filter]

@[simp] theorem mem_crossingEdges_iff [Fintype V] {p : ℕ}
    (P : Fin p → InputPath G) (r : ℕ) (e : Sym2 V) :
    e ∈ crossingEdges P r ↔ e ∈ erasedEdges P r ∧ ∃ v ∈ e, v ∉ saturated P r := by
  simp only [crossingEdges, Finset.mem_filter]

@[simp] theorem mem_pathEdges_iff (P : InputPath G) (e : Sym2 V) :
    e ∈ pathEdges P ↔ e ∈ P.walk.edgeSet := by
  change e ∈ (pathEdges P : Set (Sym2 V)) ↔ e ∈ P.walk.edgeSet
  rw [pathEdges_eq_walk]

@[simp] theorem mem_retainedEdgesAt_iff {p : ℕ} (P : Fin p → InputPath G) (r : ℕ)
    (i : Fin p) (e : Sym2 V) :
    e ∈ retainedEdgesAt P r i ↔ ∃ j ∈ keptAt P r i, edgeAt (P i) j = e := by
  simp [retainedEdgesAt]

@[simp] theorem mem_erasedEdgesAt_iff {p : ℕ} (P : Fin p → InputPath G) (r : ℕ)
    (i : Fin p) (e : Sym2 V) :
    e ∈ erasedEdgesAt P r i ↔
      ∃ j, j < (P i).walk.length ∧ j ∉ keptAt P r i ∧ edgeAt (P i) j = e := by
  simp [erasedEdgesAt, and_assoc]

#print axioms mem_erasedEdges_iff
#print axioms first_path_kept_check
#print axioms accepted_iff_two_available_vertices
#print axioms selected_are_first_last
#print axioms empty_family_check
#print axioms zero_capacity_check
#print axioms accepted_iff_card
#print axioms loadAt_eq_endpointCount
#print axioms chosenCount_eq_card_fin
#print axioms selectedSegment_spec
#print axioms rejected_path_erased
#print axioms saturated_core
#print axioms saturated_card_le_div
#print axioms no_erased_edge_outside
#print axioms interiorEdges_in_induced_graph
#print axioms decompose_core_and_crossings
#print axioms erased_decomposition_bound
#print axioms erased_decomposition_linear
#print axioms erased_decomposition_ambient
#print axioms reselection_logarithmic_linear
#print axioms logCapacity_isBigO

end

end Erdos184.EndpointBalance
