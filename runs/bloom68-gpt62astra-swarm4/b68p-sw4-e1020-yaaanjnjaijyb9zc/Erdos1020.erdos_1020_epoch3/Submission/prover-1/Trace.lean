import Submission.Shifts

/-!
# Prefix traces of shifted set families

A trace on a prefix of length `m` is a family on `Fin m`, not on the ambient `Fin n`.
Mapping its vertices back to `Fin n` recovers `Shifts.tracePrefix`.
-/

namespace Erdos1020.Trace

open Finset Shifts
open scoped FinsetFamily

variable {α β : Type*} {n m r k d : ℕ}

/-- Restrict an edge to the first `m` vertices, regarded as an edge on `Fin m`. -/
def traceEdge (hmn : m ≤ n) (e : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun x ↦ x.castLE hmn ∈ e

@[simp] theorem mem_traceEdge {hmn : m ≤ n} {e : Finset (Fin n)} {x : Fin m} :
    x ∈ traceEdge hmn e ↔ x.castLE hmn ∈ e := by
  simp [traceEdge]

/-- Mapping the restricted edge back along the prefix inclusion gives the ambient truncation. -/
theorem map_traceEdge (hmn : m ≤ n) (e : Finset (Fin n)) :
    (traceEdge hmn e).map (Fin.castLEEmb hmn) = e.filter (fun x ↦ x.val < m) := by
  ext x
  rw [mem_map, mem_filter]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨mem_traceEdge.mp hy, y.isLt⟩
  · rintro ⟨hx, hxm⟩
    exact ⟨⟨x.val, hxm⟩, mem_traceEdge.mpr hx, rfl⟩

theorem card_traceEdge (hmn : m ≤ n) (e : Finset (Fin n)) :
    (traceEdge hmn e).card = (e.filter (fun x ↦ x.val < m)).card := by
  rw [← map_traceEdge hmn e, card_map]

theorem card_traceEdge_le (hmn : m ≤ n) (e : Finset (Fin n)) :
    (traceEdge hmn e).card ≤ e.card :=
  (card_traceEdge hmn e).le.trans (card_filter_le _ _)

/-- The family obtained by tracing every edge onto `Fin m`. -/
def trace (F : Finset (Finset (Fin n))) (hmn : m ≤ n) : Finset (Finset (Fin m)) :=
  F.image (traceEdge hmn)

theorem mem_trace {F : Finset (Finset (Fin n))} {hmn : m ≤ n} {t : Finset (Fin m)} :
    t ∈ trace F hmn ↔ ∃ e ∈ F, traceEdge hmn e = t := mem_image

/-- The smaller-vertex-type and ambient-vertex-type prefix traces agree under the inclusion. -/
theorem map_trace (F : Finset (Finset (Fin n))) (hmn : m ≤ n) :
    (trace F hmn).map (mapEmbedding (Fin.castLEEmb hmn)).toEmbedding = tracePrefix F m := by
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    obtain ⟨e, he, rfl⟩ := mem_trace.mp hb
    exact mem_image.mpr ⟨e, he, (map_traceEdge hmn e).symm⟩
  · intro ha
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    exact mem_map.mpr ⟨traceEdge hmn e, mem_image_of_mem _ he, map_traceEdge hmn e⟩

/-- The subfamily of all edges of cardinality `d`. -/
def layer (A : Finset (Finset α)) (d : ℕ) : Finset (Finset α) := A.slice d

@[simp] theorem mem_layer {A : Finset (Finset α)} {t : Finset α} :
    t ∈ layer A d ↔ t ∈ A ∧ t.card = d := mem_slice

theorem layer_subset (A : Finset (Finset α)) (d : ℕ) : layer A d ⊆ A := slice_subset

theorem layer_sized (A : Finset (Finset α)) (d : ℕ) :
    (layer A d : Set (Finset α)).Sized d := sized_slice

private theorem matching_mono {A B : Finset (Finset α)} (hAB : A ⊆ B) :
    HasMatching A k → HasMatching B k :=
  fun ⟨M, hM, hc, hd⟩ ↦ ⟨M, hM.trans hAB, hc, hd⟩

/-- A layer inherits any forbidden matching from its parent family. -/
theorem not_hasMatching_layer {A : Finset (Finset α)} (hM : ¬ HasMatching A k) (d : ℕ) :
    ¬ HasMatching (layer A d) k := fun h ↦ hM (matching_mono (layer_subset A d) h)

private theorem matching_map {F : Finset (Finset α)} (f : α ↪ β) (hm : HasMatching F k) :
    HasMatching (F.map (mapEmbedding f).toEmbedding) k := by
  obtain ⟨M, hM, hc, hd⟩ := hm
  refine ⟨M.map (mapEmbedding f).toEmbedding, map_subset_map.mpr hM, by simpa using hc, ?_⟩
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
  exact (disjoint_map f).mpr (hd hx hy (fun h ↦ hab (congrArg _ h)))

/-- A matching of small-vertex-type traces embeds into the ambient prefix traces. -/
theorem matching_tracePrefix_of_trace {F : Finset (Finset (Fin n))} (hmn : m ≤ n)
    (hm : HasMatching (trace F hmn) k) : HasMatching (tracePrefix F m) k := by
  rw [← map_trace F hmn]
  exact matching_map (Fin.castLEEmb hmn) hm

/-- Tracing a shifted `r`-uniform family on `r*k-1` vertices preserves exclusion of a `k`-matching. -/
theorem not_hasMatching_trace {F : Finset (Finset (Fin n))} (hmn : r * k - 1 ≤ n)
    (hF : LeftShifted F) (hu : (F : Set (Finset (Fin n))).Sized r) (hM : ¬ HasMatching F k) :
    ¬ HasMatching (trace F hmn) k := by
  intro hm
  apply hM
  have hp := matching_tracePrefix_of_trace hmn hm
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · apply matching_mono (B := F) ?_ hp
    intro a ha
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    obtain rfl := card_eq_zero.mp (hu he)
    simpa using he
  · exact Shifts.matching_of_trace hr hF hu hp

/-- In particular every layer of the `r*k-1` trace is `k`-matching-free. -/
theorem not_hasMatching_layer_trace {F : Finset (Finset (Fin n))} (hmn : r * k - 1 ≤ n)
    (hF : LeftShifted F) (hu : (F : Set (Finset (Fin n))).Sized r) (hM : ¬ HasMatching F k)
    (d : ℕ) : ¬ HasMatching (layer (trace F hmn) d) k :=
  not_hasMatching_layer (not_hasMatching_trace hmn hF hu hM) d

/-- An edge of size less than `r` in the trace can be extended by *any* missing prefix
vertex: shift some vertex of a representative outside the prefix to that vertex. -/
theorem insert_mem_trace {F : Finset (Finset (Fin n))} (hmn : m ≤ n) (hF : LeftShifted F)
    (hu : (F : Set (Finset (Fin n))).Sized r) {s : Finset (Fin m)} (hs : s ∈ trace F hmn)
    (hsr : s.card < r) {i : Fin m} (hi : i ∉ s) : insert i s ∈ trace F hmn := by
  obtain ⟨e, he, rfl⟩ := mem_trace.mp hs
  have hc : (e.filter (fun x ↦ x.val < m)).card < e.card := by
    rw [← card_traceEdge hmn, hu he]
    exact hsr
  obtain ⟨j, hj, hout⟩ := exists_mem_notMem_of_card_lt_card hc
  have hjm : m ≤ j.val := Nat.le_of_not_gt (fun h ↦ hout (mem_filter.mpr ⟨hj, h⟩))
  have hlt (x : Fin m) : x.castLE hmn < j := x.isLt.trans_le hjm
  have hi' : i.castLE hmn ∉ e := fun h ↦ hi (mem_traceEdge.mpr h)
  have he' : (e ⊔ {i.castLE hmn}) \ {j} ∈ F :=
    UV.sup_sdiff_mem_of_mem_compression (by rwa [(hF _ _ (hlt i)).eq])
      (by simpa using hj) (by simpa using hi')
  refine mem_trace.mpr ⟨_, he', ?_⟩
  ext x
  simp [sup_eq_union, (hlt x).ne]

/-- Below rank `r`, the upper shadow of each trace layer lies in the next trace layer. -/
theorem upShadow_layer_subset {F : Finset (Finset (Fin n))} (hmn : m ≤ n) (hF : LeftShifted F)
    (hu : (F : Set (Finset (Fin n))).Sized r) (hd : d < r) :
    ∂⁺ (layer (trace F hmn) d) ⊆ layer (trace F hmn) (d + 1) := by
  intro t ht
  obtain ⟨s, hs, i, hi, rfl⟩ := mem_upShadow_iff.mp ht
  obtain ⟨hs', hc⟩ := mem_layer.mp hs
  exact mem_layer.mpr ⟨insert_mem_trace hmn hF hu hs' (hc.le.trans_lt hd) hi,
    by rw [card_insert_of_notMem hi, hc]⟩

/-- In a fixed trace fiber an edge is determined by its part outside the prefix.
This part has `r - t.card` vertices, all chosen from the `n - m` outside vertices. -/
theorem card_fiber_le {F : Finset (Finset (Fin n))} (hmn : m ≤ n)
    (hu : (F : Set (Finset (Fin n))).Sized r) (t : Finset (Fin m)) :
    (F.filter (fun e ↦ traceEdge hmn e = t)).card ≤ (n - m).choose (r - t.card) := by
  let outside (e : Finset (Fin n)) := e.filter (fun x ↦ ¬ x.val < m)
  have recover (e : Finset (Fin n)) :
      (traceEdge hmn e).map (Fin.castLEEmb hmn) ∪ outside e = e := by
    rw [map_traceEdge]
    exact filter_union_filter_not_eq _ _
  have hcard (e : Finset (Fin n)) : (outside e).card = e.card - (traceEdge hmn e).card := by
    apply Nat.eq_sub_of_add_eq
    rw [Nat.add_comm, card_traceEdge]
    exact card_filter_add_card_filter_not _
  calc
    _ ≤ ((outside univ).powersetCard (r - t.card)).card := by
      apply card_le_card_of_injOn outside
      · intro e he
        obtain ⟨heF, het⟩ := mem_filter.mp he
        exact mem_powersetCard.mpr ⟨filter_subset_filter _ (subset_univ e),
          by rw [hcard, hu heF, het]⟩
      · intro e he f hf hout
        rw [← recover e, ← recover f, (mem_filter.mp he).2, (mem_filter.mp hf).2, hout]
    _ = _ := by rw [card_powersetCard, hcard]; simp [traceEdge]

/-- Sum the fiber bound, grouping traces according to cardinality.
This estimate only uses uniformity; neither a shifting nor a matching hypothesis is needed. -/
theorem card_le_sum_layers {F : Finset (Finset (Fin n))} (hmn : m ≤ n)
    (hu : (F : Set (Finset (Fin n))).Sized r) :
    F.card ≤ ∑ d ∈ range (r + 1), (layer (trace F hmn) d).card * (n - m).choose (r - d) := by
  let w (d : ℕ) := (n - m).choose (r - d)
  have hmaps : ∀ t ∈ trace F hmn, t.card ∈ range (r + 1) := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := mem_trace.mp ht
    exact mem_range.mpr (Nat.lt_succ_of_le ((card_traceEdge_le hmn e).trans (hu he).le))
  calc
    F.card = ∑ t ∈ trace F hmn, (F.filter (fun e ↦ traceEdge hmn e = t)).card :=
      card_eq_sum_card_image _ _
    _ ≤ ∑ t ∈ trace F hmn, w t.card := sum_le_sum fun t _ ↦ card_fiber_le hmn hu t
    _ = ∑ d ∈ range (r + 1), ∑ _t ∈ layer (trace F hmn) d, w d :=
      (sum_fiberwise_of_maps_to' hmaps w).symm
    _ = _ := by simp [w]

end Erdos1020.Trace
