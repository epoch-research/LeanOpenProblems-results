import Submission.PathsGreedy184

/-! # A linear partition into simple paths

The multiset construction from `PathsGreedy184` may leave some singleton
vertex lists. Discard them: they have no edges. Reading the other routes in
any order gives an ordinary list of nontrivial paths with disjoint edge sets.
-/

namespace EG184

universe u
variable {V : Type u}

namespace PathPartition

private theorem mem_edgeListSet_iff {e : Sym2 V} {p : List V} :
    e ∈ edgeListSet p ↔ e ∈ segments p := by simp [edgeListSet, segments]

private theorem length_of_segment {e : Sym2 V} {p : List V} (h : e ∈ segments p) :
    2 ≤ p.length := by
  cases p with
  | nil => simp [segments, lineEdges] at h
  | cons x t => cases t with
    | nil => simp at h
    | cons y t => simp

private theorem disjoint_of_nodup (l : List (Route V)) (h : (edges (l : Multiset (Route V))).Nodup) :
    l.Pairwise (fun p q => Disjoint (edgeListSet (vertices p)) (edgeListSet (vertices q))) := by
  classical
  induction l with
  | nil => simp
  | cons p l ih =>
    change (edges (p ::ₘ (l : Multiset (Route V)))).Nodup at h
    rw [edges_cons, Multiset.nodup_add] at h
    refine List.pairwise_cons.mpr ⟨?_, ih h.2.1⟩
    intro q hq
    exact Finset.disjoint_left.mpr fun e ep eq => Multiset.disjoint_left.mp h.2.2
      (mem_edgeListSet_iff.mp ep) (Multiset.mem_bind.mpr ⟨q, hq, mem_edgeListSet_iff.mp eq⟩)

private theorem used_paths_mem {P : List (List V)} {e : Sym2 V} :
    e ∈ used (P.map edgeListSet) ↔ ∃ p ∈ P, e ∈ segments p := by
  simp [used, mem_edgeListSet_iff]

end PathPartition

open PathPartition in
/-- Explicit bound with constant two, including finite graphs with isolated
vertices and the empty graph. -/
theorem linear_paths_two (U : Finset V) (E : Finset (Sym2 V)) (h : On E U) :
    ∃ P : List (List V), (∀ p ∈ P, p.Nodup ∧ 2 ≤ p.length ∧ ∀ x ∈ p, x ∈ U) ∧
      (P.map edgeListSet).Pairwise Disjoint ∧ used (P.map edgeListSet) = E ∧
      P.length ≤ 2 * U.card := by
  classical
  obtain ⟨D, hg, he, hc⟩ := route_partition U E h
  let L := D.toList.filter fun p => 2 ≤ (vertices p).length
  have memL {p} : p ∈ L ↔ p ∈ D ∧ 2 ≤ (vertices p).length := by simp [L]
  refine ⟨L.map vertices, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hq, hn⟩ := memL.mp hq
    exact ⟨(hg _ hq).1, hn, (hg _ hq).2⟩
  · apply List.pairwise_map.mpr; apply List.pairwise_map.mpr
    exact (disjoint_of_nodup D.toList (by rw [Multiset.coe_toList, he]; exact E.nodup)).filter _
  · ext e
    rw [used_paths_mem]; change _ ↔ e ∈ E.val; rw [← he]
    constructor
    · rintro ⟨p, hp, ep⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact Multiset.mem_bind.mpr ⟨q, (memL.mp hq).1, ep⟩
    · intro hm
      obtain ⟨q, hq, eq⟩ := Multiset.mem_bind.mp hm
      exact ⟨_, List.mem_map.mpr ⟨q, memL.mpr ⟨hq, length_of_segment eq⟩, rfl⟩, eq⟩
  · rw [List.length_map]; exact (List.length_filter_le ..).trans ((Multiset.length_toList D) ▸ hc)

/-- A uniform linear partition into edge-disjoint nontrivial simple paths. -/
theorem linear_paths : ∃ K : ℕ, ∀ {V : Type u} (U : Finset V) (E : Finset (Sym2 V)),
    On E U → ∃ P : List (List V),
      (∀ p ∈ P, p.Nodup ∧ 2 ≤ p.length ∧ ∀ x ∈ p, x ∈ U) ∧
      (P.map edgeListSet).Pairwise Disjoint ∧ used (P.map edgeListSet) = E ∧
      P.length ≤ K * U.card := ⟨2, fun U E h => linear_paths_two U E h⟩

end EG184
