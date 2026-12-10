import Submission.BatchesSplit
import Submission.BatchesRows
import Submission.BatchesChunk

/-! # Logarithmic-width path batches from the bipartite `Part` bound

`exists_path_batches` is conditional only on `BipartiteSolver V`. For `N`
vertices it gives at most `20*N` nonempty batches of width at most
`Nat.clog 2 (2*N)`. Paths are vertex lists; flattening all their `links`
gives a permutation of `E.toList`.

We use a binary tree of balanced vertex splits in place of a block-pair
coloring. At each split the crossing edges form a bipartite graph, and its
paths are placed in singleton rows. The *internal* rows of the two children
can be aligned since their supports are disjoint. Before imposing any width
constraint, the row counts along a branch form a geometric sum, while the
total number of paths is charged once per vertex per level. Cutting these
rows into logarithmic-size subrows then costs only linearly many batches.

`part_bit_bound` (from `BatchesSplit`) is the corresponding general-graph
`Part E (2 * U.card * (U.card.log2 + 1))` bound.
-/

namespace EG.Batches

variable {V : Type*} {U : Finset V} {E : ES V}

/-- Unbounded-width layout for an at-most-`2^k` vertex subproblem. Row count
costs a geometric sum; path count costs one `4 * U.card` per level. -/
theorem layout_of_capacity [DecidableEq V] (solve : BipartiteSolver V) {k : ℕ} (hG : Good U E)
    (hcap : U.card ≤ 2^k) : ∃ rs : List (List (List V)), Layout U E rs ∧
      rs.length ≤ 8 * 2^k ∧ rs.flatten.length ≤ 4 * U.card * k := by
  induction k generalizing U E with
  | zero =>
    have hE := edges_empty_of_card_le_one hG (by simpa using hcap)
    exact ⟨[], ⟨by simp, by simp [hE]⟩, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨s⟩ := exists_bisection hG (m := 2^k) (by simpa [pow_succ, Nat.mul_comm] using hcap)
    obtain ⟨ls, hl, hlr, hlp⟩ := ih s.good_left s.left_le
    obtain ⟨rs, hr, hrr, hrp⟩ := ih s.good_right s.right_le
    obtain ⟨ps, hc, hp, he⟩ := paths_of_part s.good_cross (solve U s.cross s.good_cross s.cuts_cross)
    refine ⟨(ps.map fun p => [p]) ++ alignRows ls rs, ?_, ?_, ?_⟩
    · rw [← s.edges_eq]
      exact (singleton_layout hp he).append
        (hl.align hr s.left_sub s.right_sub s.disjoint s.disjoint_internal) s.disjoint_cross
    · rw [List.length_append, List.length_map, length_alignRows, pow_succ]
      rw [pow_succ] at hcap
      omega
    · rw [List.flatten_append, flatten_singleton_rows, List.length_append,
        (flatten_alignRows ls rs).length_eq, List.length_append, Nat.mul_succ]
      have hsum : 4*s.left.card*k + 4*s.right.card*k = 4*U.card*k := by
        rw [← Nat.add_mul, ← Nat.mul_add, s.card_sum]
      omega

/-- The qualitative certificate returned to the consumer. Both batches and
paths are plain lists. `vertex_disjoint` concerns vertices *within a batch*;
`edges` concerns edge occurrences *across the entire decomposition*. -/
structure IsPathBatching (U : Finset V) (E : ES V) (bs : List (List (List V))) : Prop where
  nonempty : ∀ b ∈ bs, b ≠ []
  paths : ∀ b ∈ bs, ∀ p ∈ b, PathOn U p
  vertex_disjoint : ∀ b ∈ bs, b.Pairwise List.Disjoint
  edges : (bs.flatMap fun b => b.flatMap links).Perm E.toList

variable {bs : List (List (List V))}

/-- Every vertex occurrence in a given batch is distinct. -/
theorem IsPathBatching.nodup_vertices (h : IsPathBatching U E bs) {b : List (List V)}
    (hb : b ∈ bs) : b.flatten.Nodup :=
  List.nodup_flatten.mpr ⟨fun p hp => (h.paths b hb p hp).nodup, h.vertex_disjoint b hb⟩

/-- The edge-occurrence list is duplicate-free, not merely equal as a finset. -/
theorem IsPathBatching.nodup_edges (h : IsPathBatching U E bs) :
    (bs.flatMap fun b => b.flatMap links).Nodup := h.edges.nodup_iff.mpr E.nodup_toList

theorem IsPathBatching.edge_mem (h : IsPathBatching U E bs) {b : List (List V)} {p : List V}
    {e : Sym2 V} (hb : b ∈ bs) (hp : p ∈ b) (he : e ∈ links p) : e ∈ E :=
  Finset.mem_toList.mp (h.edges.subset (List.mem_flatMap.mpr
    ⟨b, hb, List.mem_flatMap.mpr ⟨p, hp, he⟩⟩))

variable [DecidableEq V]

/-- Path-batch lemma. The constant `20` is absolute and the width bound uses
integer ceiling log base two. This includes the empty graph on zero vertices. -/
theorem exists_path_batches (solve : BipartiteSolver V) (U : Finset V) (E : ES V) {N : ℕ}
    (hG : Good U E) (hN : U.card = N) :
    ∃ bs : List (List (List V)), IsPathBatching U E bs ∧ bs.length ≤ 20*N ∧
      (∀ b ∈ bs, b.length ≤ Nat.clog 2 (2*N)) ∧ bs.flatten.length ≤ 4*N*Nat.clog 2 (2*N) := by
  subst N
  by_cases hn : U.card = 0
  · have hE := edges_empty_of_card_le_one hG (by omega)
    exact ⟨[], ⟨by simp, by simp, by simp, by simp [hE]⟩, by simp, by simp, by simp⟩
  let k := U.card.log2 + 1
  have hk : 0 < k := Nat.zero_lt_succ _
  have hbase := Nat.log2_self_le hn
  have hpow : 2^k ≤ 2*U.card := by dsimp [k]; rw [pow_succ]; omega
  have hclog : k ≤ Nat.clog 2 (2*U.card) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (lt_of_le_of_lt hbase (by omega))
  obtain ⟨rs, hr, hrc, hpc⟩ := layout_of_capacity solve (k := k) hG (Nat.le_of_lt Nat.lt_log2_self)
  obtain ⟨cs, hf, hh, hc⟩ := chunk_rows k hk rs
  have hrow (b) (hb : b ∈ cs) : RowOn U b := by
    obtain ⟨r, hm, hs⟩ := (hh b hb).2.2
    exact (hr.rows r hm).sublist hs
  refine ⟨cs, ⟨fun b hb => (hh b hb).1, fun b hb => (hrow b hb).paths,
    fun b hb => (hrow b hb).disjoint, ?_⟩, ?_, fun b hb => (hh b hb).2.1.trans hclog, ?_⟩
  · have he : (cs.flatten.flatMap links).Perm E.toList := by rw [hf]; exact hr.edges
    simpa only [List.flatten_eq_flatMap, List.flatMap_assoc, id_eq] using he
  · apply Nat.le_of_mul_le_mul_right _ hk
    have hrows : rs.length ≤ 16 * U.card := by omega
    calc cs.length*k ≤ rs.flatten.length + rs.length*k := hc
      _ ≤ 4*U.card*k + 16*U.card*k := Nat.add_le_add hpc (Nat.mul_le_mul_right k hrows)
      _ = 20*U.card*k := by ring
  · rw [hf]; exact hpc.trans (Nat.mul_le_mul_left _ hclog)

/-- Ambient-size version: enlarging the ambient `n` only relaxes the width;
the batch count is still charged to the actual vertex count of this graph. -/
theorem exists_path_batches_of_le (solve : BipartiteSolver V) (U : Finset V) (E : ES V) {n : ℕ}
    (hG : Good U E) (hn : U.card ≤ n) :
    ∃ bs : List (List (List V)), IsPathBatching U E bs ∧ bs.length ≤ 20*U.card ∧
      (∀ b ∈ bs, b.length ≤ Nat.clog 2 (2*n)) ∧ bs.flatten.length ≤ 4*U.card*Nat.clog 2 (2*n) := by
  obtain ⟨cs, h, hc, hw, hp⟩ := exists_path_batches solve U E hG rfl
  have hlog := Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 hn)
  exact ⟨cs, h, hc, fun b hb => (hw b hb).trans hlog, hp.trans (Nat.mul_le_mul_left _ hlog)⟩

end EG.Batches
