import Submission.FoldContract

/-! # Joining the visits of a circle

A block is traversed from its tip to its base. Consecutive blocks are joined by
**one new edge**, also at the wraparound. None of the blocks has to spend an edge.
-/
namespace EG184.FoldLift

open Finset

variable {V : Type*}

/-- Join a nonempty row of strands in its given order. -/
def chain : {n : ℕ} → (Fin (n+1) → Strand V) → Strand V
  | 0, a => a 0
  | n+1, a => (a 0).join (chain (n := n) fun j => a j.succ)

@[simp] theorem tip_chain {n : ℕ} (a : Fin (n+1) → Strand V) :
    (chain a).tip = (a 0).tip := by cases n <;> simp [chain]

@[simp] theorem base_chain {n : ℕ} (a : Fin (n+1) → Strand V) :
    (chain a).base = (a (Fin.last n)).base := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chain, ih, Fin.succ_last]

theorem vertices_chain {n : ℕ} (a : Fin (n+1) → Strand V) :
    (chain a).vertices = (List.ofFn fun j => (a j).vertices).flatten := by
  induction n with
  | zero => simp [chain, List.ofFn_succ]
  | succ n ih => rw [List.ofFn_succ]; simp only [chain, Strand.vertices_join, ih, List.flatten_cons]

theorem nodup_chain {n : ℕ} (a : Fin (n+1) → Strand V)
    (hs : ∀ j, (a j).vertices.Nodup)
    (hd : Pairwise fun i j => (a i).vertices.Disjoint (a j).vertices) :
    (chain a).vertices.Nodup := by
  rw [vertices_chain, List.nodup_flatten, List.pairwise_ofFn]
  exact ⟨fun l hl => (List.mem_ofFn.mp hl).elim fun j hj => hj ▸ hs j,
    fun i j hij => hd (ne_of_lt hij)⟩

theorem length_chain {n : ℕ} (a : Fin (n+1) → Strand V) :
    n+1 ≤ (chain a).vertices.length := by
  induction n with
  | zero => simp [chain, Strand.length_vertices]
  | succ n ih =>
    simp only [chain, Strand.vertices_join, List.length_append]
    have ht := ih fun j => a j.succ
    have h0 := (a 0).length_vertices
    omega

private theorem edges_chain {n : ℕ} (a : Fin (n+1) → Strand V) :
    (chain a).edges = (∑ j : Fin n, {s((a j.castSucc).base, (a j.succ).tip)}) +
      ∑ j, (a j).edges := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain, Strand.edges_join, tip_chain, ih, ← Multiset.singleton_add,
      Fin.sum_univ_succ (fun j : Fin (n+1) => {_}), Fin.sum_univ_succ (fun j => (a j).edges)]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc]
    ac_rfl

/-- Full edge ledger, including the last-to-first edge. The first sum is the
physical payload, the second the internal edges of the blocks. -/
theorem circuit_chain {n : ℕ} (a : Fin (n+1) → Strand V) :
    (chain a).circuit = (∑ j, {s((a j).base, (a (finRotate _ j)).tip)}) +
      ∑ j, (a j).edges := by
  have hrot (j : Fin n) : finRotate (n+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
  rw [Strand.circuit, base_chain, tip_chain, edges_chain, ← Multiset.singleton_add,
    Fin.sum_univ_castSucc (fun j => {s((a j).base, (a (finRotate _ j)).tip)})]
  simp only [hrot, finRotate_last]
  ac_rfl

/-- Every strand is the row of its point blocks. This fixes a cyclic indexing of
an arbitrary supplied child circuit, with no choice of a graph traversal. -/
theorem exists_row (p : Strand V) :
    ∃ n, ∃ a : Fin (n+1) → V, p = chain fun i => .point (a i) := by
  induction p with
  | point x => exact ⟨0, fun _ => x, rfl⟩
  | cons x p ih =>
    obtain ⟨n, a, rfl⟩ := ih
    exact ⟨n+1, Fin.cons x a, by simp [chain, Strand.join]⟩

@[simp] theorem vertices_point_row {n : ℕ} (a : Fin (n+1) → V) :
    (chain fun i => Strand.point (a i)).vertices = List.ofFn a := by
  induction n with
  | zero => simp [chain, List.ofFn_succ]
  | succ n ih => rw [List.ofFn_succ]; simp only [chain, Strand.join, Strand.vertices, ih]

@[simp] theorem circuit_point_row {n : ℕ} (a : Fin (n+1) → V) :
    (chain fun i => Strand.point (a i)).circuit = ∑ j, {s(a j, a (finRotate _ j))} := by
  simp only [circuit_chain, Strand.base, Strand.tip_point, Strand.edges, sum_const_zero, add_zero]

end EG184.FoldLift
