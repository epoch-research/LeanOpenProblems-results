import Submission.StepModel

/-! # The rooted tile obtained by one subdivision step -/
namespace E571.Tile
open SimpleGraph

namespace StepModel
variable (T : Tile) (l : ℕ)

private theorem node_of_back {endpoint : T.E → T.R ⊕ T.U} {x : Vertex T l} {u : T.U}
    (h : back T l endpoint x = some (.inr u)) : ∃ n : Node T l, x = .inr n := by
  rcases x with (r | c) | n
  · cases h
  · cases h
  · exact ⟨n, rfl⟩

/-- If an old endpoint was a nonroot, the corresponding end of every step
is a nonroot (it is either that endpoint itself or a private interior). -/
private theorem ends_touch (d : Edge T l) :
    ∃ n : Node T l, (ends T l d).1 = .inr n ∨ (ends T l d).2 = .inr n := by
  rcases d with u | ⟨e,i⟩
  · exact ⟨.inl u, Or.inr rfl⟩
  · obtain ⟨u,hu | hu⟩ := T.touches e
    · obtain ⟨n,hn⟩ := node_of_back T l ((back_first T l e i).trans (congrArg some hu))
      exact ⟨n, Or.inl hn⟩
    · obtain ⟨n,hn⟩ := node_of_back T l ((back_second T l e i).trans (congrArg some hu))
      exact ⟨n, Or.inr hn⟩

theorem touches (d : Edge T l) :
    ∃ n : Node T l, (net T l).src d = .inr n ∨ (net T l).dst d = .inr n := by
  obtain ⟨n,hn⟩ := ends_touch T l d
  refine ⟨n, ?_⟩
  rcases Sym2.eq_iff.mp (net_pair T l d) with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb]
  · exact hn
  · exact hn.symm

theorem ends_adj (d : Edge T l) : (net T l).graph.Adj (ends T l d).1 (ends T l d).2 :=
  ⟨d, net_pair T l d⟩

private theorem route_reach (e : T.E) (i : Fin (l+2)) :
    (net T l).graph.Reachable (oldV T l (T.net.src e)) (route T l e i) := by
  induction i using Fin.induction with
  | zero => exact .rfl
  | succ i ih => exact ih.trans (ends_adj T l (.inr (e,i))).reachable

private theorem lift_adj {v w : T.R ⊕ T.U} (h : T.net.graph.Adj v w) :
    (net T l).graph.Reachable (oldV T l v) (oldV T l w) := by
  obtain ⟨e,he⟩ := h
  have hr := route_reach T l e (Fin.last (l+1))
  rw [route_last] at hr
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hr
  · exact hr.symm

private theorem lift_conn (v w : T.R ⊕ T.U) : (net T l).graph.Reachable (oldV T l v) (oldV T l w) := by
  obtain ⟨walk⟩ := T.conn v w
  induction walk with
  | nil => exact .rfl
  | cons h _ ih => exact (lift_adj T l h).trans ih

private theorem reach_from_old (x : Vertex T l) :
    ∃ v : T.R ⊕ T.U, (net T l).graph.Reachable (oldV T l v) x := by
  rcases x with (r | c) | (u | ⟨e,j⟩)
  · exact ⟨.inl r, .rfl⟩
  · obtain ⟨u,hu⟩ := c.property
    obtain rfl : shade T u = c := Subtype.ext hu
    exact ⟨.inr u, (ends_adj T l (.inl u)).symm.reachable⟩
  · exact ⟨.inr u, .rfl⟩
  · exact ⟨T.net.src e, by simpa only [route_mid, mid] using route_reach T l e j.castSucc.succ⟩

theorem conn : (net T l).graph.Preconnected := by
  intro x y
  obtain ⟨v,hv⟩ := reach_from_old T l x
  obtain ⟨w,hw⟩ := reach_from_old T l y
  exact hv.symm.trans ((lift_conn T l v w).trans hw)

end StepModel

/-- Subdivide every edge with `l` private nonroots, and attach every old
nonroot to the new root indexed by its old color. -/
noncomputable def step (T : Tile) (l : ℕ) : Tile := by
  classical
  exact {
    R := StepModel.Root T
    U := StepModel.Node T l
    E := StepModel.Edge T l
    net := StepModel.net T l
    touches := StepModel.touches T l
    conn := StepModel.conn T l }

@[simp] theorem step_nodes (T : Tile) (l : ℕ) :
    Fintype.card (T.step l).U = Fintype.card T.U + l * Fintype.card T.E := by
  change Fintype.card (T.U ⊕ (T.E × Fin l)) = _
  simp [Nat.mul_comm]

@[simp] theorem step_edges (T : Tile) (l : ℕ) :
    Fintype.card (T.step l).E = (l+1) * Fintype.card T.E + Fintype.card T.U := by
  change Fintype.card (T.U ⊕ (T.E × Fin (l+1))) = _
  simp [Nat.mul_comm, Nat.add_comm]

end E571.Tile
