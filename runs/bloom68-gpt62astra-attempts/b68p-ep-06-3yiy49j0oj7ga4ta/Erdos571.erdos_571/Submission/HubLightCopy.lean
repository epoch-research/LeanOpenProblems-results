import Submission.HubBasic
import Submission.PowerGraph

/-! Pull a placed diagram back along an ordinary copy of a connected core.
The alignment is derived from connectedness, not assumed of the copy. -/
namespace Hub.Light
open SimpleGraph Function Finset
variable {I E J K V : Type} {G : SimpleGraph V} {m : ℕ}

private def turnIndex {n : ℕ} (rev : Bool) (i : Fin n) := if rev then i.rev else i

private theorem turn_inj {n : ℕ} (rev : Bool) : Injective (turnIndex (n := n) rev) := by
  cases rev
  · exact injective_id
  · exact Fin.rev_injective

private theorem turn_mid (rev : Bool) (i : Fin m) :
    turnIndex rev i.succ.castSucc = (turnIndex rev i).succ.castSucc := by
  cases rev
  · rfl
  · change (i.succ.castSucc).rev = i.rev.succ.castSucc
    rw [Fin.rev_castSucc, Fin.rev_succ]
    rfl

private theorem turn_walk {j : ℕ} {p : Seq V j} (hp : IsWalk G p) (rev : Bool) :
    IsWalk G (fun i => p (turnIndex rev i)) := by
  intro i
  cases rev
  · exact hp i
  · change G.Adj (p i.castSucc.rev) (p i.succ.rev)
    rw [Fin.rev_castSucc, Fin.rev_succ]
    exact (hp i.rev).symm

/-- An ordinary copy lifts in either orientation: if the two classes are
exchanged, exchange the hubs and reverse all the representative links. -/
theorem placement_of_copy {D : Diagram I E} {B : Diagram J K} (hc : D.graph.Connected)
    (R : Placement G B m) (f : D.graph.Copy B.graph) : Nonempty (Placement G D m) := by
  classical
  obtain ⟨rev, hs⟩ := PowerAlgebra.exists_global_flip_of_hom hc D.coloring B.coloring f.toHom
  change ∀ i, B.side (f i) = (D.side i ^^ rev) at hs
  have rows (e : E) : ∃ k, f (D.left e) = (if rev then B.right k else B.left k) ∧
      f (D.right e) = (if rev then B.left k else B.right k) := by
    have adj : D.graph.Adj (D.left e) (D.right e) := ⟨e,Or.inl ⟨rfl,rfl⟩⟩
    have side := hs (D.left e)
    rw [D.left_side, Bool.false_xor] at side
    have hadj : B.graph.Adj (f (D.left e)) (f (D.right e)) := f.toHom.map_adj adj
    obtain ⟨k,⟨hl,hr⟩ | ⟨hl,hr⟩⟩ := hadj
    · rw [hl,B.left_side] at side
      subst rev; exact ⟨k,hl,hr⟩
    · rw [hl,B.right_side] at side
      subst rev; exact ⟨k,hl,hr⟩
  choose row hl hr using rows
  have ri : Injective row := by
    intro e e' he
    apply D.simple
    refine Prod.ext (f.injective ?_) (f.injective ?_)
    · change f (D.left e) = f (D.left e'); rw [hl e,hl e',he]
    · change f (D.right e) = f (D.right e'); rw [hr e,hr e',he]
  let put : Bool ⊕ I ⊕ (E × Fin m) → Bool ⊕ J ⊕ (K × Fin m) :=
    Sum.map (fun b => b ^^ rev) (Sum.map (f : I → J) (Prod.map row (turnIndex rev)))
  have bi : Injective (fun b => b ^^ rev) := by
    intro a b h; cases rev <;> simpa using h
  have pi : Injective put := bi.sumMap (f.injective.sumMap (ri.prodMap (turn_inj rev)))
  let hub b := R.hub (b ^^ rev)
  let branch i := R.branch (f i)
  let route (e : E) : Seq V (m+1) := fun i => R.route (row e) (turnIndex rev i)
  refine ⟨⟨hub,branch,route,?_,?_,?_,?_,?_⟩⟩
  · have eqv : Sum.elim hub (Sum.elim branch (fun z : E × Fin m => mid (route z.1) z.2)) =
        (Sum.elim R.hub (Sum.elim R.branch (fun z : K × Fin m => mid (R.route z.1) z.2))) ∘ put := by
      funext z
      rcases z with b | (i | ⟨e,j⟩)
      · rfl
      · rfl
      · exact congrArg (R.route (row e)) (turn_mid rev j)
    rw [eqv]; exact R.inj.comp pi
  · intro e; change R.route (row e) (turnIndex rev 0) = R.branch (f (D.left e))
    rw [hl]; cases rev <;> simp [turnIndex,R.start_eq,R.end_eq]
  · intro e; change R.route (row e) (turnIndex rev (Fin.last _)) = R.branch (f (D.right e))
    rw [hr]; cases rev <;> simp [turnIndex,R.start_eq,R.end_eq]
  · exact fun e => turn_walk (R.walk (row e)) rev
  · intro i; change G.Adj (R.hub (D.side i ^^ rev)) (R.branch (f i))
    rw [← hs]; exact R.spoke _

/-- Rows inject into *undirected* edges: the swapped-pair collision is ruled
out by the two side labels. Thus a placed shadow obeys the ordinary extremal bound. -/
theorem rows_le_extremalNumber [Fintype J] [Fintype K] {D : Diagram I E} {B : Diagram J K}
    (hc : D.graph.Connected) (R : Placement G B m) (avoid : ¬ Nonempty (Placement G D m)) :
    Fintype.card K ≤ extremalNumber (Fintype.card J) D.graph := by
  classical
  have hf : D.graph.Free B.graph := fun ⟨f⟩ => avoid (placement_of_copy hc R f)
  apply le_trans _ (card_edgeFinset_le_extremalNumber hf)
  let edge (k : K) := s(B.left k, B.right k)
  have hit : Set.MapsTo edge (↑(univ : Finset K)) (B.graph.edgeFinset : Set _) := by
    intro k _
    apply B.graph.mem_edgeFinset.mpr
    exact ⟨k,Or.inl ⟨rfl,rfl⟩⟩
  have hi : Injective edge := by
    intro k l he
    rcases Sym2.eq_iff.mp he with h | h
    · exact B.simple (Prod.ext h.1 h.2)
    · have bad := congrArg B.side h.1
      simp [B.left_side,B.right_side] at bad
  simpa only [card_univ] using card_le_card_of_injOn edge hit hi.injOn

end Hub.Light
