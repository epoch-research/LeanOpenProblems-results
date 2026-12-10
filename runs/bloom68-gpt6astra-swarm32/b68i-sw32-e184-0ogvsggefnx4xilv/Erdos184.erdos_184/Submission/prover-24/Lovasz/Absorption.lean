import Submission.Lovasz.Basic

/-!
# Absorbing an edge-disjoint cycle, conditional on edge insertion

The only input concerning path rearrangement is the explicit hypothesis
`hinsert : EdgeInsertion V`.  In fact, insertion can be iterated along any
trail.  Positivity is needed away from the current root only: after inserting
an edge from `u` to `v`, every vertex except `v` still has a positive endpoint
count.  The endpoint equations telescope, so a closed trail preserves all
endpoint counts exactly.
-/

open SimpleGraph

namespace Lovasz

variable {V : Type*} [Fintype V] [instDEqV : DecidableEq V]

namespace AbsorptionAux

omit [Fintype V] instDEqV in
/-- Rebuilding a graph from a loopless finite edge set does not change that
edge set. -/
lemma edgeFinset_fromEdgeSet (S : Finset (Sym2 V))
    [Fintype (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).edgeSet]
    (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).edgeFinset = S := by
  classical
  ext e
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet,
    Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
  exact ⟨And.left, fun he => ⟨he, hS e he⟩⟩

/-- Iterated insertion along a trail.  The initial root is allowed to have
zero endpoint count; every other vertex must have positive endpoint count. -/
lemma insert_trail (hinsert : EdgeInsertion V)
    {G : SimpleGraph V} {a b : V} (w : G.Walk a b) (hw : w.IsTrail)
    {k : ℕ} {P : Fin k → PathPiece V} {S : Finset (Sym2 V)}
    (hS : ∀ e ∈ S, ¬ e.IsDiag) (hP : Covers P S)
    (hpos : ∀ x, x ≠ a → 0 < endpointCount P x)
    (hd : Disjoint S w.edges.toFinset) :
    ∃ Q : Fin k → PathPiece V,
      Covers Q (S ∪ w.edges.toFinset) ∧
      ∀ x, endpointCount Q x + (if x = b then 1 else 0) =
        endpointCount P x + (if x = a then 1 else 0) := by
  classical
  -- `EdgeInsertion` uses classical equality internally.  Normalize it here,
  -- while allowing callers to use any decidable equality in the interface.
  have hdec : instDEqV = Classical.decEq V := Subsingleton.elim _ _
  subst instDEqV
  induction w generalizing P S with
  | nil =>
      refine ⟨P, ?_, fun _ => rfl⟩
      simpa using hP
  | @cons a c b hac w ih =>
      obtain ⟨hw, hew⟩ := (SimpleGraph.Walk.isTrail_cons hac w).mp hw
      have hd' : s(a, c) ∉ S ∧ Disjoint S w.edges.toFinset := by
        simpa only [SimpleGraph.Walk.edges_cons, List.toFinset_cons,
          Finset.disjoint_insert_right] using hd
      let H : SimpleGraph V := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
      let : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
      let : Fintype H.edgeSet := H.fintypeEdgeSet
      have hH : H.edgeFinset = S := edgeFinset_fromEdgeSet S hS
      have hPH : Covers P H.edgeFinset := hH.symm ▸ hP
      have hnot : ¬ H.Adj a c := by
        intro h
        exact hd'.1 (((SimpleGraph.fromEdgeSet_adj _).mp h).1)
      have hnbr : ∀ x, H.Adj a x → 0 < endpointCount P x := by
        intro x hx
        exact hpos x (H.ne_of_adj hx).symm
      obtain ⟨R, hR, hcount⟩ :=
        hinsert k P H a c hPH hnot hac.ne hnbr (hpos c hac.ne.symm)
      have hRS : Covers R (insert s(a, c) S) := by
        simpa only [hH] using hR
      have hS' : ∀ e ∈ insert s(a, c) S, ¬ e.IsDiag := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · simpa only [Sym2.mk_isDiag_iff] using hac.ne
        · exact hS e he
      have hpos' : ∀ x, x ≠ c → 0 < endpointCount R x := by
        intro x hxc
        have hc := hcount x
        by_cases hxa : x = a
        · simp only [if_neg hxc, if_pos hxa, Nat.add_zero] at hc
          omega
        · have hp := hpos x hxa
          simp only [if_neg hxc, if_neg hxa, Nat.add_zero] at hc
          omega
      have hd'' : Disjoint (insert s(a, c) S) w.edges.toFinset := by
        rw [Finset.disjoint_insert_left]
        exact ⟨by simpa only [List.mem_toFinset] using hew, hd'.2⟩
      obtain ⟨Q, hQ, hend⟩ := ih hw hS' hRS hpos' hd''
      refine ⟨Q, ?_, fun x => (hend x).trans (hcount x)⟩
      simpa only [SimpleGraph.Walk.edges_cons, List.toFinset_cons,
        Finset.union_insert, Finset.insert_union] using hQ

end AbsorptionAux

/-- An edge-disjoint closed trail can be absorbed without changing either the
number of paths or any endpoint count, assuming `EdgeInsertion V`. -/
theorem absorb_closed_trail (hinsert : EdgeInsertion V)
    {G H : SimpleGraph V} [Fintype H.edgeSet]
    {k : ℕ} (P : Fin k → PathPiece V)
    (hP : Covers P H.edgeFinset)
    (hpos : ∀ x, 0 < endpointCount P x)
    {a : V} (w : G.Walk a a) (hw : w.IsTrail)
    (hd : Disjoint H.edgeFinset w.edges.toFinset) :
    ∃ Q : Fin k → PathPiece V,
      Covers Q (H.edgeFinset ∪ w.edges.toFinset) ∧
      ∀ x, endpointCount Q x = endpointCount P x := by
  classical
  obtain ⟨Q, hQ, hend⟩ := AbsorptionAux.insert_trail hinsert w hw
    (fun _ he => H.not_isDiag_of_mem_edgeFinset he) hP (fun x _ => hpos x) hd
  refine ⟨Q, hQ, fun x => Nat.add_right_cancel (hend x)⟩

/-- Cycle absorption with exact endpoint-count preservation.  The ambient
graph of the cycle need not be the graph currently covered by the paths. -/
theorem absorb_cycle (hinsert : EdgeInsertion V)
    {G H : SimpleGraph V} [Fintype H.edgeSet]
    {k : ℕ} (P : Fin k → PathPiece V)
    (hP : Covers P H.edgeFinset)
    (hpos : ∀ x, 0 < endpointCount P x)
    {a : V} (w : G.Walk a a) (hw : w.IsCycle)
    (hd : Disjoint H.edgeFinset w.edges.toFinset) :
    ∃ Q : Fin k → PathPiece V,
      Covers Q (H.edgeFinset ∪ w.edges.toFinset) ∧
      ∀ x, endpointCount Q x = endpointCount P x :=
  absorb_closed_trail hinsert P hP hpos w hw.isTrail hd

end Lovasz
