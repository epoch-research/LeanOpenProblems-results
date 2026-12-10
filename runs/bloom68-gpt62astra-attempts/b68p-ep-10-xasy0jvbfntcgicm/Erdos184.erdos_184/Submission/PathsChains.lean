import Submission.PathsTurns

/-! # Maximal expanding chains are simple paths

Build the prefix ending in each oriented edge by induction on its rank width.
Every vertex of that prefix is in the interval of the last edge. Thus adding
the next tip preserves vertex simplicity. Its edge set is precisely the set
of predecessors under the reflexive transitive closure of the turn relation.
-/
namespace EGSolve.PathConstruction.Rows
open SimpleGraph Function Relation
variable {V : Type*} {G : SimpleGraph V} {r : V → ℕ} (T : Rows G r)

def Inside (e : G.edgeSet) (v : V) : Prop :=
  min (r (T.tail e)) (r (T.tip e)) ≤ r v ∧ r v ≤ max (r (T.tail e)) (r (T.tip e))

private lemma expands (hr : Injective r) {j e : G.edgeSet} (h : T.Step j e) :
    (∀ v, T.Inside j v → T.Inside e v) ∧ ¬ T.Inside j (T.tip e) := by
  have hn := T.nested hr h
  simp only [Inside, ← T.follows h]
  constructor
  · intro v hv; omega
  · omega

/-- Nonempty partial path ending with edge `e` and its inductive invariants. -/
structure Prefix (e : G.edgeSet) where
  first : G.edgeSet
  start : T.IsStart first
  chain : ReflTransGen T.Step first e
  walk : G.Walk (T.tail first) (T.tip e)
  isPath : walk.IsPath
  distinct : T.tail first ≠ T.tip e
  inside : ∀ v ∈ walk.support, T.Inside e v
  edges : ∀ x : G.edgeSet, x.val ∈ walk.edgeSet ↔ ReflTransGen T.Step x e

lemma exists_prefix (hr : Injective r) (e : G.edgeSet) : Nonempty (T.Prefix e) := by
  classical
  induction e using (measure (fun f => width r (T.O.dart f))).wf.induction with
  | h e ih =>
    by_cases step : ∃ j, T.Step j e
    · obtain ⟨j,hj⟩ := step
      obtain ⟨P⟩ := ih j (T.grows hj)
      have haf : G.Adj (T.tip j) (T.tip e) := (T.follows hj).symm ▸ (T.O.dart e).adj
      obtain ⟨hin,hout⟩ := T.expands hr hj
      have hnew : T.tip e ∉ P.walk.support := fun h => hout (P.inside _ h)
      have hedge : s(T.tip j, T.tip e) = e.val := by rw [T.follows hj]; exact T.O.represents e
      refine ⟨⟨P.first,P.start,P.chain.tail hj,P.walk.concat haf,P.isPath.concat hnew haf,
        ?_,?_,?_⟩⟩
      · exact fun heq => hnew (heq ▸ P.walk.start_mem_support)
      · intro v hv
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
        rcases hv with h|rfl
        · exact hin _ (P.inside _ h)
        · exact ⟨min_le_right .., le_max_right ..⟩
      · intro x
        rw [Walk.edgeSet_concat, hedge, Set.mem_insert_iff, P.edges, ← Subtype.ext_iff]
        constructor
        · rintro (rfl | h)
          · exact .refl
          · exact h.tail hj
        · intro h
          rcases h.cases_tail with he | ⟨c,hc,hce⟩
          · exact Or.inl he.symm
          · exact Or.inr (T.left_unique hce hj ▸ hc)
    · have he : T.IsStart e := fun j hj => step ⟨j,hj⟩
      let a := (T.O.dart e).adj
      refine ⟨⟨e,he,.refl,a.toWalk,a.isPath_toWalk,(T.O.dart e).fst_ne_snd,?_,?_⟩⟩
      · intro v hv
        simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨min_le_left ..,le_max_left ..⟩
        · exact ⟨min_le_right ..,le_max_right ..⟩
      · intro x
        have heq : s(T.tail e, T.tip e) = e.val := T.O.represents e
        have mem : x.val ∈ a.toWalk.edgeSet ↔ x = e := by
          change x.val ∈ (Walk.cons a .nil).edgeSet ↔ _
          rw [Walk.edgeSet_cons, Walk.edgeSet_nil]
          change (x.val = s(T.tail e,T.tip e) ∨ x.val ∈ (∅ : Set (Sym2 V))) ↔ _
          simp only [heq, Set.mem_empty_iff_false, or_false, Subtype.ext_iff]
        rw [mem]
        constructor
        · rintro rfl; exact .refl
        · intro h
          rcases h.cases_tail with h|⟨c,_,hc⟩
          · exact h.symm
          · exact (he c hc).elim

/-- Every edge reaches a terminal edge, even though the input need not be even. -/
lemma reaches_end (N : ℕ) (hN : ∀ v, r v ≤ N) (e : G.edgeSet) :
    ∃ f, T.IsEnd f ∧ ReflTransGen T.Step e f := by
  have bound (f : G.edgeSet) : width r (T.O.dart f) ≤ N := by
    have ha := hN (T.tail f)
    have hb := hN (T.tip f)
    change Nat.dist (r (T.tail f)) (r (T.tip f)) ≤ N
    unfold Nat.dist; omega
  induction e using (measure (fun f => N - width r (T.O.dart f))).wf.induction with
  | h e ih =>
    by_cases hs : ∃ f, T.Step e f
    · obtain ⟨f,hf⟩ := hs
      obtain ⟨z,hz,hc⟩ := ih f (show N - width r (T.O.dart f) < N - width r (T.O.dart e) by
        have := T.grows hf; have := bound f; omega)
      exact ⟨z,hz,hc.head hf⟩
    · exact ⟨e,fun f hf => hs ⟨f,hf⟩,.refl⟩

/-- Two terminal edges reachable from the same edge coincide. -/
lemma end_unique {i j x : G.edgeSet} (hi : T.IsEnd i) (hj : T.IsEnd j)
    (hxi : ReflTransGen T.Step x i) (hxj : ReflTransGen T.Step x j) : i = j := by
  rcases ReflTransGen.total_of_right_unique T.right_unique hxi hxj with h|h
  · exact ((reflTransGen_iff_eq hi).mp h).symm
  · exact (reflTransGen_iff_eq hj).mp h

end EGSolve.PathConstruction.Rows
