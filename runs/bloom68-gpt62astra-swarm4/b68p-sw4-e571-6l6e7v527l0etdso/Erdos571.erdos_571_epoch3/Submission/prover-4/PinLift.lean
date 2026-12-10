import Submission.PinPattern

/-! Lifting copies of bipartite patterns through the two-pin path replacement. -/

open SimpleGraph Function

namespace Erdos571.TwoPin

variable {U E U' E' : Type}

/-- The same choice of orientation acts on poles, link positions, and interior positions. -/
private def turn {n : ℕ} (flip : Bool) (i : Fin n) : Fin n := bif flip then i.rev else i

private lemma turn_injective (flip : Bool) (n : ℕ) : Injective (@turn n flip) := by
  cases flip
  exacts [injective_id, Fin.rev_injective]

private def orderedEnds (q : Pattern U' E') (flip : Bool) (e : E') : U' × U' :=
  bif flip then (q.right e, q.left e) else (q.left e, q.right e)

private lemma point_injective (p : Pattern U E) (s : ℕ) (e : E) : Injective (p.point s e) := by
  rw [Pattern.point, Fin.cons_injective_iff, Fin.snoc_injective_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [Set.mem_range, midNode, oldNode, p.distinct e]
  · intro i j h
    simpa [midNode] using h
  · simp [Set.mem_range, midNode, oldNode]

private lemma pin_adj (p : Pattern U E) (s : ℕ) (x : U) :
    (p.pinned s).Adj (pinNode (p.side x)) (oldNode x) :=
  ⟨Sum.inl_ne_inr, Or.inl (Or.inl ⟨x, rfl, rfl⟩)⟩

private lemma link_adj (p : Pattern U E) (s : ℕ) (e : E) (i : Fin (s+1)) :
    (p.pinned s).Adj (p.point s e i.castSucc) (p.point s e i.succ) :=
  ⟨(point_injective p s e).ne i.castSucc_lt_succ.ne, Or.inl (Or.inr ⟨e, i, rfl, rfl⟩)⟩

/-- Lift a vertex injection once its orientation is fixed. Ordered endpoints uniquely recover
source edges, so choosing a target edge for each link gives an injection of edge indices. -/
private lemma lift_labels (p : Pattern U E) (q : Pattern U' E') (flip : Bool) (f : U → U')
    (hf : Injective f) (hside : ∀ u, q.side (f u) = turn flip (p.side u))
    (hedge : ∀ e, ∃ e', (f (p.left e), f (p.right e)) = orderedEnds q flip e') (s : ℕ) :
    p.pinned s ⊑ q.pinned s := by
  choose g hg using hedge
  have hinj : Injective g := by
    intro e d h
    have he := (hg e).trans ((congrArg (orderedEnds q flip) h).trans (hg d).symm)
    exact p.edge_inj (Prod.ext (hf (congrArg Prod.fst he)) (hf (congrArg Prod.snd he)))
  let F : Node U E s → Node U' E' s :=
    Sum.map (turn flip) (Sum.map f (Prod.map g (turn flip)))
  have hF : Injective F :=
    (turn_injective flip 2).sumMap (hf.sumMap (hinj.prodMap (turn_injective flip s)))
  have point_eq (e) (j : Fin (s+2)) : F (p.point s e j) = q.point s (g e) (turn flip j) := by
    cases j using Fin.cases with
    | zero =>
      have hl := congrArg Prod.fst (hg e)
      cases flip <;> simpa [F, turn, orderedEnds, oldNode] using hl
    | succ j =>
      cases j using Fin.lastCases with
      | last =>
        have hr := congrArg Prod.snd (hg e)
        cases flip <;> simpa [F, turn, orderedEnds, oldNode] using hr
      | cast i =>
        cases flip <;> simp [F, turn, Fin.rev_succ, Fin.rev_castSucc, Fin.castSucc_succ, midNode]
  apply p.pinned_contained F hF
  · intro x
    change (q.pinned s).Adj (pinNode (turn flip (p.side x))) (oldNode (f x))
    rw [← hside]
    exact pin_adj q s (f x)
  · intro e i
    rw [point_eq, point_eq]
    cases flip with
    | false => exact link_adj q s (g e) i
    | true => simpa only [turn, Bool.cond_true, Fin.rev_castSucc, Fin.rev_succ] using
        (link_adj q s (g e) i.rev).symm

private lemma side_adj (p : Pattern U E) {u v : U} (h : p.graph.Adj u v) :
    p.side v = (p.side u).rev := by
  rcases (p.graph_adj _ _).mp h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
    rw [p.side_left, p.side_right] <;> rfl

/-- Fix a vertex and align its side. Each edge toggles both sides, so the alignment holds
at every reachable vertex with the same global choice. -/
private lemma global_turn (p : Pattern U E) (q : Pattern U' E') (hconn : p.graph.Connected)
    (c : Copy p.graph q.graph) : ∃ b : Bool, ∀ v, q.side (c v) = turn b (p.side v) := by
  obtain ⟨u, hu⟩ := (connected_iff_exists_forall_reachable _).mp hconn
  have start (i j : Fin 2) : ∃ b : Bool, j = turn b i := by
    fin_cases i <;> fin_cases j <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩
  obtain ⟨b, hb⟩ := start (p.side u) (q.side (c u))
  refine ⟨b, fun v => ?_⟩
  have hv := (reachable_iff_reflTransGen _ _).mp (hu v)
  induction hv with
  | refl => exact hb
  | tail _ ha ih =>
    have ha' : q.graph.Adj (c _) (c _) := c.toHom.map_adj ha
    rw [side_adj q ha', side_adj p ha, ih]
    cases b <;> rfl

/-- A copy of a connected pattern admits one orientation on all links and hence lifts
through the two-pin replacement. -/
theorem Pattern.lift_contained {U E U' E' : Type} (p : Pattern U E) (q : Pattern U' E')
    (hconn : p.graph.Connected) (hc : p.graph ⊑ q.graph) (s : ℕ) : p.pinned s ⊑ q.pinned s := by
  obtain ⟨c⟩ := hc
  obtain ⟨b, hside⟩ := global_turn p q hconn c
  apply lift_labels p q b c c.injective hside _ s
  intro e
  have h : p.graph.Adj (p.left e) (p.right e) := (p.graph_adj _ _).mpr (Or.inl ⟨e, rfl, rfl⟩)
  have hs := hside (p.left e)
  have h' : q.graph.Adj (c (p.left e)) (c (p.right e)) := c.toHom.map_adj h
  rcases (q.graph_adj _ _).mp h' with ⟨d, hl, hr⟩ | ⟨d, hr, hl⟩
  · rw [hl, q.side_left, p.side_left] at hs
    cases b
    · exact ⟨d, Prod.ext hl hr⟩
    · exact False.elim ((by decide : (0 : Fin 2) ≠ turn true 0) hs)
  · rw [hl, q.side_right, p.side_left] at hs
    cases b
    · exact False.elim ((by decide : (1 : Fin 2) ≠ turn false 0) hs)
    · exact ⟨d, Prod.ext hl hr⟩

/-- Every pattern on `n` vertices maps side-preservingly into `K_{n,n}`, whether or not
its underlying graph is connected. -/
theorem Pattern.pinned_biclique {U E : Type} [Fintype U] (p : Pattern U E) (s : ℕ) :
    p.pinned s ⊑ (biclique (Fintype.card U)).pinned s := by
  classical
  let label := Fintype.equivFin U
  let f (u : U) : Fin (Fintype.card U) ⊕ Fin (Fintype.card U) :=
    if p.side u = 0 then .inl (label u) else .inr (label u)
  have untag (u) : Sum.elim id id (f u) = label u := by dsimp [f]; split <;> rfl
  have hf : Injective f := by
    intro x y h
    exact label.injective ((untag x).symm.trans ((congrArg (Sum.elim id id) h).trans (untag y)))
  apply lift_labels p _ false f hf _ _ s
  · intro u
    generalize h : p.side u = i
    fin_cases i <;> simp [f, h, turn, biclique]
  · intro e
    refine ⟨(label (p.left e), label (p.right e)), ?_⟩
    simp [f, orderedEnds, biclique, p.side_left, p.side_right]

/-- The unordered graph edges are indexed without duplication by the pattern edges:
a reversed equality of endpoints is ruled out by the two distinct sides. -/
lemma Pattern.card_edgeFinset {U E : Type} [Fintype U] [Fintype E] (q : Pattern U E)
    [DecidableRel q.graph.Adj] : q.graph.edgeFinset.card = Fintype.card E := by
  rw [← Finset.card_univ (α := E)]
  symm
  refine Finset.card_bij (fun e _ => s(q.left e, q.right e)) ?_ ?_ ?_
  · intro e _
    exact mem_edgeFinset.mpr ((q.graph_adj _ _).mpr (Or.inl ⟨e, rfl, rfl⟩))
  · intro e _ d _ h
    rcases Sym2.eq_iff.mp h with h | h
    · exact q.edge_inj (Prod.ext h.1 h.2)
    · have he := congrArg q.side h.1
      simp [q.side_left, q.side_right] at he
  · refine Sym2.ind (fun u v huv => ?_)
    rw [mem_edgeFinset, mem_edgeSet, q.graph_adj] at huv
    rcases huv with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact ⟨e, Finset.mem_univ e, rfl⟩
    · exact ⟨e, Finset.mem_univ e, Sym2.eq_swap⟩

end Erdos571.TwoPin
