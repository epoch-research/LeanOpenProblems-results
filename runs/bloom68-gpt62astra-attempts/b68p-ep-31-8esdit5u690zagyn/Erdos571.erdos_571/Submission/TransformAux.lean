import Submission.TransformWeb

/-! # The terminal-pair auxiliary graph

Vertices are *only* the actual endpoints, and edges are unordered. Separation
of the two terminal sides gives a bijection of its edges with the web pairs. -/
namespace Erdos571.Work.Web
open Finset SimpleGraph
variable {U : Type} {G : SimpleGraph U} {k : ℕ} (w : Web G k)

/-- The ordinary simple graph of terminal pairs, not a directed extremal problem. -/
def auxGraph : SimpleGraph ↥w.terminals where
  Adj a b := (a.val,b.val) ∈ w.pairs ∨ (b.val,a.val) ∈ w.pairs
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by rintro a (h|h) <;> exact w.separate (a.val,a.val) h (a.val,a.val) h rfl⟩

private def leftEnd (p : ↥w.pairs) : ↥w.terminals :=
  ⟨p.val.1, w.side_subset_terminals false (w.mem_side_false.mpr ⟨_,p.prop⟩)⟩
private def rightEnd (p : ↥w.pairs) : ↥w.terminals :=
  ⟨p.val.2, w.side_subset_terminals true (w.mem_side_true.mpr ⟨_,p.prop⟩)⟩

noncomputable def auxEdgeEquiv : ↥w.pairs ≃ w.auxGraph.edgeSet :=
  Equiv.ofBijective (fun p => ⟨s(w.leftEnd p,w.rightEnd p), Or.inl p.prop⟩) (by
    constructor
    · intro p q h
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hx,hy⟩ | ⟨hx,_⟩
      · exact Subtype.ext (Prod.ext (congrArg Subtype.val hx) (congrArg Subtype.val hy))
      · exact (w.separate p.val p.prop q.val q.prop (congrArg Subtype.val hx)).elim
    · rintro ⟨e,h⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        rcases h with h | h
        · exact ⟨⟨_,h⟩,Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext rfl,Subtype.ext rfl⟩))⟩
        · exact ⟨⟨_,h⟩,Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext rfl,Subtype.ext rfl⟩))⟩)

@[simp] theorem card_aux_edges [Fintype w.auxGraph.edgeSet] : w.auxGraph.edgeFinset.card = w.pairs.card := by
  simpa only [card_edgeSet,Fintype.card_coe] using (Fintype.card_congr w.auxEdgeEquiv).symm

theorem card_aux_le_degree_add [Fintype U] [DecidableRel G.Adj] :
    w.terminals.card ≤ G.degree w.u + G.degree w.v := by
  classical
  have bound (b : Bool) : (w.side b).card ≤ G.degree (w.atHub b) := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_le_card fun z hz => (G.mem_neighborFinset _ _).mpr (w.adj_of_mem_side hz)
  exact (card_union_le (w.side false) (w.side true)).trans (Nat.add_le_add (bound false) (bound true))

theorem card_aux_le [Fintype U] [DecidableRel G.Adj] : w.terminals.card ≤ 2 * G.maxDegree := by
  have := w.card_aux_le_degree_add
  have := G.degree_le_maxDegree w.u; have := G.degree_le_maxDegree w.v; omega

/-- Canonical color of an auxiliary vertex (false is the first projection). -/
noncomputable def sideOf (v : ↥w.terminals) : Bool := by
  classical exact if v.val ∈ w.side false then false else true

theorem sideOf_eq_iff (v : ↥w.terminals) (b : Bool) : w.sideOf v = b ↔ v.val ∈ w.side b := by
  classical
  have h := w.mem_terminals.mp v.prop
  have hn : v.val ∈ w.side false → v.val ∉ w.side true := fun hv => Finset.disjoint_left.mp w.sides_disjoint hv
  cases b <;> by_cases hv : v.val ∈ w.side false <;> simp only [sideOf, hv, ↓reduceIte] <;> tauto

theorem sideOf_pair {a b : ↥w.terminals} (h : (a.val,b.val) ∈ w.pairs) : w.sideOf a = false ∧ w.sideOf b = true :=
  ⟨(w.sideOf_eq_iff ..).2 (w.mem_side_false.mpr ⟨_,h⟩),(w.sideOf_eq_iff ..).2 (w.mem_side_true.mpr ⟨_,h⟩)⟩

theorem sideOf_ne_of_adj {a b : ↥w.terminals} (h : w.auxGraph.Adj a b) : w.sideOf a ≠ w.sideOf b := by
  rcases h with h | h <;> obtain ⟨h₁,h₂⟩ := w.sideOf_pair h <;> simp [h₁,h₂]

theorem aux_isBipartite : w.auxGraph.IsBipartite := (Coloring.mk w.sideOf (fun h => w.sideOf_ne_of_adj h)).colorable

theorem pair_of_aux_adj {a b : ↥w.terminals} (h : w.auxGraph.Adj a b) (ha : w.sideOf a = false) :
    (a.val,b.val) ∈ w.pairs := by
  rcases h with h | h
  · exact h
  · have ht := (w.sideOf_pair h).2; simp [ha] at ht

theorem swap_pair_of_aux_adj {a b : ↥w.terminals} (h : w.auxGraph.Adj a b) (ha : w.sideOf a = true) :
    (b.val,a.val) ∈ w.pairs := by
  rcases h with h | h
  · have hf := (w.sideOf_pair h).1; simp [ha] at hf
  · exact h

end Erdos571.Work.Web
