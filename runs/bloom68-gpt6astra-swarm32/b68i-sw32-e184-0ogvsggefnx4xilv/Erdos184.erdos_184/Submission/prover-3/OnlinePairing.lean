import Submission.OnlinePairing.Induction

/-!
# Online bipartite pairing representation: public interface

`exists_online_pairing` is an unconditional finite theorem for any neighbor
family `W → Finset A`. It returns a complete edge ledger with at most
`(cycleBudget + 1) * |W|` paid cycles/single edges and a residual simple
properly edge-colored graph on `A`. The residual is exactly the original
bipartite incidence lift, not a projection or a multigraph approximation.

`exists_online_pairing_graph` supplies the equivalent API for a graph on
`A ⊕ W` with no same-side edges. This is a local small-vertex-cover ingredient,
not a claim about the full Erdős–Gallai conjecture.
-/

namespace OnlinePairing

open SimpleGraph ColoredLift
open scoped Classical

variable {A W : Type*}

/-- The original bipartite edge represented by an auxiliary edge-endpoint flag. -/
def representedEdge {H : SimpleGraph A} (c : H.edgeSet → W) (f : ColoredLift.Flag H) :
    Sym2 (A ⊕ W) := s(Sum.inl f.2.val, Sum.inr (c f.1))

/-- Proper coloring is precisely the no-reuse certificate for represented
original edges: different auxiliary flags give different original edges. -/
theorem representedEdge_injective {H : SimpleGraph A} {c : H.edgeSet → W}
    (hp : ProperEdgeColors H c) : Function.Injective (representedEdge c) := by
  rintro ⟨e, a⟩ ⟨f, b⟩ hab
  have hh : a.val = b.val ∧ c e = c f := by
    simpa [representedEdge, Sym2.eq_iff] using hab
  have hef : e = f := hp e f a.val a.property (hh.1.symm ▸ b.property) hh.2
  subst f
  have hab' : a = b := Subtype.ext hh.1
  subst b
  rfl

/-- Exact residual edge ledger, including both incidences of every auxiliary edge. -/
theorem represented_edgeSet (H : SimpleGraph A) (c : H.edgeSet → W) :
    (edgeColorGraph H c).edgeSet = Set.range (representedEdge c) := by
  ext z
  induction z using Sym2.ind with
  | _ x y =>
    cases x with
    | inl a =>
      cases y with
      | inl b => simp [edgeColorGraph, representedEdge, Set.mem_range]
      | inr w =>
        constructor
        · rintro ⟨e, ha, hc⟩
          exact ⟨⟨e, ⟨a, ha⟩⟩, by simp [representedEdge, hc]⟩
        · rintro ⟨⟨e, b⟩, h⟩
          have hh : b.val = a ∧ c e = w := by simpa [representedEdge, Sym2.eq_iff] using h
          exact ⟨e, hh.1 ▸ b.property, hh.2⟩
    | inr w =>
      cases y with
      | inl a =>
        constructor
        · rintro ⟨e, ha, hc⟩
          exact ⟨⟨e, ⟨a, ha⟩⟩, by simp [representedEdge, hc, Sym2.eq_swap]⟩
        · rintro ⟨⟨e, b⟩, h⟩
          have hh : b.val = a ∧ c e = w := by simpa [representedEdge, Sym2.eq_iff] using h
          exact ⟨e, hh.1 ▸ b.property, hh.2⟩
      | inr z => simp [edgeColorGraph, representedEdge, Set.mem_range]

/-- Every auxiliary edge represents exactly two distinct residual edges. -/
theorem card_represented_edges [Fintype A] [Fintype W]
    {H : SimpleGraph A} {c : H.edgeSet → W} (hp : ProperEdgeColors H c) :
    (edgeColorGraph H c).edgeFinset.card = 2 * H.edgeFinset.card := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, represented_edgeSet,
    Set.ncard_range_of_injective (representedEdge_injective hp),
    Nat.card_eq_fintype_card, ColoredLift.card_flag]

/-- A complete exact ledger for the online representation. The flag map
records path incidence identities and certifies no original residual edge is
used twice. Paid objects are subgraphs of the original graph itself. -/
structure PairingLedger [Fintype A] [Fintype W] (G : SimpleGraph (A ⊕ W)) (budget : ℕ) where
  auxiliary : SimpleGraph A
  color : auxiliary.edgeSet → W
  proper : ProperEdgeColors auxiliary color
  paid : Finset G.Subgraph
  paid_good : ∀ K ∈ paid, GoodPiece K
  paid_pairwise : (paid : Set G.Subgraph).PairwiseDisjoint (fun K => K.edgeSet)
  paid_residual_disjoint : ∀ K ∈ paid, Disjoint K.edgeSet (edgeColorGraph auxiliary color).edgeSet
  cover : (⋃ K ∈ paid, K.edgeSet) ∪ Set.range (representedEdge color) = G.edgeSet
  paid_card_le : paid.card ≤ budget
  residual_le : edgeColorGraph auxiliary color ≤ G
  degree_le : ∀ a, auxiliary.degree a ≤ G.degree (.inl a)

namespace PairingLedger

variable [Fintype A] [Fintype W] {G : SimpleGraph (A ⊕ W)} {budget : ℕ}

/-- Each residual original edge has exactly one auxiliary edge-endpoint flag. -/
theorem unique_flag (L : PairingLedger G budget) {e : Sym2 (A ⊕ W)}
    (he : e ∈ (edgeColorGraph L.auxiliary L.color).edgeSet) :
    ∃! f : ColoredLift.Flag L.auxiliary, representedEdge L.color f = e := by
  rw [represented_edgeSet] at he
  obtain ⟨f, hf⟩ := he
  exact ⟨f, hf, fun g hg => representedEdge_injective L.proper (hg.trans hf.symm)⟩

/-- Both original edges behind every auxiliary pair are genuine original edges. -/
theorem original_incidence (L : PairingLedger G budget) (e : L.auxiliary.edgeSet)
    {a : A} (ha : a ∈ e.val) : G.Adj (.inl a) (.inr (L.color e)) :=
  L.residual_le ⟨e, ha, rfl⟩

/-- Graph-edge form of the exact coverage identity. -/
theorem edge_partition (L : PairingLedger G budget) :
    (⋃ K ∈ L.paid, K.edgeSet) ∪ (edgeColorGraph L.auxiliary L.color).edgeSet = G.edgeSet := by
  simpa only [represented_edgeSet] using L.cover

/-- The exact count of unused original edges. -/
theorem residual_card (L : PairingLedger G budget) :
    (edgeColorGraph L.auxiliary L.color).edgeFinset.card = 2 * L.auxiliary.edgeFinset.card :=
  card_represented_edges L.proper

end PairingLedger

/-- **Full online bipartite pairing representation**, including exact incidence
identities, disjoint paid pieces, an absolute linear paid bound, and degree
domination. No matching or invariant existence is assumed. -/
theorem exists_online_pairing [Fintype A] [Fintype W] (N : W → Finset A) :
    Nonempty (PairingLedger (bipartiteGraph N) ((cycleBudget + 1) * Fintype.card W)) := by
  obtain ⟨H, c, D, hp, hgood, hpair, hdisj, hcover, hcard, hle, hdeg⟩ :=
    exists_exact_ledger N
  exact ⟨{
    auxiliary := H
    color := c
    proper := hp
    paid := D
    paid_good := hgood
    paid_pairwise := hpair
    paid_residual_disjoint := hdisj
    cover := by simpa only [← represented_edgeSet] using hcover
    paid_card_le := hcard
    residual_le := hle
    degree_le := hdeg }⟩

/-- A bipartite graph with the two specified vertex roles has no same-side edges. -/
def BipartiteSides (G : SimpleGraph (A ⊕ W)) : Prop :=
  (∀ a b, ¬ G.Adj (.inl a) (.inl b)) ∧ (∀ w z, ¬ G.Adj (.inr w) (.inr z))

/-- Read the neighbor family of an arbitrary graph on the two vertex roles. -/
noncomputable def neighborFamily [Fintype A] (G : SimpleGraph (A ⊕ W)) (w : W) : Finset A :=
  Finset.univ.filter (fun a => G.Adj (.inl a) (.inr w))

lemma bipartiteGraph_neighborFamily [Fintype A] {G : SimpleGraph (A ⊕ W)}
    (hb : BipartiteSides G) : bipartiteGraph (neighborFamily G) = G := by
  ext (a | w) (b | z) <;> simp [bipartiteGraph, neighborFamily, hb.1, hb.2, G.adj_comm]

/-- Graph-input adapter. The output uses the original graph's own subgraphs,
not subgraphs of an isomorphic copy. -/
theorem exists_online_pairing_graph [Fintype A] [Fintype W]
    (G : SimpleGraph (A ⊕ W)) (hb : BipartiteSides G) :
    Nonempty (PairingLedger G ((cycleBudget + 1) * Fintype.card W)) := by
  simpa only [bipartiteGraph_neighborFamily hb] using exists_online_pairing (neighborFamily G)


/-- Integration adapter: any proved cleanup bound for properly colored
incidence lifts adds to the unconditional online paid budget. In particular
this accepts the peer colored-lift logarithmic cleanup theorem. -/
theorem decomposition_of_lift_cleanup [Fintype A] [Fintype W]
    (N : W → Finset A) (b : ℕ)
    (cleanup : ∀ (H : SimpleGraph A) (c : H.edgeSet → W),
      ProperEdgeColors H c → Paid (edgeColorGraph H c) b) :
    Paid (bipartiteGraph N) ((cycleBudget + 1) * Fintype.card W + b) := by
  obtain ⟨H, c, R, hp, hPaid, hd, hcover, _, _⟩ := exists_representation N
  rw [← hcover]
  exact hPaid.union (cleanup H c hp) hd

/-- Elementary complete cleanup, also providing an end-to-end check of the
representation: output the two residual edges behind every auxiliary edge. -/
theorem decomposition_quadratic [Fintype A] [Fintype W] (N : W → Finset A) :
    Paid (bipartiteGraph N)
      ((cycleBudget + 1) * Fintype.card W + 2 * (Fintype.card A).choose 2) := by
  apply decomposition_of_lift_cleanup
  intro H c hp
  apply (Paid.singleton_edges (edgeColorGraph H c)).mono
  rw [card_represented_edges hp]
  exact Nat.mul_le_mul_left 2 H.card_edgeFinset_le_card_choose_two

end OnlinePairing
