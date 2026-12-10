import Submission.ReservoirFinite
import Submission.RootedPacking

/-!
# Actual-edge mixed-root reservoir marking

An orientation chooses one ordered representative of each *undirected host
edge*. It need not be a bipartite orientation. Thus the theorem also applies
to either specified orientation of a bipartite host, with no colour restriction
on the nonport roots. A successful block has `m + 2` distinct physical vertices.
The loss is exactly `2^(m+2)`; the resulting graph is a spanning subgraph, not a
shadow graph. The source-law input is just a normalized conditional joint block
law at each anchor and its unrenormalized successful mass.
-/

noncomputable section
open scoped Classical

namespace Erdos571.Reservoir

open Finset SimpleGraph RootedPacking

variable {V M B U W : Type*}

/-- One ordered representative of every actual undirected host edge. -/
structure EdgeOrientation (G : SimpleGraph V) where
  anchor : G.edgeSet → V
  port : G.edgeSet → V
  edge_eq : ∀ e, s(anchor e, port e) = e.val

namespace EdgeOrientation

variable {G : SimpleGraph V} (o : EdgeOrientation G)

theorem adj (e : G.edgeSet) : G.Adj (o.anchor e) (o.port e) := by
  rw [← SimpleGraph.mem_edgeSet, o.edge_eq]
  exact e.property

theorem ne (e : G.edgeSet) : o.anchor e ≠ o.port e := (o.adj e).ne

end EdgeOrientation

/-- Keep a predicate-selected subset of the actual host edges, on the same
vertex type. Isolated vertices are not deleted here. -/
def edgeSubgraph (G : SimpleGraph V) (p : G.edgeSet → Prop) : SimpleGraph V where
  Adj u v := ∃ e : G.edgeSet, p e ∧ e.val = s(u, v)
  symm.symm := by
    rintro u v ⟨e, hp, he⟩
    exact ⟨e, hp, he.trans Sym2.eq_swap⟩
  loopless.irrefl := by
    rintro u ⟨e, _, he⟩
    have h := e.property
    rw [he, SimpleGraph.mem_edgeSet] at h
    exact G.irrefl h

theorem edgeSubgraph_le (G : SimpleGraph V) (p : G.edgeSet → Prop) :
    edgeSubgraph G p ≤ G := by
  rintro u v ⟨e, _, he⟩
  have h := e.property
  rwa [he, SimpleGraph.mem_edgeSet] at h

@[simp] theorem mem_edgeSubgraph (G : SimpleGraph V) (p : G.edgeSet → Prop)
    (e : G.edgeSet) : e.val ∈ (edgeSubgraph G p).edgeSet ↔ p e := by
  rcases e with ⟨⟨u, v⟩, he⟩
  change (∃ e, p e ∧ e.val = s(u, v)) ↔ p ⟨s(u, v), he⟩
  constructor
  · rintro ⟨e, hp, he'⟩
    have h : e = ⟨s(u, v), he⟩ := Subtype.ext he'
    rwa [h] at hp
  · intro hp
    exact ⟨⟨s(u, v), he⟩, hp, rfl⟩

/-- The edges of the constructed graph are exactly the selected host edges. -/
def edgeSubgraphEquiv (G : SimpleGraph V) (p : G.edgeSet → Prop) :
    (edgeSubgraph G p).edgeSet ≃ {e : G.edgeSet // p e} where
  toFun e := ⟨⟨e.val, SimpleGraph.edgeSet_mono (edgeSubgraph_le G p) e.property⟩,
    (mem_edgeSubgraph G p _).mp e.property⟩
  invFun e := ⟨e.val.val, (mem_edgeSubgraph G p e.val).mpr e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_edgeSubgraph [Fintype V] (G : SimpleGraph V) (p : G.edgeSet → Prop) :
    ((edgeSubgraph G p).edgeFinset.card : ℝ) =
      ∑ e : G.edgeSet, if p e then 1 else 0 := by
  rw [SimpleGraph.edgeFinset_card, Fintype.card_congr (edgeSubgraphEquiv G p),
    Finset.sum_boole, Fintype.card_subtype]

/-- The port is `none`; all other labelled roots are `some r`. -/
def portRoots (y : V) (R : M → V) : Option M → V
  | none => y
  | some r => R r

/-- Anchor, port, and other roots, as one labelled physical tuple. -/
def markedVertices (x y : V) (R : M → V) : Option (Option M) → V
  | none => x
  | some r => portRoots y R r

/-- Endpoints are kept, while every nonport root is reserved. -/
def markColours : Option (Option M) → Bool
  | none => true
  | some none => true
  | some (some _) => false

theorem markedVertices_injective {x y : V} {R : M → V}
    (hroot : Function.Injective (portRoots y R)) (hxy : x ≠ y)
    (hx : ∀ r, R r ≠ x) : Function.Injective (markedVertices x y R) := by
  rintro (_ | a) (_ | b) h
  · rfl
  · cases b with
    | none => exact (hxy h).elim
    | some r => exact (hx r h.symm).elim
  · cases a with
    | none => exact (hxy h.symm).elim
    | some r => exact (hx r h).elim
  · exact congrArg some (hroot h)

/-- A colouring-compatible block retains precisely these edges. -/
def Retained {G : SimpleGraph V} (o : EdgeOrientation G)
    (out : V → B → M → V) (good : G.edgeSet → B → Prop)
    (choice : V → B) (χ : V → Bool) (e : G.edgeSet) : Prop :=
  good e (choice (o.anchor e)) ∧
    ∀ i, χ (markedVertices (o.anchor e) (o.port e) (out (o.anchor e)
      (choice (o.anchor e))) i) = markColours i

/-- Finite weighted marking, with the exact conditional-law hypotheses exposed.
The law `μ x` may have arbitrary internal correlations and may depend on `x`.
`good` may retain auxiliary witnesses. Only its separated output tuple matters.
The conclusion counts actual undirected edges, and isolates all stored roots. -/
theorem exists_weighted_marking [Fintype V] [Fintype M] [Fintype B]
    (G : SimpleGraph V) (o : EdgeOrientation G)
    (out : V → B → M → V) (μ : V → B → ℝ)
    (hμ : ∀ x b, 0 ≤ μ x b) (h1 : ∀ x, ∑ b, μ x b = 1)
    (good : G.edgeSet → B → Prop)
    (hsep : ∀ e b, good e b → Function.Injective
      (markedVertices (o.anchor e) (o.port e) (out (o.anchor e) b)))
    (δ : ℝ)
    (hmass : δ * G.edgeFinset.card ≤
      ∑ e : G.edgeSet, ∑ b, if good e b then μ (o.anchor e) b else 0) :
    ∃ (choice : V → B) (J : SimpleGraph V), J ≤ G ∧
      δ * G.edgeFinset.card / (2 : ℝ) ^ (Fintype.card M + 2) ≤ J.edgeFinset.card ∧
      ∀ e : G.edgeSet, J.Adj (o.anchor e) (o.port e) →
        good e (choice (o.anchor e)) ∧
        ∀ r v, ¬ J.Adj (out (o.anchor e) (choice (o.anchor e)) r) v := by
  obtain ⟨choice, hc⟩ := exists_anchor_choice o.anchor μ hμ h1 good
  let J (χ : V → Bool) := edgeSubgraph G (Retained o out good choice χ)
  have hedge (e : G.edgeSet) :
      (∑ χ : V → Bool, if Retained o out good choice χ e then (1 : ℝ) else 0) /
        Fintype.card (V → Bool) =
      (if good e (choice (o.anchor e)) then 1 else 0) /
        (2 : ℝ) ^ (Fintype.card M + 2) := by
    by_cases hg : good e (choice (o.anchor e))
    · simp only [Retained, hg, true_and, if_true]
      have h := sum_colour_indicator
        (markedVertices (o.anchor e) (o.port e) (out (o.anchor e) (choice (o.anchor e))))
        (hsep e _ hg) (markColours (M := M))
      simpa [Fintype.card_option, inv_pow, one_div, Nat.add_assoc] using h
    · simp [Retained, hg]
  have havg : (∑ χ : V → Bool, ((J χ).edgeFinset.card : ℝ)) /
      Fintype.card (V → Bool) =
      (∑ e : G.edgeSet, if good e (choice (o.anchor e)) then (1 : ℝ) else 0) /
        (2 : ℝ) ^ (Fintype.card M + 2) := by
    simp only [J, card_edgeSubgraph]
    rw [Finset.sum_comm, Finset.sum_div]
    simp_rw [hedge]
    rw [Finset.sum_div]
  obtain ⟨χ, hχ⟩ := exists_ge_average (fun χ : V → Bool => ((J χ).edgeFinset.card : ℝ))
  refine ⟨choice, J χ, edgeSubgraph_le _ _, ?_, ?_⟩
  · calc
      δ * G.edgeFinset.card / (2 : ℝ) ^ (Fintype.card M + 2) ≤
          (∑ e : G.edgeSet, if good e (choice (o.anchor e)) then (1 : ℝ) else 0) /
            (2 : ℝ) ^ (Fintype.card M + 2) :=
        div_le_div_of_nonneg_right (hmass.trans hc) (by positivity)
      _ ≤ (J χ).edgeFinset.card := havg ▸ hχ
  · intro e he
    have hr : Retained o out good choice χ e := by
      apply (mem_edgeSubgraph G _ e).mp
      rw [← o.edge_eq]
      exact he
    refine ⟨hr.1, ?_⟩
    intro r v hv
    obtain ⟨e', he', heq⟩ := hv
    have hreserve : χ (out (o.anchor e) (choice (o.anchor e)) r) = false :=
      hr.2 (some (some r))
    have hx : χ (o.anchor e') = true := he'.2 none
    have hy : χ (o.port e') = true := he'.2 (some none)
    have heq' := (o.edge_eq e').trans heq
    rcases Sym2.eq_iff.mp heq' with h | h
    · rw [h.1] at hx
      exact Bool.noConfusion (hreserve.symm.trans hx)
    · rw [h.2] at hy
      exact Bool.noConfusion (hreserve.symm.trans hy)

/-- The successful block event for physical reservoirs. Positive ampleness
forces the port to be distinct from every other root. -/
def ReservoirGood (H : SimpleGraph (Option M ⊕ U)) (G : SimpleGraph V)
    (Q : ℕ) (x y : V) (R : M → V) : Prop :=
  Function.Injective R ∧ (∀ r, R r ≠ x) ∧ Ample H G (portRoots y R) Q

/-- Marking with physical `Q`-reservoirs at *every* retained port and one common
ordered block for every anchor. No disjointness between different anchors'
blocks or between different port reservoirs is assumed. -/
theorem exists_physical_marking [Fintype V] [Fintype M] [Fintype B]
    (G : SimpleGraph V) (o : EdgeOrientation G)
    (H : SimpleGraph (Option M ⊕ U)) {Q : ℕ} (hQ : 0 < Q)
    (out : V → B → M → V) (μ : V → B → ℝ)
    (hμ : ∀ x b, 0 ≤ μ x b) (h1 : ∀ x, ∑ b, μ x b = 1)
    (δ : ℝ)
    (hmass : δ * G.edgeFinset.card ≤ ∑ e : G.edgeSet, ∑ b,
      if ReservoirGood H G Q (o.anchor e) (o.port e) (out (o.anchor e) b)
      then μ (o.anchor e) b else 0) :
    ∃ (J : SimpleGraph V) (R : V → M → V), J ≤ G ∧
      δ * G.edgeFinset.card / (2 : ℝ) ^ (Fintype.card M + 2) ≤ J.edgeFinset.card ∧
      ∀ e : G.edgeSet, J.Adj (o.anchor e) (o.port e) →
        Function.Injective (R (o.anchor e)) ∧ (∀ r, R (o.anchor e) r ≠ o.anchor e) ∧
        (∀ r v, ¬ J.Adj (R (o.anchor e) r) v) ∧
        Ample H G (portRoots (o.port e) (R (o.anchor e))) Q := by
  obtain ⟨choice, J, hJG, hcard, hdec⟩ := exists_weighted_marking G o out μ hμ h1
    (fun e b => ReservoirGood H G Q (o.anchor e) (o.port e) (out (o.anchor e) b))
    (fun e b hg => markedVertices_injective (hg.2.2.root_injective hQ) (o.ne e) hg.2.1)
    δ hmass
  refine ⟨J, fun x => out x (choice x), hJG, hcard, ?_⟩
  intro e he
  obtain ⟨hg, hi⟩ := hdec e he
  exact ⟨hg.1, hg.2.1, hi, hg.2.2⟩

/-- Isolated vertices of the marked graph are outside any positive-degree
subgraph, even when that subgraph uses a different vertex type. -/
theorem isolated_avoids_copy {J : SimpleGraph V} {K : SimpleGraph W}
    (f : Copy K J) (hpos : ∀ w, ∃ z, K.Adj w z) {r : V}
    (hi : ∀ v, ¬ J.Adj r v) : ∀ w, f w ≠ r := by
  intro w hw
  obtain ⟨z, hz⟩ := hpos w
  have he := f.toHom.map_rel hz
  change J.Adj (f w) (f z) at he
  rw [hw] at he
  exact hi (f z) he

/-- A finite positive-minimum-degree formulation of root exclusion. -/
theorem isolated_avoids_positive_degree_copy [Fintype W]
    {J : SimpleGraph V} {K : SimpleGraph W} (f : Copy K J)
    (hpos : ∀ w, 0 < K.degree w) {r : V} (hi : ∀ v, ¬ J.Adj r v) :
    ∀ w, f w ≠ r := by
  apply isolated_avoids_copy f (fun w => ?_) hi
  exact (K.degree_pos_iff_exists_adj w).mp (hpos w)

end Erdos571.Reservoir
