import Submission.BipartiteEmbedding
import Submission.Critical

/-!
# Erdős–Sós for bipartite host graphs

This module proves the Erdős–Sós edge-bound statement with the additional
hypothesis that the host has a proper Bool coloring. It is a supporting special
case, not a proof of the conjecture for arbitrary host graphs.

The proof extracts a nonempty induced subgraph with asymmetric degree bounds
from a weighted edge budget, then uses the color-preserving tree embedding in
`BipartiteEmbedding`. All budgets and subtractions are rational; in particular
zero-sized tree color classes and the one-vertex tree are allowed.
-/

set_option autoImplicit false

universe u v

namespace SimpleGraph

variable {V : Type u} {W : Type v}

/-- Deleting one vertex from an induced graph removes exactly its internal
degree in edges. Both induced vertex sets are specified in the ambient type. -/
theorem ncard_induce_erase_add_degree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (w : (S : Set V)) :
    (G.induce (↑(S.erase w) : Set V)).edgeSet.ncard +
      (G.induce (S : Set V)).degree w = (G.induce (S : Set V)).edgeSet.ncard := by
  classical
  have himage : (({w} : Finset (S : Set V))ᶜ).image Subtype.val = S.erase w := by
    ext x
    simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨fun h ↦ hy (Subtype.ext h), y.property⟩
    · rintro ⟨hxw, hxS⟩
      exact ⟨⟨x, hxS⟩, fun h ↦ hxw (congrArg Subtype.val h), rfl⟩
  have he := (G.induce (S : Set V)).ncard_induce_compl_add_card_incidentEdges {w}
  rw [card_incidentEdges_singleton, ← Finset.coe_compl,
    G.ncard_edgeSet_induce_finset_image S, himage] at he
  exact he

/-- A strict rational vertex-weight budget has a nonempty induced core in which
every internal degree exceeds the weight of that vertex. The weights may be
negative; no nonemptiness or sign hypothesis is needed. -/
theorem exists_induce_degree_gt_weight [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (weight : V → ℚ) (hdensity : ∑ v, weight v < (G.edgeSet.ncard : ℚ)) :
    ∃ S : Finset V, S.Nonempty ∧
      (∑ v ∈ S, weight v < ((G.induce (S : Set V)).edgeSet.ncard : ℚ)) ∧
      ∀ w : (S : Set V), weight w < ((G.induce (S : Set V)).degree w : ℚ) := by
  classical
  let candidates := (Finset.univ : Finset V).powerset.filter fun S ↦
    ∑ v ∈ S, weight v < ((G.induce (S : Set V)).edgeSet.ncard : ℚ)
  have huniv : Finset.univ ∈ candidates := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (by rfl), ?_⟩
    rw [← G.card_inducedEdgeFinset Finset.univ, G.card_inducedEdgeFinset_univ]
    exact hdensity
  obtain ⟨S, hS, hmin⟩ := candidates.exists_min_image Finset.card ⟨_, huniv⟩
  have hd : ∑ v ∈ S, weight v < ((G.induce (S : Set V)).edgeSet.ncard : ℚ) :=
    (Finset.mem_filter.mp hS).2
  have hproper : ∀ X : Finset V, X ⊂ S →
      ((G.induce (X : Set V)).edgeSet.ncard : ℚ) ≤ ∑ v ∈ X, weight v := by
    intro X hX
    by_contra! hXden
    have hmem : X ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hXden⟩
    have hle := hmin X hmem
    have hlt := Finset.card_lt_card hX
    omega
  refine ⟨S, ?_, hd, ?_⟩
  · apply Finset.nonempty_iff_ne_empty.mpr
    intro hzero
    subst S
    rw [← G.card_inducedEdgeFinset ∅, G.inducedEdgeFinset_empty] at hd
    simp at hd
  · intro w
    have hp := hproper (S.erase w) (Finset.erase_ssubset w.property)
    have he : ((G.induce (↑(S.erase w) : Set V)).edgeSet.ncard : ℚ) +
        (G.induce (S : Set V)).degree w = (G.induce (S : Set V)).edgeSet.ncard := by
      exact_mod_cast G.ncard_induce_erase_add_degree S w
    have hs : (∑ v ∈ S.erase w, weight v) + weight w = ∑ v ∈ S, weight v :=
      Finset.sum_erase_add _ _ w.property
    linarith

/-- The total weight of a two-class vertex budget. -/
theorem sum_bool_weight [Fintype V] (c : V → Bool) (p q : ℚ) :
    (∑ v, if c v = false then p else q) =
      p * Fintype.card {v : V // c v = false} +
        q * Fintype.card {v : V // c v = true} := by
  classical
  simp [Finset.sum_ite, Fintype.card_subtype, mul_comm]

/-- Asymmetric bipartite core extraction: a strict edge budget with cost `b-1`
for false vertices and `a-1` for true vertices gives a nonempty induced graph
with respective internal degree bounds `b` and `a`. Subtraction is in `ℚ`.
The statement is valid even when `a = 0` or `b = 0`. -/
theorem Coloring.exists_asymmetric_core [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (cG : G.Coloring Bool) (a b : ℕ)
    (hdensity : ((b : ℚ) - 1) * Fintype.card {w : W // cG w = false} +
      ((a : ℚ) - 1) * Fintype.card {w : W // cG w = true} < (G.edgeSet.ncard : ℚ)) :
    ∃ S : Finset W, S.Nonempty ∧
      (∀ w : (S : Set W), cG w = false → b ≤ (G.induce (S : Set W)).degree w) ∧
      (∀ w : (S : Set W), cG w = true → a ≤ (G.induce (S : Set W)).degree w) := by
  classical
  have hd : (∑ w, if cG w = false then (b : ℚ) - 1 else (a : ℚ) - 1) <
      (G.edgeSet.ncard : ℚ) := by
    rw [sum_bool_weight]
    exact hdensity
  obtain ⟨S, hS, _, hdeg⟩ := G.exists_induce_degree_gt_weight _ hd
  refine ⟨S, hS, ?_, ?_⟩
  · intro w hw
    have h := hdeg w
    simp only [hw, ite_true] at h
    have h' : (b : ℚ) < (G.induce (S : Set W)).degree w + 1 := by linarith
    have h'' : b < (G.induce (S : Set W)).degree w + 1 := by exact_mod_cast h'
    omega
  · intro w hw
    have h := hdeg w
    simp [hw] at h
    have h' : (a : ℚ) < (G.induce (S : Set W)).degree w + 1 := by linarith
    have h'' : a < (G.induce (S : Set W)).degree w + 1 := by exact_mod_cast h'
    omega

/-- The two fibers of a Bool-valued function partition its finite domain. -/
theorem card_bool_false_add_card_true [Fintype V] (c : V → Bool) :
    Fintype.card {v : V // c v = false} + Fintype.card {v : V // c v = true} =
      Fintype.card V := by
  classical
  simpa [Fintype.card_subtype] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun v ↦ c v = false))

/-- A finite properly Bool-colored graph can be oriented so that its false
color class is no larger than its true color class, by swapping the colors
if necessary. -/
theorem Coloring.exists_card_false_le_true [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring Bool) :
    ∃ c' : G.Coloring Bool,
      Fintype.card {v : V // c' v = false} ≤ Fintype.card {v : V // c' v = true} := by
  classical
  by_cases h : Fintype.card {v : V // c v = false} ≤ Fintype.card {v : V // c v = true}
  · exact ⟨c, h⟩
  · let c' : G.Coloring Bool := Coloring.mk (fun v ↦ !(c v)) (by
      intro x y hxy heq
      exact c.valid hxy (Bool.not_injective heq))
    refine ⟨c', ?_⟩
    have h' : Fintype.card {v : V // c v = true} ≤ Fintype.card {v : V // c v = false} :=
      (Nat.lt_of_not_ge h).le
    simpa [c', Coloring.mk] using h'

/-- A tree embeds color-preservingly whenever the host exceeds the asymmetric
edge budget determined by the two tree color-class sizes. No positivity
assumption on those sizes is needed, so this includes singleton trees. -/
theorem IsTree.exists_copy_of_bipartite_edge_budget [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W}
    (hT : T.IsTree) (cT : T.Coloring Bool) (cG : G.Coloring Bool)
    (hdensity : ((Fintype.card {v : V // cT v = true} : ℚ) - 1) *
        Fintype.card {w : W // cG w = false} +
      ((Fintype.card {v : V // cT v = false} : ℚ) - 1) *
        Fintype.card {w : W // cG w = true} < (G.edgeSet.ncard : ℚ)) :
    ∃ f : Copy T G, ∀ v, cG (f v) = cT v := by
  classical
  obtain ⟨S, hS, hfalse, htrue⟩ := cG.exists_asymmetric_core
    (Fintype.card {v : V // cT v = false}) (Fintype.card {v : V // cT v = true}) hdensity
  let : Nonempty (S : Set W) := hS.to_subtype
  let cS : (G.induce (S : Set W)).Coloring Bool :=
    cG.comap (Copy.induce G (S : Set W)).toHom
  obtain ⟨f, hf⟩ := hT.exists_copy_of_bipartite_degree cT cS hfalse htrue
  exact ⟨(Copy.induce G (S : Set W)).comp f, hf⟩

/-- Erdős–Sós for a bipartite host, on arbitrary finite vertex types:
`2 e(G) > (|T| - 2) |G|` implies that `G` contains `T`. The subtraction is
rational. No separate size, nonemptiness, or nontriviality assumption is needed.
This includes the one-vertex tree. -/
theorem IsTree.isContained_of_bipartite_edge_bound [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W}
    (hT : T.IsTree) (cG : G.Coloring Bool)
    (hdensity : ((Fintype.card V : ℚ) - 2) * Fintype.card W <
      2 * (G.edgeSet.ncard : ℚ)) : T.IsContained G := by
  classical
  obtain ⟨cT₀⟩ := hT.colorable_two
  obtain ⟨cT, hTc⟩ := (T.recolorOfEquiv finTwoEquiv cT₀).exists_card_false_le_true
  obtain ⟨cG', hGc⟩ := cG.exists_card_false_le_true
  let a := Fintype.card {v : V // cT v = false}
  let b := Fintype.card {v : V // cT v = true}
  let x := Fintype.card {w : W // cG' w = false}
  let y := Fintype.card {w : W // cG' w = true}
  have hab : (a : ℚ) ≤ b := by exact_mod_cast hTc
  have hxy : (x : ℚ) ≤ y := by exact_mod_cast hGc
  have hTsum : (a : ℚ) + b = Fintype.card V := by
    exact_mod_cast card_bool_false_add_card_true cT
  have hGsum : (x : ℚ) + y = Fintype.card W := by
    exact_mod_cast card_bool_false_add_card_true cG'
  have hprod : 0 ≤ ((b : ℚ) - a) * ((y : ℚ) - x) :=
    mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hxy)
  rw [← hTsum, ← hGsum] at hdensity
  have hbudget : ((b : ℚ) - 1) * x + ((a : ℚ) - 1) * y < (G.edgeSet.ncard : ℚ) := by
    nlinarith
  obtain ⟨f, _⟩ := hT.exists_copy_of_bipartite_edge_budget cT cG' hbudget
  exact ⟨f⟩

end SimpleGraph

namespace Erdos548

/-- Strict-density form of Erdős–Sós for bipartite host graphs. The expression
`(k : ℚ) - 1` is not truncated natural subtraction, including at `k = 0`. -/
theorem erdos_548_bipartite_of_strict_bound (n k : ℕ) (G : SimpleGraph (Fin n))
    (cG : G.Coloring Bool)
    (H : ((k : ℚ) - 1) * n < 2 * (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G := by
  apply hT.isContained_of_bipartite_edge_bound cG
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  linarith

/-- The exact Erdős–Sós statement with the extra hypothesis of a proper Bool
coloring of the host. The original size hypothesis is retained (although the
strict density theorem does not need it). This is only the bipartite special
case, with the original rational margin-one edge bound and `IsContained`
conclusion. -/
theorem erdos_548_bipartite (n k : ℕ) (_hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (cG : G.Coloring Bool)
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G := by
  apply erdos_548_bipartite_of_strict_bound n k G cG _ T hT
  linarith

/-- Equivalent bipartiteness interface using `G.Colorable 2` instead of an
explicit Bool coloring. -/
theorem erdos_548_of_colorable_two (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Colorable 2)
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G := by
  obtain ⟨cG⟩ := hG
  exact erdos_548_bipartite n k hk G (G.recolorOfEquiv finTwoEquiv cG) H T hT

end Erdos548

