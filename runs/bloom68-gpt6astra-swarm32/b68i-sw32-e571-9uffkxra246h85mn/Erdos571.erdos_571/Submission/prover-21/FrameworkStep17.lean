import Submission.RealizationFramework11
import Submission.RootedAnchoredHall
import Submission.RootedAnchoredConnectivity17
import Submission.BipartiteSplitBalance17
import Submission.RootedPowerInterfaces

/-!
# The actual rooted anchored realization step

The root-aware subdivision is relabeled by its explicit two-coloring.  Every
field of the realization framework is supplied by the canonical graph lemmas;
the only analytic input to the upper-bound transfer is stated explicitly.
-/

open Function Finset SimpleGraph Filter Asymptotics
open scoped Classical

set_option synthInstance.maxSize 4096

noncomputable section

namespace Erdos571.FrameworkStep17

open RealizationFramework11

abbrev RawVertex (D : RootedBipartiteData) (k : ℕ) :=
  AnchoredPaths.Vertex D.graph k

def rawGraph (D : RootedBipartiteData) (k : ℕ) : SimpleGraph (RawVertex D k) :=
  RootedAnchored.graph D.graph (D.roots : Set D.Vertex) k

def rawRoots (D : RootedBipartiteData) (k : ℕ) : Set (RawVertex D k) :=
  RootedAnchored.rootSet D.graph (D.roots : Set D.Vertex) k

def color (D : RootedBipartiteData) (k : ℕ) : RawVertex D k → Fin 2 :=
  AnchoredPaths.color D.graph k

abbrev Left (D : RootedBipartiteData) (k : ℕ) := BipartiteSplit.Left (color D k)
abbrev Right (D : RootedBipartiteData) (k : ℕ) := BipartiteSplit.Right (color D k)

def graph (D : RootedBipartiteData) (k : ℕ) : SimpleGraph ((Left D k ⊕ Right D k)) :=
  BipartiteSplit.graph (rawGraph D k) (color D k)

def roots (D : RootedBipartiteData) (k : ℕ) : Finset ((Left D k ⊕ Right D k)) :=
  (BipartiteSplit.roots (rawRoots D k) (color D k)).toFinset

theorem color_ne (D : RootedBipartiteData) (k : ℕ)
    (u v : RawVertex D k) (h : (rawGraph D k).Adj u v) : color D k u ≠ color D k v := by
  have h' := RootedAnchored.graph_le D.graph (D.roots : Set D.Vertex) k h
  rcases h'.2 with hs | hs
  · exact AnchoredPaths.color_ne_of_step D.graph k hs
  · exact (AnchoredPaths.color_ne_of_step D.graph k hs).symm

theorem raw_connected (D : RootedBipartiteData) (k : ℕ) : (rawGraph D k).Connected :=
  RootedAnchored.connected D.graph (D.roots : Set D.Vertex) k D.connected
    D.no_left D.no_right D.left_nonroot D.right_nonroot

theorem raw_no_isolated (D : RootedBipartiteData) (k : ℕ) :
    ∀ v, ∃ w, (rawGraph D k).Adj v w := by
  let : Nontrivial (RawVertex D k) :=
    ⟨⟨.inr (.inl false), .inr (.inl true), by simp⟩⟩
  exact (raw_connected D k).preconnected.exists_adj_of_nontrivial

theorem raw_nonroot_colors (D : RootedBipartiteData) (k : ℕ) :
    (∃ u : RawVertex D k, u ∉ rawRoots D k ∧ color D k u = 0) ∧
    (∃ v : RawVertex D k, v ∉ rawRoots D k ∧ color D k v = 1) :=
  RootedAnchored.nonroots_both_colors D.graph (D.roots : Set D.Vertex) k
    D.connected D.no_left D.left_nonroot D.right_nonroot

theorem raw_a (D : RootedBipartiteData) (k : ℕ) :
    (univ \ (rawRoots D k).toFinset).card = D.a + k * D.b := by
  apply RootedAnchored.card_nonroots_of_counts D.graph (D.roots : Set D.Vertex)
    D.a D.b D.no_left D.no_right _ rfl k
  simp [RootedBipartiteData.a]

theorem raw_b (D : RootedBipartiteData) (k : ℕ) :
    (rawGraph D k).edgeFinset.card = (k + 1) * D.b + D.a := by
  apply RootedAnchored.card_edges_of_counts D.graph (D.roots : Set D.Vertex)
    D.a D.b D.no_left D.no_right _ rfl k
  simp [RootedBipartiteData.a]

/-- Finset form of invariance of the nonroot count under color splitting. -/
theorem card_split_nonroots {V : Type*} [Fintype V] [DecidableEq V]
    (R : Set V) (c : V → Fin 2) :
    (univ \ (BipartiteSplit.roots R c).toFinset).card = (univ \ R.toFinset).card := by
  have h₁ : Fintype.card {v : BipartiteSplit.Vertex c //
      v ∉ BipartiteSplit.roots R c} =
      (univ \ (BipartiteSplit.roots R c).toFinset).card :=
    Fintype.card_of_subtype _ (by simp)
  have h₂ : Fintype.card {v : V // v ∉ R} = (univ \ R.toFinset).card :=
    Fintype.card_of_subtype _ (by simp)
  rw [← h₁, ← h₂]
  exact BipartiteSplit.card_nonroots R c

theorem card_nonroots (D : RootedBipartiteData) (k : ℕ) :
    (univ \ roots D k).card = D.a + k * D.b := by
  calc
    (univ \ roots D k).card = (univ \ (rawRoots D k).toFinset).card :=
      card_split_nonroots (rawRoots D k) (color D k)
    _ = D.a + k * D.b := raw_a D k

theorem card_edges (D : RootedBipartiteData) (k : ℕ) :
    (graph D k).edgeFinset.card = (k + 1) * D.b + D.a := by
  rw [graph, BipartiteSplit.card_edgeFinset, raw_b]

theorem balanced (D : RootedBipartiteData) (k : ℕ) :
    BalancedUnion.HasDensity (univ \ roots D k).card (graph D k).edgeFinset.card
      (roots D k) univ (graph D k).edgeFinset := by
  have h := RootedAnchored.hasDensity_finset D.graph D.roots
    D.no_left D.no_right D.a_pos D.balanced k
  have h' := h.comap_equiv (BipartiteSplit.equiv (color D k))
  change BalancedUnion.HasDensity (univ \ roots D k).card (graph D k).edgeFinset.card
    (roots D k) univ (graph D k).edgeFinset
  rw [card_nonroots, card_edges]
  convert h' using 1
  · exact (raw_a D k).symm
  · exact (raw_b D k).symm
  · ext v
    simp only [roots, rawRoots, Set.mem_toFinset, BipartiteSplit.roots,
      Set.mem_preimage, BipartiteSplit.equiv_apply]
    exact Set.mem_toFinset
  · ext e
    simp only [graph, rawGraph, SimpleGraph.mem_edgeFinset, BipartiteSplit.graph]
    exact SimpleGraph.mem_edgeFinset

/-- All combinatorial data required to iterate anchored subdivisions. -/
def data (D : RootedBipartiteData) (k : ℕ) : RootedBipartiteData where
  Left := Left D k
  Right := Right D k
  instLeft := inferInstance
  instRight := inferInstance
  instDecLeft := inferInstance
  instDecRight := inferInstance
  graph := graph D k
  instAdj := fun _ _ => Classical.propDecidable _
  roots := roots D k
  no_left := BipartiteSplit.no_left_edges (rawGraph D k) (color D k) (color_ne D k)
  no_right := BipartiteSplit.no_right_edges (rawGraph D k) (color D k) (color_ne D k)
  connected := (BipartiteSplit.connected_iff _ _).mpr (raw_connected D k)
  no_isolated := BipartiteSplit.no_isolated _ _ (raw_no_isolated D k)
  roots_nonempty := by
    apply Set.toFinset_nonempty.mpr
    apply (BipartiteSplit.roots_nonempty_iff _ _).mpr
    exact ⟨.inr (.inl false), trivial⟩
  roots_independent := by
    simp only [roots, Set.coe_toFinset]
    exact BipartiteSplit.roots_independent _ _ _
      (RootedAnchored.rootSet_isIndepSet D.graph (D.roots : Set D.Vertex) k
        D.roots_independent)
  left_nonroot := by
    simpa only [roots, Set.mem_toFinset] using
      BipartiteSplit.nonroot_left (rawRoots D k) (color D k) (raw_nonroot_colors D k).1
  right_nonroot := by
    simpa only [roots, Set.mem_toFinset] using
      BipartiteSplit.nonroot_right (rawRoots D k) (color D k) (raw_nonroot_colors D k).2
  a_pos := by
    rw [card_nonroots]
    exact lt_of_lt_of_le D.a_pos (Nat.le_add_right _ _)
  a_le_b := by
    rw [card_nonroots, card_edges, Nat.add_mul, Nat.one_mul]
    omega
  balanced := balanced D k

@[simp] theorem data_a (D : RootedBipartiteData) (k : ℕ) :
    (data D k).a = D.a + k * D.b := card_nonroots D k

@[simp] theorem data_b (D : RootedBipartiteData) (k : ℕ) :
    (data D k).b = (k + 1) * D.b + D.a := card_edges D k

/-- Exact exponent arithmetic of the anchored step, with `k+1` edges per old edge. -/
theorem data_exponent (D : RootedBipartiteData) (k : ℕ) :
    (data D k).exponent = 1 + 1 / ((k : ℚ) + 3 - D.exponent) := by
  have hb : (D.b : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt D.b_pos
  have hden : (((k + 1) * D.b + D.a : ℕ) : ℚ) ≠ 0 := by
    have hpos : 0 < (k + 1) * D.b + D.a :=
      lt_of_lt_of_le D.a_pos (Nat.le_add_left _ _)
    exact_mod_cast Nat.ne_of_gt hpos
  rw [RootedBipartiteData.exponent, data_a, data_b]
  simp only [RootedBipartiteData.exponent, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at *
  field_simp
  ring_nf at *
  field_simp [hb] at *
  nlinarith

end Erdos571.FrameworkStep17
