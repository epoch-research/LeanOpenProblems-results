import Submission.RootedGraph
import Submission.ExtremalBounds

/-!
# The rooted edge and its star powers

The rooted edge is the base of the realizability construction: it has one root,
one nonroot, one edge, and density one. Its powers are stars. An explicit copy
built from distinct neighbors gives the usual linear extremal upper bound.
-/

namespace Erdos571Proof

open SimpleGraph
open scoped BigOperators

/-- The single rooted edge, with its left endpoint designated as the root. -/
def baseRooted : RootedGraph Unit Unit where
  graph := completeBipartiteGraph Unit Unit
  root_independent := by simp

/-- The standard Boolean bipartition of the rooted edge. -/
def baseRooted_bicoloring : baseRooted.Bicoloring :=
  CompleteBipartiteGraph.bicoloring Unit Unit

@[simp]
theorem baseRooted_card_nonroots : Fintype.card Unit = 1 := rfl

@[simp]
theorem baseRooted_adj (x y : Unit ⊕ Unit) :
    baseRooted.graph.Adj x y ↔ (completeBipartiteGraph Unit Unit).Adj x y := Iff.rfl

theorem baseRooted_connected : baseRooted.graph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl (), ?_⟩
  rintro (⟨⟩ | ⟨⟩)
  · exact SimpleGraph.Reachable.refl _
  · exact (show baseRooted.graph.Adj (.inl ()) (.inr ()) by simp).reachable

theorem baseRooted_isBipartite : baseRooted.graph.IsBipartite :=
  baseRooted.isBipartite_iff_nonempty_bicoloring.mpr ⟨baseRooted_bicoloring⟩

@[simp]
theorem baseRooted_edgeCount : baseRooted.edgeCount = 1 := by
  classical
  rw [RootedGraph.edgeCount_eq_card_edgeFinset]
  have h : baseRooted.graph.edgeFinset = {s(Sum.inl (), Sum.inr ())} := by
    ext e
    rcases e with ⟨x, y⟩
    rcases x with ⟨⟩ | ⟨⟩ <;> rcases y with ⟨⟩ | ⟨⟩ <;> simp
  rw [h, Finset.card_singleton]

theorem baseRooted_balanced : baseRooted.Balanced := by
  classical
  intro S
  by_cases h : () ∈ S
  · have hS : S = Finset.univ := by
      ext u
      cases u
      simp [h]
    rw [hS, baseRooted.incidentCount_univ]
    simp
  · have hS : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u
      cases u
      exact h
    simp [hS]

/-- The `t`-th rooted power is exactly the star with `t` leaves. -/
theorem baseRooted_power_graph (t : ℕ) :
    (baseRooted.power t).graph = completeBipartiteGraph Unit (Fin t × Unit) := by
  ext x y
  rcases x with r | ⟨i, u⟩ <;> rcases y with s | ⟨j, v⟩ <;> simp

/-- Distinct neighbors of a vertex give an ordinary copy of a star. No
nonadjacency among the chosen neighbors is required. -/
def baseRooted_powerCopyOfNeighbors {V : Type*} (G : SimpleGraph V) {t : ℕ}
    (v : V) (f : Fin t ↪ G.neighborSet v) : Copy (baseRooted.power t).graph G where
  toHom := {
    toFun := Sum.elim (fun _ => v) (fun p => (f p.1).val)
    map_rel' := by
      rintro (r | ⟨i, u⟩) (s | ⟨j, w⟩) h
      · exact h.elim
      · exact (f j).property
      · exact (f i).property.symm
      · simp at h }
  injective' := by
    rintro (⟨⟩ | ⟨i, ⟨⟩⟩) (⟨⟩ | ⟨j, ⟨⟩⟩) h
    · rfl
    · exact ((f j).property.ne h).elim
    · exact ((f i).property.ne h.symm).elim
    · have hij : i = j := f.injective (Subtype.ext h)
      subst j
      rfl

/-- A star-free finite graph has degree strictly below the number of leaves. -/
theorem degree_lt_of_baseRooted_power_free {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (hfree : (baseRooted.power t).graph.Free G) (v : V) : G.degree v < t := by
  classical
  by_contra h
  have hcard : Fintype.card (Fin t) ≤ Fintype.card (G.neighborSet v) := by
    simpa only [Fintype.card_fin, G.card_neighborSet_eq_degree] using (Nat.le_of_not_gt h)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact hfree ⟨baseRooted_powerCopyOfNeighbors G v f⟩

/-- The integral degree-sum bound for a star-free graph. -/
theorem two_mul_card_edges_le_of_baseRooted_power_free {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (hfree : (baseRooted.power t).graph.Free G) :
    2 * G.edgeFinset.card ≤ (t - 1) * Fintype.card V := by
  classical
  calc
    2 * G.edgeFinset.card = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _v : V, (t - 1) := Finset.sum_le_sum fun v _ =>
      Nat.le_sub_one_of_lt (degree_lt_of_baseRooted_power_free G hfree v)
    _ = (t - 1) * Fintype.card V := by simp [Nat.mul_comm]

/-- The real-valued form of the sharp elementary star upper bound. -/
theorem card_edges_le_of_baseRooted_power_free {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (hfree : (baseRooted.power t).graph.Free G) :
    (G.edgeFinset.card : ℝ) ≤ ((t - 1 : ℕ) : ℝ) * Fintype.card V / 2 := by
  have h := two_mul_card_edges_le_of_baseRooted_power_free G hfree
  have h' : 2 * (G.edgeFinset.card : ℝ) ≤ ((t - 1 : ℕ) : ℝ) * Fintype.card V := by
    exact_mod_cast h
  linarith

/-- Every nontrivial star power has a positive, global linear upper bound. -/
theorem baseRooted_power_hasExtremalUpper {t : ℕ} (ht : 2 ≤ t) :
    HasExtremalUpper (baseRooted.power t).graph 1 := by
  have htp : 0 < t - 1 := by omega
  refine ⟨((t - 1 : ℕ) : ℝ) / 2, by positivity, ?_⟩
  intro n
  have h := (extremalNumber_le_iff_of_nonneg (V := Fin n)
    (baseRooted.power t).graph
    (show (0 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) * n / 2 by positivity)).mpr (by
      intro G instG hfree
      simpa only [Fintype.card_fin] using card_edges_le_of_baseRooted_power_free G hfree)
  simpa only [Fintype.card_fin, Real.rpow_one, div_mul_eq_mul_div] using h

end Erdos571Proof
