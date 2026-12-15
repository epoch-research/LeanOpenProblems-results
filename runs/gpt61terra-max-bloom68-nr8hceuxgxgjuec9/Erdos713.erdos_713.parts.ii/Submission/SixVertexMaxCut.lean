import Mathlib

/-!
# Every graph has a bipartite subgraph with at least half its edges

This is the elementary max-cut lemma, proved by averaging over all Boolean
vertex colorings.  Toggling one endpoint of an edge pairs colorings where the
edge is cut with colorings where it is not cut.
-/

open SimpleGraph
open scoped BigOperators

namespace Erdos713SixVertexMaxCut

variable {V : Type*} [DecidableEq V]

/-- Reverse one vertex's Boolean color. -/
def flip (u : V) (f : V → Bool) : V → Bool := Function.update f u (! f u)

theorem flip_involutive (u : V) : Function.Involutive (flip u) := by
  intro f
  funext v
  by_cases h : v = u
  · subst v
    simp [flip]
  · simp [flip, Function.update_of_ne h]

/-- Toggling the first endpoint interchanges the two coloring conditions. -/
theorem flip_same_iff (u v : V) (h : u ≠ v) (f : V → Bool) :
    flip u f u = flip u f v ↔ f u ≠ f v := by
  have hu : flip u f u = ! f u := by simp [flip]
  have hv : flip u f v = f v := by simp [flip, Function.update_of_ne h.symm]
  rw [hu, hv]
  cases h1 : f u <;> cases h2 : f v <;> simp_all

/-- The involution viewed as a permutation of colorings. -/
def flipEquiv (u : V) : (V → Bool) ≃ (V → Bool) where
  toFun := flip u
  invFun := flip u
  left_inv := flip_involutive u
  right_inv := flip_involutive u

variable [Fintype V]

open scoped Classical in
/-- Exactly half of all Boolean colorings separate any two distinct vertices,
without dividing the cardinality by two. -/
theorem twice_colorings_separating (u v : V) (hne : u ≠ v) :
    2 * (∑ f : V → Bool, if f u ≠ f v then 1 else 0 : ℕ) =
      Fintype.card (V → Bool) := by
  classical
  have heq : (∑ f : V → Bool, if f u ≠ f v then 1 else 0 : ℕ) =
      ∑ f : V → Bool, if f u = f v then 1 else 0 := by
    calc
      _ = ∑ f : V → Bool, if flip u f u = flip u f v then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro f _
        simp only [flip_same_iff u v hne f]
      _ = ∑ f : V → Bool, if f u = f v then 1 else 0 :=
        (flipEquiv u).sum_comp (fun f => if f u = f v then (1 : ℕ) else 0)
  have hsum : (∑ f : V → Bool, if f u ≠ f v then 1 else 0 : ℕ) +
      (∑ f : V → Bool, if f u = f v then 1 else 0) = Fintype.card (V → Bool) := by
    calc
      _ = ∑ f : V → Bool,
          ((if f u ≠ f v then 1 else 0 : ℕ) + (if f u = f v then 1 else 0)) := by
        rw [Finset.sum_add_distrib]
      _ = ∑ _f : V → Bool, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro f _
        by_cases h : f u = f v <;> simp [h]
      _ = Fintype.card (V → Bool) := by simp
  omega

/-- Edges whose endpoints have opposite colors. -/
def cutGraph (G : SimpleGraph V) (f : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ f u ≠ f v
  symm.symm := by intro u v h; exact ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl := by intro u h; exact h.2 rfl

omit [DecidableEq V] [Fintype V] in
theorem cutGraph_le (G : SimpleGraph V) (f : V → Bool) : cutGraph G f ≤ G :=
  fun _ _ h => h.1

omit [DecidableEq V] [Fintype V] in
theorem cutGraph_bipartite (G : SimpleGraph V) (f : V → Bool) :
    (cutGraph G f).IsBipartite := by
  apply isBipartite_iff_exists_isBipartiteWith.mpr
  let s : Set V := {v | f v = true}
  refine ⟨s, sᶜ, ?_⟩
  refine ⟨Set.disjoint_left.mpr (by intro x hx hx'; exact hx' hx), ?_⟩
  intro u v h
  have hn : f u ≠ f v := h.2
  cases hu : f u <;> cases hv : f v <;> simp_all [s]

/-- An unordered edge is cut when its two Boolean labels differ. -/
def bichromatic (f : V → Bool) (e : Sym2 V) : Prop := ¬ (e.map f).IsDiag

omit [DecidableEq V] [Fintype V] in
@[simp] theorem bichromatic_mk (f : V → Bool) (u v : V) :
    bichromatic f s(u, v) ↔ f u ≠ f v := by simp [bichromatic]

open scoped Classical in
omit [DecidableEq V] in
/-- The cut edge set is a filter of the original edge set. -/
theorem cutGraph_edgeFinset (G : SimpleGraph V) (f : V → Bool) :
    (cutGraph G f).edgeFinset = G.edgeFinset.filter (bichromatic f) := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, bichromatic_mk]
    rfl

open scoped Classical in
/-- The sum of cut sizes over colorings is half the number of colorings times
the number of graph edges. -/
theorem sum_twice_cut_sizes (G : SimpleGraph V) :
    (∑ f : V → Bool, 2 * (cutGraph G f).edgeFinset.card) =
      Fintype.card (V → Bool) * G.edgeFinset.card := by
  classical
  have hpoint (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      2 * (∑ f : V → Bool, if bichromatic f e then 1 else 0 : ℕ) =
        Fintype.card (V → Bool) := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : G.Adj u v := by simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      simpa only [bichromatic_mk] using twice_colorings_separating u v huv.ne
  calc
    (∑ f : V → Bool, 2 * (cutGraph G f).edgeFinset.card) =
        ∑ f : V → Bool, ∑ e ∈ G.edgeFinset, 2 * (if bichromatic f e then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro f _
      rw [cutGraph_edgeFinset, Finset.card_filter, Finset.mul_sum]
    _ = ∑ e ∈ G.edgeFinset, ∑ f : V → Bool, 2 * (if bichromatic f e then 1 else 0) :=
      Finset.sum_comm
    _ = ∑ _e ∈ G.edgeFinset, Fintype.card (V → Bool) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.mul_sum]
      exact hpoint e he
    _ = Fintype.card (V → Bool) * G.edgeFinset.card := by simp [mul_comm]

open scoped Classical in
/-- A graph has a bipartite spanning subgraph with at least half its edges. -/
theorem exists_bipartite_subgraph_half (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ G.edgeFinset.card ≤ 2 * H.edgeFinset.card := by
  classical
  have hsum : (∑ _f : V → Bool, G.edgeFinset.card) =
      ∑ f : V → Bool, 2 * (cutGraph G f).edgeFinset.card := by
    rw [sum_twice_cut_sizes]
    simp
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨f, _, hf⟩ := Finset.exists_le_of_sum_le hne hsum.le
  exact ⟨cutGraph G f, cutGraph_le G f, cutGraph_bipartite G f, hf⟩

end Erdos713SixVertexMaxCut
