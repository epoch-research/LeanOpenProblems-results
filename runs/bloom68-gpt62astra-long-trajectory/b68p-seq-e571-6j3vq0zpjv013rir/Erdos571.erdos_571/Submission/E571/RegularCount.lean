import Submission.E571.Interfaces

/-! # Directed incidence counts for almost-regularization

All vertex sets live in one ambient type. On a single set the incidence count
is twice the number of induced edges. -/

namespace E571.Regular
open Finset SimpleGraph

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree into a prescribed set, whether or not the vertex belongs to it. -/
def degIn (T : Finset V) (x : V) : ℕ := (T.filter (G.Adj x)).card

/-- Number of ordered incidences from `S` to `T`, in `ℝ` for density comparisons. -/
def mass (S T : Finset V) : ℝ := ∑ x ∈ S, (degIn G T x : ℝ)

@[simp] lemma mass_empty (T : Finset V) : mass G ∅ T = 0 := by simp [mass]

lemma mass_nonneg (S T : Finset V) : 0 ≤ mass G S T := by unfold mass; positivity

lemma mass_comm (S T : Finset V) : mass G S T = mass G T S := by
  unfold mass
  norm_cast
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s := S) (t := T)
  unfold bipartiteAbove bipartiteBelow at h
  simpa only [degIn, G.adj_comm] using h

lemma degIn_mono {T T' : Finset V} (h : T ⊆ T') (x : V) : degIn G T x ≤ degIn G T' x :=
  card_le_card (filter_subset_filter _ h)

lemma mass_mono {S S' T T' : Finset V} (hS : S ⊆ S') (hT : T ⊆ T') :
    mass G S T ≤ mass G S' T' := by
  calc mass G S T ≤ mass G S T' := sum_le_sum fun x _ => by exact_mod_cast degIn_mono G hT x
       _ ≤ mass G S' T' := sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)

lemma mass_univ [Fintype V] : mass G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  unfold mass degIn
  simp_rw [← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

open scoped Classical in
lemma degree_induce [Fintype V] (B : Finset V) (x : B) :
    (G.induce (B : Set V)).degree x = degIn G B x := by
  classical
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  change (univ.filter (fun v : B => G.Adj x v)).card = (B.filter (G.Adj x)).card
  rw [univ_eq_attach, filter_attach, card_map, card_attach]

/-- Removing `S` costs at most twice the one-sided incidence count of `S`. -/
lemma mass_remove [DecidableEq V] {S A : Finset V} (hS : S ⊆ A) :
    mass G A A ≤ mass G (A \ S) (A \ S) + 2 * mass G S A := by
  have split (T : Finset V) : mass G (A \ S) T + mass G S T = mass G A T := sum_sdiff hS
  have h₁ := split A
  have h₂ := split (A \ S)
  rw [mass_comm G A (A \ S)] at h₂
  linarith [mass_mono G (S := S) Subset.rfl (sdiff_subset : A \ S ⊆ A)]

/-- In particular, erasing one vertex costs at most twice its current degree. -/
lemma mass_erase [DecidableEq V] {B : Finset V} {x : V} (hx : x ∈ B) :
    mass G B B ≤ mass G (B.erase x) (B.erase x) + 2 * degIn G B x := by
  simpa [sdiff_singleton_eq_erase, mass] using mass_remove G (singleton_subset_iff.mpr hx)

/-- Deterministic averaging: an `l`-set carrying at least its proportional
share of an arbitrary weight. Induct by discarding a lightest element. -/
lemma proportional_subset (A : Finset V) (w : V → ℝ) (l : ℕ) (hl : l ≤ A.card) :
    ∃ T ⊆ A, T.card = l ∧ (l : ℝ) * (∑ x ∈ A, w x) ≤ A.card * ∑ x ∈ T, w x := by
  classical
  induction A using Finset.induction_on_min_value w with
  | empty => exact ⟨∅, Subset.rfl, by simpa [eq_comm] using hl, by simp⟩
  | insert a A ha hmin ih =>
    by_cases h : l ≤ A.card
    · obtain ⟨T,hT,hc,hs⟩ := ih h
      have hlow := T.card_nsmul_le_sum w (w a) fun x hx => hmin x (hT hx)
      rw [nsmul_eq_mul, hc] at hlow
      refine ⟨T,hT.trans (subset_insert _ _),hc,?_⟩
      rw [sum_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      linarith
    · have hc : (insert a A).card = l := by rw [card_insert_of_notMem ha] at hl ⊢; omega
      exact ⟨_, Subset.rfl, hc, by rw [hc]⟩

end E571.Regular
