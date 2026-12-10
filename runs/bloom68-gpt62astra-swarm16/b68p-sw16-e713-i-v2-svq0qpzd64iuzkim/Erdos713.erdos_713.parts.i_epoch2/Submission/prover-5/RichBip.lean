/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjecturesUtil

/-!
# Bipartite extraction and degree pruning

A maximum cut keeps at least half of each vertex's incident edges. Peeling its
low-degree vertices then keeps at least a quarter of the original edges, with a
lower degree bound on the support. All graphs live on the original vertex type.
-/

namespace E713.RichBip

open Finset SimpleGraph

variable {V : Type*}

/-- All edges of `J` crossing the cut specified by the two-coloring `c`. -/
def cutGraph (J : SimpleGraph V) (c : V → Bool) : SimpleGraph V :=
  J ⊓ (completeGraph Bool).comap c

@[simp] theorem cutGraph_adj {J : SimpleGraph V} {c : V → Bool} {u v : V} :
    (cutGraph J c).Adj u v ↔ J.Adj u v ∧ c u ≠ c v := Iff.rfl

theorem cutGraph_le (J : SimpleGraph V) (c : V → Bool) : cutGraph J c ≤ J := inf_le_left

theorem cutGraph_isBipartite (J : SimpleGraph V) (c : V → Bool) : (cutGraph J c).IsBipartite :=
  ⟨Coloring.mk (finTwoEquiv.symm ∘ c) fun h ↦ finTwoEquiv.symm.injective.ne h.2⟩

private theorem edge_count_congr {G H : SimpleGraph V} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (h : G = H) : #G.edgeFinset = #H.edgeFinset := by
  subst H
  congr!

/-- Adjacency in an induced graph extended by isolated vertices to its old vertex type. -/
theorem spanningInduce_adj {G : SimpleGraph V} {s : Set V} {u v : V} :
    (G.induce s).spanningCoe.Adj u v ↔ G.Adj u v ∧ u ∈ s ∧ v ∈ s := by
  constructor
  · rintro ⟨_, x, y, h, rfl, rfl⟩
    exact ⟨h, x.property, y.property⟩
  · rintro ⟨h, hu, hv⟩
    exact ⟨h.ne, ⟨u, hu⟩, ⟨v, hv⟩, h, rfl, rfl⟩

private theorem spanningInduce_erase [DecidableEq V] (G : SimpleGraph V) (s : Finset V) (v : V) :
    (G.induce (↑(s.erase v) : Set V)).spanningCoe =
      (G.induce (s : Set V)).spanningCoe.deleteIncidenceSet v := by
  ext x y
  simp only [deleteIncidenceSet_adj, spanningInduce_adj, mem_coe, mem_erase]
  tauto

variable [Fintype V]

open scoped Classical in
private theorem delete_count (G : SimpleGraph V) (v : V) :
    #(G.deleteIncidenceSet v).edgeFinset + G.degree v = #G.edgeFinset := by
  rw [G.card_edgeFinset_deleteIncidenceSet]
  exact Nat.sub_add_cancel (G.degree_le_card_edgeFinset (v := v))

open scoped Classical in
/-- There is a cut retaining at least half of the edges at **every** vertex, and hence
at least half of the edges in total. The inequalities are exact, without floor division. -/
theorem exists_half_cut (J : SimpleGraph V) :
    ∃ c : V → Bool, (∀ v, J.degree v ≤ 2 * (cutGraph J c).degree v) ∧
      #J.edgeFinset ≤ 2 * #(cutGraph J c).edgeFinset := by
  classical
  obtain ⟨c, _, hmax⟩ := exists_max_image univ (fun c : V → Bool ↦ #(cutGraph J c).edgeFinset)
    univ_nonempty
  have hdeg (v : V) : J.degree v ≤ 2 * (cutGraph J c).degree v := by
    let f (w : V) := if w = v then !(c v) else c w
    have hdel : (cutGraph J f).deleteIncidenceSet v = (cutGraph J c).deleteIncidenceSet v := by
      ext x y
      simp only [deleteIncidenceSet_adj, cutGraph_adj]
      by_cases hx : x = v <;> by_cases hy : y = v <;> simp [f, hx, hy]
    have e₁ := delete_count (cutGraph J f) v
    have hdel' : #((cutGraph J f).deleteIncidenceSet v).edgeFinset =
        #((cutGraph J c).deleteIncidenceSet v).edgeFinset := edge_count_congr hdel
    rw [hdel'] at e₁
    have e₂ := delete_count (cutGraph J c) v
    have hmax' := hmax f (mem_univ f)
    have h₁ : (cutGraph J c).neighborFinset v =
        (J.neighborFinset v).filter fun w ↦ c v ≠ c w := by ext; simp
    have h₂ : (cutGraph J f).neighborFinset v =
        (J.neighborFinset v).filter fun w ↦ ¬ c v ≠ c w := by
      ext w
      by_cases hw : w = v
      · subst w; simp
      · simp only [mem_neighborFinset, cutGraph_adj, mem_filter, f, if_neg hw]
        cases c v <;> cases c w <;> simp
    have hpart := (J.neighborFinset v).card_filter_add_card_filter_not (fun w ↦ c v ≠ c w)
    rw [← h₁, ← h₂] at hpart
    simp only [card_neighborFinset_eq_degree] at hpart
    omega
  refine ⟨c, hdeg, ?_⟩
  have hs := sum_le_sum (s := univ) fun v _ ↦ hdeg v
  rw [← mul_sum, J.sum_degrees_eq_twice_card_edges,
    (cutGraph J c).sum_degrees_eq_twice_card_edges] at hs
  omega

open scoped Classical in
/-- Peel vertices of current degree less than `d`. The total edge loss is at most
`d` times the number of vertices peeled. The output retains *all* edges on `s`. -/
theorem exists_induced_prune (G : SimpleGraph V) (d : ℝ) :
    ∃ s : Finset V, let K := (G.induce (s : Set V)).spanningCoe
      (∀ v ∈ s, d ≤ K.degree v) ∧
        (#G.edgeFinset : ℝ) ≤ #K.edgeFinset + d * ((Fintype.card V : ℝ) - s.card) := by
  classical
  let H (s : Finset V) := (G.induce (s : Set V)).spanningCoe
  let score (s : Finset V) : ℝ := #(H s).edgeFinset - d * s.card
  have peel (t : Finset V) : ∃ s : Finset V,
      (∀ v ∈ s, d ≤ (H s).degree v) ∧ score t ≤ score s := by
    induction t using eraseInduction with
    | _ t ih =>
      by_cases h : ∀ v ∈ t, d ≤ (H t).degree v
      · exact ⟨t, h, le_rfl⟩
      push Not at h
      obtain ⟨v, hv, hlow⟩ := h
      obtain ⟨s, hs, hscore⟩ := ih v hv
      refine ⟨s, hs, le_trans ?_ hscore⟩
      have he : #(H (t.erase v)).edgeFinset + (H t).degree v = #(H t).edgeFinset := by
        rw [edge_count_congr (spanningInduce_erase G t v)]
        convert! delete_count (H t) v
      have he' : (#(H (t.erase v)).edgeFinset : ℝ) + (H t).degree v = #(H t).edgeFinset := by
        exact_mod_cast he
      have hc : ((t.erase v).card : ℝ) + 1 = t.card := by exact_mod_cast card_erase_add_one hv
      dsimp only [score]
      rw [← hc, mul_add, mul_one]
      linarith only [he', hlow]
  obtain ⟨s, hs, hscore⟩ := peel univ
  refine ⟨s, hs, ?_⟩
  have hu : H univ = G := (G.spanningCoe_induce_eq_self _).2 (by simp)
  dsimp only [score] at hscore
  rw [edge_count_congr hu, card_univ] at hscore
  change (#G.edgeFinset : ℝ) ≤ #(H s).edgeFinset + d * _
  linarith only [hscore]

open scoped Classical in
/-- Certificate for a cut `B` of `J` and a quarter-edge core `K` induced in `B`.
The lower bound is a real quotient, not truncated natural-number division. -/
structure RichPair (J B K : SimpleGraph V) : Prop where
  cut : ∃ c : V → Bool, B = cutGraph J c
  half_degree : ∀ v, J.degree v ≤ 2 * B.degree v
  half : #J.edgeFinset ≤ 2 * #B.edgeFinset
  induced : K = (B.induce K.support).spanningCoe
  quarter : #J.edgeFinset ≤ 4 * #K.edgeFinset
  degree_lower : ∀ v ∈ K.support, (#J.edgeFinset : ℝ) / (4 * Fintype.card V) ≤ K.degree v

namespace RichPair

variable {J B K : SimpleGraph V} (h : RichPair J B K)

include h

theorem cut_le : B ≤ J := by
  obtain ⟨c, rfl⟩ := h.cut
  exact cutGraph_le J c

theorem cut_bipartite : B.IsBipartite := by
  obtain ⟨c, rfl⟩ := h.cut
  exact cutGraph_isBipartite J c

theorem le_cut : K ≤ B := h.induced.le.trans (B.spanningCoe_induce_le K.support)

theorem le : K ≤ J := h.le_cut.trans h.cut_le

theorem bipartite : K.IsBipartite := Colorable.mono_left h.le_cut h.cut_bipartite

open scoped Classical in
theorem maxDegree_le : K.maxDegree ≤ J.maxDegree :=
  K.maxDegree_le_of_forall_degree_le _ fun v ↦
    (K.degree_le_of_le (v := v) h.le).trans (J.degree_le_maxDegree v)

open scoped Classical in
theorem edges_pos (hJ : 0 < #J.edgeFinset) : 0 < #K.edgeFinset := by
  have := h.quarter
  omega

open scoped Classical in
theorem support_nonempty (hJ : 0 < #J.edgeFinset) : K.support.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun he ↦
    (K.edgeFinset_nonempty.mp (card_pos.mp (h.edges_pos hJ))) (K.support_eq_bot_iff.mp he)

open scoped Classical in
/-- Removing the isolates gives the same lower bound for the actual minimum degree. -/
theorem minDegree_on_support (hJ : 0 < #J.edgeFinset) :
    (#J.edgeFinset : ℝ) / (4 * Fintype.card V) ≤ (K.induce K.support).minDegree := by
  have : Nonempty K.support := (h.support_nonempty hJ).to_subtype
  obtain ⟨v, hv⟩ := (K.induce K.support).exists_minimal_degree_vertex
  rw [hv, K.degree_induce_support]
  exact h.degree_lower v v.property

open scoped Classical in
/-- A density estimate `d * n ≤ |E(J)|` gives degree at least `d / 4` on the core. -/
theorem degree_lower_of_density {d : ℝ} (hd : d * Fintype.card V ≤ #J.edgeFinset)
    {v : V} (hv : v ∈ K.support) : d / 4 ≤ K.degree v := by
  have : Nonempty V := ⟨v⟩
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  apply le_trans ?_ (h.degree_lower v hv)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hd]

end RichPair

open scoped Classical in
/-- Extract a half-edge bipartite cut and then its induced, quarter-edge core. There
is no density or nonemptiness assumption; `RichPair.edges_pos` makes the core
nontrivial as soon as the input has an edge. -/
theorem exists_rich_pair (J : SimpleGraph V) : ∃ B K : SimpleGraph V, RichPair J B K := by
  classical
  obtain ⟨c, hcutDeg, hhalf⟩ := exists_half_cut J
  let B := cutGraph J c
  let d : ℝ := (#J.edgeFinset : ℝ) / (4 * Fintype.card V)
  obtain ⟨s, hdeg, hret⟩ := exists_induced_prune B d
  let K := (B.induce (s : Set V)).spanningCoe
  have hs : K.support ⊆ (s : Set V) := by
    rintro v ⟨w, hvw⟩
    exact (spanningInduce_adj.mp hvw).2.1
  refine ⟨B, K, ⟨c, rfl⟩, hcutDeg, hhalf, ?_, ?_, ?_⟩
  · ext v w
    constructor
    · intro hvw
      exact spanningInduce_adj.mpr
        ⟨(spanningInduce_adj.mp hvw).1, hvw.left_mem_support, hvw.right_mem_support⟩
    · intro hvw
      obtain ⟨hb, hv, hw⟩ := spanningInduce_adj.mp hvw
      exact spanningInduce_adj.mpr ⟨hb, hs hv, hs hw⟩
  · have hd : 0 ≤ d := by dsimp [d]; positivity
    have hcap : d * Fintype.card V ≤ (#J.edgeFinset : ℝ) / 4 := by
      by_cases hn : (Fintype.card V : ℝ) = 0
      · rw [hn, mul_zero]
        positivity
      · dsimp [d]
        rw [← div_div, div_mul_cancel₀ _ hn]
    have hloss : (#B.edgeFinset : ℝ) ≤ #K.edgeFinset + d * Fintype.card V :=
      hret.trans (add_le_add_right (mul_le_mul_of_nonneg_left (by simp) hd) _)
    have hhalf' : (#J.edgeFinset : ℝ) ≤ 2 * #B.edgeFinset := by exact_mod_cast hhalf
    have hquarter : (#J.edgeFinset : ℝ) ≤ 4 * #K.edgeFinset := by
      linarith only [hloss, hcap, hhalf']
    norm_cast at hquarter
    convert! hquarter
  · intro v hv
    convert! hdeg v (hs hv)

open scoped Classical in
/-- If `J` consists of an active fraction `ρ` of a nonempty host `G`'s edges, all
edges of `K` are active. Both lower bounds transfer with coefficient `ρ / 4`,
and the maximum degree is bounded by the host's. -/
theorem exists_of_fraction {G J : SimpleGraph V} (hJG : J ≤ G) {ρ : ℝ} (hρ : 0 < ρ)
    (hG : 0 < #G.edgeFinset) (hactive : ρ * #G.edgeFinset ≤ #J.edgeFinset) :
    ∃ B K : SimpleGraph V, RichPair J B K ∧ 0 < #K.edgeFinset ∧ K.maxDegree ≤ G.maxDegree ∧
      ρ * #G.edgeFinset / 4 ≤ #K.edgeFinset ∧
      ∀ v ∈ K.support, ρ * #G.edgeFinset / (4 * Fintype.card V) ≤ K.degree v := by
  classical
  obtain ⟨B, K, h⟩ := exists_rich_pair J
  have hJ : 0 < #J.edgeFinset := by
    exact_mod_cast (mul_pos hρ (Nat.cast_pos.mpr hG)).trans_le hactive
  have hmax := J.maxDegree_le_of_forall_degree_le G.maxDegree fun v ↦
    (J.degree_le_of_le (v := v) hJG).trans (G.degree_le_maxDegree v)
  refine ⟨B, K, h, h.edges_pos hJ, h.maxDegree_le.trans hmax, ?_, ?_⟩
  · have hq : (#J.edgeFinset : ℝ) ≤ 4 * #K.edgeFinset := by exact_mod_cast h.quarter
    linarith only [hactive, hq]
  · intro v hv
    exact (div_le_div_of_nonneg_right hactive (by positivity)).trans (h.degree_lower v hv)

end E713.RichBip
