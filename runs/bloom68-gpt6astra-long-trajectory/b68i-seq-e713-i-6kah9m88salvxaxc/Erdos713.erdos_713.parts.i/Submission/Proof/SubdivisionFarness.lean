import Submission.Proof.SubdivisionWitnesses
import Submission.Proof.SubdivisionRamsey
import Submission.Proof.SubdivisionCounting
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Physical light-edge cuts and Ramsey deletion distance
The quantifier in these lemmas is over every actual finite edge cut that destroys
all light `K_t`s. No clique-packing or farness hypothesis is assumed upstream.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
open Finset Fintype
namespace Subdivision
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

/-- The actual deleted pairs inside a host neighborhood. -/
def cutAt (F : Finset (Sym2 α)) (v : α) : Finset (Sym2 α) :=
  F.filter fun e => e.toFinset ⊆ G.neighborFinset v

variable {G}

/-- Every Ramsey-size neighborhood subset contains a physically deleted pair. -/
lemma ramsey_subset_contains_cut {t : ℕ} {U V : Finset α}
    (hUV : G.IsBipartiteWith (U : Set α) V)
    (hheavy : (heavy G t U).CliqueFree t)
    {F : Finset (Sym2 α)} (hfree : ((light G t U).deleteEdges F).CliqueFree t)
    {v : α} (hv : v ∈ V) {C : Finset α}
    (hC : C ∈ (G.neighborFinset v).powersetCard (ramseyBound t t)) :
    ∃ e ∈ F, e.toFinset ⊆ C := by
  classical
  obtain ⟨hCN, hcard⟩ := mem_powersetCard.1 hC
  have hCU : C ⊆ U := hCN.trans (G.isBipartiteWith_neighborFinset_subset' hUV hv)
  by_contra hnone
  rcases finite_ramsey (heavy G t U) t t C (by omega) with
    ⟨A, hAC, hA⟩ | ⟨A, hAC, hA⟩
  · exact hheavy A hA
  · apply hfree A
    refine ⟨?_, hA.card_eq⟩
    intro x hx y hy hxy
    have hxC := hAC hx
    have hyC := hAC hy
    have hnotH : ¬ (heavy G t U).Adj x y := (hA.isClique hx hy hxy).2
    have hpos : 0 < #(common G x y) := by
      apply card_pos.2
      exact ⟨v, (mem_common G).2 ⟨(G.mem_neighborFinset v x).1 (hCN hxC) |>.symm,
        (G.mem_neighborFinset v y).1 (hCN hyC) |>.symm⟩⟩
    have hlt : #(common G x y) < t.choose 2 := by
      by_contra! hge
      exact hnotH ⟨hxy, hCU hxC, hCU hyC, hge⟩
    apply SimpleGraph.deleteEdges_adj.2
    refine ⟨⟨hxy, hCU hxC, hCU hyC, hpos, hlt⟩, ?_⟩
    intro he
    apply hnone
    exact ⟨s(x,y), he, by simpa [Sym2.toFinset_mk_eq] using
      (show {x,y} ⊆ C from insert_subset_iff.2 ⟨hxC, singleton_subset_iff.2 hyC⟩)⟩

/-- Uniform per-root quadratic estimate, including roots below Ramsey degree. -/
lemma cutAt_square_bound {t : ℕ} (ht : 1 ≤ t) {U V : Finset α}
    (hUV : G.IsBipartiteWith (U : Set α) V)
    (hheavy : (heavy G t U).CliqueFree t) {F : Finset (Sym2 α)}
    (hF : F ⊆ (light G t U).edgeFinset)
    (hfree : ((light G t U).deleteEdges F).CliqueFree t)
    {v : α} (hv : v ∈ V) :
    (G.degree v : ℝ)^2 ≤ (ramseyBound t t : ℝ)^2 *
      (2 * #(cutAt G F v) + G.degree v) := by
  classical
  simpa only [G.card_neighborFinset_eq_degree] using
    pair_cover_square (G.neighborFinset v) (cutAt G F v) Sym2.toFinset
      (two_le_ramseyBound ht)
      (fun e he => ⟨(mem_filter.1 he).2,
        Sym2.card_toFinset_of_not_isDiag e
          ((light G t U).not_isDiag_of_mem_edgeFinset (hF (mem_filter.1 he).1))⟩)
      (fun C hC => by
        obtain ⟨e, heF, heC⟩ := ramsey_subset_contains_cut hUV hheavy hfree hv hC
        exact ⟨e, mem_filter.2 ⟨heF, heC.trans (mem_powersetCard.1 hC).1⟩, heC⟩)

/-- The same physical deleted light pair is charged at most `T-1` times. -/
lemma sum_cutAt_le {t : ℕ} {U V : Finset α} {F : Finset (Sym2 α)}
    (hF : F ⊆ (light G t U).edgeFinset) :
    ∑ v ∈ V, #(cutAt G F v) ≤ (t.choose 2 - 1) * F.card := by
  classical
  calc
    _ = ∑ e ∈ F, #(V.filter fun v => e.toFinset ⊆ G.neighborFinset v) := by
      simpa only [cutAt, bipartiteAbove, bipartiteBelow] using
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := V) (t := F) (fun v e => e.toFinset ⊆ G.neighborFinset v)
    _ ≤ ∑ _e ∈ F, (t.choose 2 - 1) := by
      apply sum_le_sum
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : (light G t U).Adj x y := (SimpleGraph.mem_edgeFinset).1 (hF he)
        have hsub : (V.filter fun v => s(x,y).toFinset ⊆ G.neighborFinset v) ⊆ common G x y := by
          intro v hv
          have hh := (mem_filter.1 hv).2
          have hx := hh (by simp [Sym2.toFinset_mk_eq] : x ∈ s(x,y).toFinset)
          have hy := hh (by simp [Sym2.toFinset_mk_eq] : y ∈ s(x,y).toFinset)
          exact (mem_common G).2 ⟨((G.mem_neighborFinset v x).1 hx).symm,
            ((G.mem_neighborFinset v y).1 hy).symm⟩
        exact (card_le_card hsub).trans (by have := hxy.2.2.2.2; omega)
    _ = _ := by simp [mul_comm]

/-- Summed physical deletion estimate with the actual host edge count. -/
lemma deletion_degree_bound {t : ℕ} (ht : 1 ≤ t) {U V : Finset α}
    (hUV : G.IsBipartiteWith (U : Set α) V)
    (hheavy : (heavy G t U).CliqueFree t) {F : Finset (Sym2 α)}
    (hF : F ⊆ (light G t U).edgeFinset)
    (hfree : ((light G t U).deleteEdges F).CliqueFree t) :
    ∑ v ∈ V, (G.degree v : ℝ)^2 ≤ (ramseyBound t t : ℝ)^2 *
      (2 * ((t.choose 2 - 1 : ℕ) : ℝ) * F.card + G.edgeFinset.card) := by
  have hdeg : (∑ v ∈ V, (G.degree v : ℝ)) = G.edgeFinset.card := by
    exact_mod_cast G.isBipartiteWith_sum_degrees_eq_card_edges' hUV
  have hcut : (∑ v ∈ V, (#(cutAt G F v) : ℝ)) ≤
      ((t.choose 2 - 1 : ℕ) : ℝ) * F.card := by exact_mod_cast sum_cutAt_le hF (V := V)
  calc
    _ ≤ ∑ v ∈ V, (ramseyBound t t : ℝ)^2 * (2 * #(cutAt G F v) + G.degree v) :=
      sum_le_sum (fun _ hv => cutAt_square_bound ht hUV hheavy hF hfree hv)
    _ = (ramseyBound t t : ℝ)^2 *
        (2 * (∑ v ∈ V, (#(cutAt G F v) : ℝ)) + ∑ v ∈ V, (G.degree v : ℝ)) := by
      simp only [mul_add, sum_add_distrib, mul_sum]
    _ ≤ _ := by
      rw [hdeg, mul_assoc (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hcut (show (0 : ℝ) ≤ 2 by norm_num)) (le_refl _)) (sq_nonneg _)

omit [DecidableEq α] in
/-- Cauchy-Schwarz on the named opposite shore, padded to the original order.
Isolated original vertices are not discarded from the right-hand side. -/
lemma edge_sq_le_order_mul_degree_sq {U V : Finset α}
    (hUV : G.IsBipartiteWith (U : Set α) V) :
    (G.edgeFinset.card : ℝ)^2 ≤ (Fintype.card α : ℝ) * ∑ v ∈ V, (G.degree v : ℝ)^2 := by
  have hdeg : (∑ v ∈ V, (G.degree v : ℝ)) = G.edgeFinset.card := by
    exact_mod_cast G.isBipartiteWith_sum_degrees_eq_card_edges' hUV
  have h := sum_mul_sq_le_sq_mul_sq V (fun v => (G.degree v : ℝ)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, mul_one, hdeg] at h
  apply h.trans
  rw [mul_comm]
  gcongr
  exact_mod_cast card_le_univ V

end Subdivision
