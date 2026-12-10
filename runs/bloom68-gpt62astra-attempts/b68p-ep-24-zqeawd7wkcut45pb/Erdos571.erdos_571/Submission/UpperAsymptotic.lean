import Submission.Pattern

/-! # Transferring ordered upper bounds to arbitrary hosts

Over all Boolean colorings of a finite graph, each edge crosses exactly half the cuts.
In particular there is a properly colored spanning subgraph with at least half the edges.
-/

namespace E571
open Finset SimpleGraph
open scoped Classical

variable {V E W : Type}

/-- Keep just those edges whose endpoints have different colors. -/
private def cut (G : SimpleGraph W) (c : W → Bool) : SimpleGraph W :=
  G ⊓ (⊤ : SimpleGraph Bool).comap c

/-- Flipping the color at `x` pairs colorings which separate `x, y` with those which do not. -/
private theorem count_separating [Fintype W] {x y : W} (hxy : x ≠ y) :
    2 * #{c : W → Bool | c x ≠ c y} = Fintype.card (W → Bool) := by
  let flip (c : W → Bool) (w : W) := if w = x then !(c w) else c w
  have hinv : Function.Involutive flip := by
    intro c
    funext w
    by_cases hw : w = x <;> simp [flip, hw]
  have hcard : #{c : W → Bool | c x ≠ c y} = #{c : W → Bool | ¬ (c x ≠ c y)} := by
    apply card_bijective flip hinv.bijective
    intro c
    cases hx : c x <;> cases hy : c y <;> simp [flip, hxy.symm, hx, hy]
  simpa only [← hcard, ← two_mul, card_univ] using
    (card_filter_add_card_filter_not (s := univ) (fun c : W → Bool => c x ≠ c y))

/-- Averaging the cut sizes over all Boolean colorings. -/
private theorem exists_large_cut [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    ∃ c : W → Bool, #G.edgeFinset ≤ 2 * #(cut G c).edgeFinset := by
  let R (c : W → Bool) (e : Sym2 W) := e ∈ (cut G c).edgeFinset
  have hrow (c : W → Bool) : G.edgeFinset.bipartiteAbove R c = (cut G c).edgeFinset := by
    ext e
    rw [mem_bipartiteAbove]
    exact and_iff_right_of_imp (fun he => edgeFinset_mono (show cut G c ≤ G from inf_le_left) he)
  have hcol (e : Sym2 W) (he : e ∈ G.edgeFinset) :
      2 * #(univ.bipartiteBelow R e) = Fintype.card (W → Bool) := by
    induction e using Sym2.inductionOn with | hf x y
    have hxy : G.Adj x y := (mem_edgeSet G).mp (mem_edgeFinset.mp he)
    have hf : univ.bipartiteBelow R s(x,y) = univ.filter (fun c : W → Bool => c x ≠ c y) := by
      ext c
      rw [mem_bipartiteBelow R, mem_filter]
      simp only [mem_univ, true_and]
      change s(x,y) ∈ (cut G c).edgeFinset ↔ _
      rw [mem_edgeFinset, mem_edgeSet]
      exact and_iff_right hxy
    rw [hf]
    exact count_separating hxy.ne
  have hav : (∑ c : W → Bool, 2 * #(cut G c).edgeFinset) = ∑ _ : W → Bool, #G.edgeFinset := calc
    _ = 2 * ∑ c : W → Bool, #(G.edgeFinset.bipartiteAbove R c) := by simp_rw [hrow, mul_sum]
    _ = ∑ e ∈ G.edgeFinset, 2 * #(univ.bipartiteBelow R e) := by
      rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, mul_sum]
    _ = ∑ _ ∈ G.edgeFinset, Fintype.card (W → Bool) := sum_congr rfl hcol
    _ = _ := by simp [mul_comm]
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty hav.ge
  exact ⟨c, hc⟩

/-- An ordered occurrence in a colored graph gives an ordinary (not necessarily induced) copy. -/
private theorem occ_isContained {P : Pat V E} {G : SimpleGraph W} {c : W → Bool}
    (h : P.Occ G c) : P.graph ⊑ G := by
  obtain ⟨f, _, _, hf⟩ := h
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  intro x y hxy
  obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := P.adj_graph.mp hxy
  · exact hf e
  · exact (hf e).symm

/-- An ordered upper bound gives an ordinary extremal bound, with at most a factor of two loss. -/
theorem Pat.upperBigO (P : Pat V E) (γ : ℝ) (h : P.Upper γ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (SimpleGraph.extremalNumber n P.graph : ℝ))
      (fun n : ℕ => (n : ℝ) ^ γ) := by
  obtain ⟨C, hC, hbound⟩ := h
  apply Asymptotics.IsBigO.of_bound (2 * C)
  refine Filter.Eventually.of_forall fun n => ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg P.graph (by positivity)]
  intro G _ hfree
  obtain ⟨c, hc⟩ := exists_large_cut G
  have hle : cut G c ≤ G := inf_le_left
  have hproper : Proper (cut G c) c := fun _ _ hxy => hxy.2
  have hcut := hbound (Fin n) (cut G c) c hproper
    (fun ho => hfree ((occ_isContained ho).trans_le hle))
  calc
    (#G.edgeFinset : ℝ) ≤ 2 * (#(cut G c).edgeFinset : ℝ) := by exact_mod_cast hc
    _ ≤ 2 * (C * (Fintype.card (Fin n) : ℝ) ^ γ) := mul_le_mul_of_nonneg_left hcut (by norm_num)
    _ = _ := (mul_assoc ..).symm

/-- The two sides of the pattern give a proper coloring of its graph. -/
theorem Pat.isBipartite (P : Pat V E) : P.graph.IsBipartite := by
  refine ⟨Coloring.mk (fun x => finTwoEquiv.symm (P.side x)) ?_⟩
  intro x y hxy
  apply finTwoEquiv.symm.injective.ne
  obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := P.adj_graph.mp hxy <;> simp [P.sl, P.sr]

end E571
