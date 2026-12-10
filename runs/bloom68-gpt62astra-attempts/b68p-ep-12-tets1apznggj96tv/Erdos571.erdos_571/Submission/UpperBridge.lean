import Submission.LightLayoutEmbedding
import Submission.LightLayoutThinning

/-!
# From colored hosts to an extremal number bound

Color-coding the two endpoints of each edge produces a properly colored spanning
subgraph with at least a quarter of the original edges. Thus a bound for colored
hosts costs only a constant factor when applied to arbitrary hosts.
-/

namespace E571.Shape

open SimpleGraph

/-- The two distinguished sides give a proper two-coloring. -/
theorem bipartite (H : Shape) : H.graph.IsBipartite :=
  ⟨Coloring.mk (finTwoEquiv.symm ∘ H.col)
    (fun hab => finTwoEquiv.symm.injective.ne (LightLayoutAux.proper_colors H hab))⟩

private def cut {W : Type} (G : SimpleGraph W) (c : W → Bool) : SimpleGraph W :=
  G ⊓ SimpleGraph.comap c ⊤

open scoped Classical in
/-- Choose one ordering of each unordered edge. Every edge agreeing with the
positional coloring belongs to the cut, with no multiplicity from orientations. -/
private theorem exists_large_cut {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    ∃ c : W → Bool, G.edgeFinset.card ≤ 4 * (cut G c).edgeFinset.card := by
  let r (e : Sym2 W) (b : Bool) : W := if b then e.out.2 else e.out.1
  have pair (e : Sym2 W) : s(r e false, r e true) = e := e.out_eq
  have adj (e : Sym2 W) (he : e ∈ G.edgeFinset) : G.Adj (r e false) (r e true) := by
    apply G.mem_edgeSet.mp
    rw [pair]
    exact mem_edgeFinset.mp he
  obtain ⟨c, S, hS, hcard, hc⟩ := LightLayoutAux.color_code G.edgeFinset r
    (fun e he => Bool.injective_iff.mpr (adj e he).ne)
  have hsub : S ⊆ (cut G c).edgeFinset := by
    intro e he
    apply mem_edgeFinset.mpr
    rw [← pair e]
    apply (cut G c).mem_edgeSet.mpr
    refine ⟨adj e (hS he), ?_⟩
    change c (r e false) ≠ c (r e true)
    simp [hc e he]
  refine ⟨c, le_trans ?_ (Nat.mul_le_mul_left 4 (Finset.card_le_card hsub))⟩
  simpa only [Fintype.card_bool, Nat.reducePow] using hcard

/-- The bound for properly colored hosts gives the same exponent for the usual
extremal number. -/
theorem extremal_upper (H : Shape) {x : ℝ} (h : H.Upper x) :
    (fun n : ℕ => (extremalNumber n H.graph : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 + x)) := by
  classical
  obtain ⟨C, hC, hup⟩ := h
  apply Asymptotics.IsBigO.of_bound (4 * C)
  apply Filter.Eventually.of_forall
  intro n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), ← Fintype.card_fin n,
    extremalNumber_le_iff_of_nonneg H.graph (by positivity)]
  intro G _ hfree
  obtain ⟨c, hcut⟩ := exists_large_cut G
  have hK : ((cut G c).edgeFinset.card : ℝ) ≤ C * (Fintype.card (Fin n) : ℝ) ^ (1 + x) := by
    apply le_of_not_gt
    intro hd
    obtain ⟨f, hf, _⟩ := hup _ (cut G c) c (fun ⦃_ _⦄ hab => hab.2) hd
    apply hfree
    refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
    rintro a b ⟨_, ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩⟩
    · exact (hf e).1
    · exact (hf e).1.symm
  calc
    (G.edgeFinset.card : ℝ) ≤ 4 * ((cut G c).edgeFinset.card : ℝ) := by exact_mod_cast hcut
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hK (by norm_num)

end E571.Shape
