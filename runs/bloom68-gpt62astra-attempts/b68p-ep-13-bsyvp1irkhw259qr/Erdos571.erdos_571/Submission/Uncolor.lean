import Submission.Base

namespace T571

open SimpleGraph Finset
open scoped Sym2

/-- The spanning subgraph consisting of the edges crossing the two color classes. -/
private def cut {X : Type} (G : SimpleGraph X) (c : X → Bool) : SimpleGraph X :=
  G ⊓ (⊤ : SimpleGraph Bool).comap c

/-- Flipping just `x` exchanges the colorings that separate `x,y` with those that do not. -/
private theorem twice_separating {X : Type} [Fintype X] [DecidableEq X] {x y : X} (h : x ≠ y) :
    2 * #{c : X → Bool | c x ≠ c y} = Fintype.card (X → Bool) := by
  let flip : Equiv.Perm (X → Bool) := Equiv.piCongrRight fun z ↦
    if z = x then Equiv.boolNot else Equiv.refl Bool
  have paired : #{c : X → Bool | c x ≠ c y} = #{c : X → Bool | ¬ c x ≠ c y} := by
    apply Finset.card_equiv flip
    intro c
    simp [flip, h.symm, Bool.eq_not_iff]
  rw [two_mul]
  simpa only [← paired, Finset.card_univ] using
    (Finset.card_filter_add_card_filter_not (s := univ) (fun c : X → Bool ↦ c x ≠ c y))

/-- The maximum cut in `G` has at least half as many edges as `G`. -/
private theorem exists_large_cut {X : Type} [Fintype X] (G : SimpleGraph X) :
    ∃ c : X → Bool, ec G ≤ 2 * ec (cut G c) := by
  classical
  let kept (c : X → Bool) (e : Sym2 X) : Prop := e ∈ (cut G c).edgeFinset
  have rows (c : X → Bool) : (G.edgeFinset.bipartiteAbove kept c).card = ec (cut G c) := by
    apply congrArg Finset.card
    exact Finset.filter_mem_eq_of_subset (edgeFinset_mono (show cut G c ≤ G from inf_le_left))
  have cols (e : Sym2 X) (he : e ∈ G.edgeFinset) :
      2 * (univ.bipartiteBelow kept e).card = Fintype.card (X → Bool) := by
    induction e using Sym2.ind with
    | h x y =>
      have hxy : G.Adj x y := mem_edgeFinset.mp he
      have colors : univ.bipartiteBelow kept s(x, y) =
          univ.filter (fun c : X → Bool ↦ c x ≠ c y) := by
        apply Finset.filter_congr
        intro c _
        exact (mem_edgeFinset (G := cut G c)).trans (and_iff_right hxy)
      rw [colors]
      exact twice_separating hxy.ne
  have counted := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := univ) (t := G.edgeFinset) kept
  simp_rw [rows] at counted
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image univ (fun c : X → Bool ↦ ec (cut G c))
    Finset.univ_nonempty
  refine ⟨m, Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := X → Bool))⟩
  calc
    Fintype.card (X → Bool) * ec G = ∑ _e ∈ G.edgeFinset, Fintype.card (X → Bool) := by
      simp [ec, mul_comm]
    _ = ∑ e ∈ G.edgeFinset, 2 * (univ.bipartiteBelow kept e).card :=
      Finset.sum_congr rfl fun e he ↦ (cols e he).symm
    _ = 2 * ∑ c, ec (cut G c) := by rw [← Finset.mul_sum, counted]
    _ ≤ 2 * ∑ _c : X → Bool, ec (cut G m) := Nat.mul_le_mul_left _ (Finset.sum_le_sum hm)
    _ = Fintype.card (X → Bool) * (2 * ec (cut G m)) := by simp [mul_left_comm]

/-- A fit already supplies an injection on all vertices; its edge conditions make it a copy. -/
private theorem contained_of_fit {D : Diagram} {X : Type} {G : SimpleGraph X} {c : X → Bool}
    (hf : D.Fits G c) : D.graph ⊑ G := by
  obtain ⟨f, hAdj, _⟩ := hf
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  rintro x y ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hAdj e
  · exact (hAdj e).symm

/-- Forgetting the colors costs at most a factor of two in the edge bound. -/
theorem upper_to_bigO (D : Diagram) {δ : ℝ} (h : Upper D δ) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ (SimpleGraph.extremalNumber n D.graph : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + δ)) := by
  obtain ⟨C, hC, bound⟩ := h
  refine Asymptotics.isBigO_of_le' (c := 2 * C) _ fun n ↦ ?_
  have hpow : 0 ≤ (n : ℝ) ^ (1 + δ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpow, ← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg D.graph (by positivity)).mpr
  intro G _ hfree
  obtain ⟨c, hc⟩ := exists_large_cut G
  have proper : Proper (cut G c) c := fun _ _ hxy ↦ hxy.2
  have noFit : ¬ D.Fits (cut G c) c := fun hf ↦
    hfree ((contained_of_fit hf).trans_le (show cut G c ≤ G from inf_le_left))
  have hcut := bound (Fin n) (cut G c) c proper noFit
  calc
    (G.edgeFinset.card : ℝ) = (ec G : ℝ) := by unfold ec; congr!
    _ ≤ 2 * (ec (cut G c) : ℝ) := by exact_mod_cast hc
    _ ≤ 2 * (C * (Fintype.card (Fin n) : ℝ) ^ (1 + δ)) := by gcongr
    _ = _ := (mul_assoc ..).symm

/-- The diagram's prescribed coloring witnesses bipartiteness of its underlying graph. -/
theorem graph_bipartite (D : Diagram) : D.graph.IsBipartite := by
  have coloring : D.graph.Coloring Bool := by
    refine Coloring.mk D.col ?_
    rintro x y ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact D.proper e
    · exact (D.proper e).symm
  simpa only [Fintype.card_bool] using coloring.colorable

end T571
