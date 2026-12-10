import Submission.Frame

namespace E571

open Finset SimpleGraph

/-- Keep exactly the edges of `G` whose endpoints have different colors. -/
private def cut {V : Type*} (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V :=
  G ⊓ (completeGraph Bool).comap c

open scoped Classical in
private theorem separating_colorings {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) :
    2 * (univ.filter (fun c : V → Bool => c u ≠ c v)).card = Fintype.card (V → Bool) := by
  classical
  -- Flipping just the color at `u` pairs equal-color and different-color assignments.
  let flip : Equiv.Perm (V → Bool) :=
    Equiv.piCongrRight (fun i : V => if i = u then Equiv.boolNot else Equiv.refl Bool)
  have pair : (univ.filter (fun c : V → Bool => c u = c v)).card =
      (univ.filter (fun c : V → Bool => c u ≠ c v)).card := by
    apply card_equiv flip
    intro c
    simp [flip, huv.symm, Pi.map_apply]
  have total := card_filter_add_card_filter_not (s := univ) (fun c : V → Bool => c u = c v)
  rw [pair, ← two_mul] at total
  exact total

open scoped Classical in
/-- Double-count pairs consisting of a coloring and a surviving edge. -/
private theorem exists_large_cut {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ c : V → Bool, G.edgeFinset.card ≤ 2 * (cut G c).edgeFinset.card := by
  classical
  let survives (c : V → Bool) (e : Sym2 V) := e ∈ (cut G c).edgeFinset
  have row (c : V → Bool) : bipartiteAbove survives G.edgeFinset c = (cut G c).edgeFinset :=
    filter_mem_eq_of_subset (edgeFinset_mono (show cut G c ≤ G from inf_le_left))
  have col (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      2 * (bipartiteBelow survives univ e).card = Fintype.card (V → Bool) := by
    induction e using Sym2.ind with | h u v =>
      have huv : G.Adj u v := by simpa only [mem_edgeFinset, mem_edgeSet] using he
      have hs : bipartiteBelow survives univ s(u, v) =
          univ.filter (fun c : V → Bool => c u ≠ c v) := by
        apply filter_congr
        intro c _
        change s(u, v) ∈ (cut G c).edgeFinset ↔ _
        rw [mem_edgeFinset, mem_edgeSet]
        exact and_iff_right huv
      rw [hs]
      exact separating_colorings huv.ne
  have total : (∑ c : V → Bool, 2 * (cut G c).edgeFinset.card) =
      ∑ _c : V → Bool, G.edgeFinset.card := calc
    _ = 2 * ∑ c : V → Bool, (bipartiteAbove survives G.edgeFinset c).card := by
      simp only [row, mul_sum]
    _ = ∑ e ∈ G.edgeFinset, 2 * (bipartiteBelow survives univ e).card := by
      rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, mul_sum]
    _ = ∑ _e ∈ G.edgeFinset, Fintype.card (V → Bool) := sum_congr rfl col
    _ = _ := by simp [mul_comm]
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty total.ge
  exact ⟨c, hc⟩

private theorem not_mount_cut_of_free {S : Shape} {V : Type} {G : SimpleGraph V}
    (c : V → Bool) (h : S.graph.Free G) : ¬ S.Mount (cut G c) c := by
  rintro ⟨f, _, _, hf⟩
  refine h ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  intro v w hvw
  rcases hvw with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · exact (hf e).1
  · exact (hf e).1.symm

/-- An upper bound in properly colored hosts costs only a factor of two in general hosts. -/
theorem upper_all_orders (S : Shape) {x : ℝ} (h : S.Upper x) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (SimpleGraph.extremalNumber n S.graph : ℝ) ≤
      C * (n : ℝ) ^ (1 + x) := by
  classical
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨2 * C, by positivity, fun n => ?_⟩
  rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg S.graph (by positivity)]
  intro G _ hfree
  obtain ⟨c, hc⟩ := exists_large_cut G
  have hk := hbound (Fin n) (cut G c) c (fun _ _ hadj => hadj.2) (not_mount_cut_of_free c hfree)
  calc
    (G.edgeFinset.card : ℝ) ≤ 2 * ((cut G c).edgeFinset.card : ℝ) := by exact_mod_cast hc
    _ ≤ 2 * (C * (Fintype.card (Fin n) : ℝ) ^ (1 + x)) := mul_le_mul_of_nonneg_left hk (by norm_num)
    _ = _ := (mul_assoc ..).symm

/-- The specified coloring of a shape is a proper two-coloring of its graph. -/
theorem shape_isBipartite (S : Shape) : S.graph.IsBipartite := by
  have col : S.graph.Coloring Bool := Coloring.mk S.color (by
    rintro v w (⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩) <;> simp [S.src_color, S.dst_color])
  simpa only [Fintype.card_bool] using col.colorable

/-- Relabel the shape on `Fin q` without changing its extremal-number function. -/
theorem finWitness (S : Shape) {a : ℝ}
    (h : Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (SimpleGraph.extremalNumber n S.graph : ℝ))
      (fun n : ℕ => (n : ℝ) ^ a)) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ a) := by
  let e := Fintype.equivFin S.V
  let G := S.graph.map e
  let i : S.graph ≃g G := Iso.map e S.graph
  refine ⟨Fintype.card S.V, G, Colorable.of_hom i.symm.toHom (shape_isBipartite S), ?_⟩
  simpa only [← extremalNumber_congr_right i] using h

end E571
