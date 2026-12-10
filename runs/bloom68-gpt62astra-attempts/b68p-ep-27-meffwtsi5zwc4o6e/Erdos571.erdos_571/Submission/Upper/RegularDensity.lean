import Submission.Upper.Goals

/-! # Maximizing edges per powered vertex count

An induced subgraph of a maximizer is still an induced subgraph of the
original graph (up to isomorphism). Thus the maximizing inequality can
be used on vertex subsets in the maximizer's own vertex type.
-/
namespace TuranLift.RegularProof
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def score (γ : ℝ) : ℝ :=
  (Nat.card G.edgeSet : ℝ) / (Nat.card V : ℝ) ^ (1 + γ)

theorem score_eq (γ : ℝ) : score G γ =
    (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ^ (1 + γ) := by
  simp only [score, Nat.card_eq_fintype_card, edgeFinset, Set.toFinset_card]

omit [Fintype V] [DecidableRel G.Adj] in
theorem score_nonneg (γ : ℝ) : 0 ≤ score G γ := by unfold score; positivity

theorem vertex_pos_of_edge_pos (he : 0 < G.edgeFinset.card) : 0 < Fintype.card V := by
  by_contra! h
  have hc := G.card_edgeFinset_le_card_choose_two
  rw [Nat.le_zero.mp h] at hc
  rw [show (0 : ℕ).choose 2 = 0 by decide] at hc
  omega

theorem edges_eq_score_mul (γ : ℝ) : (G.edgeFinset.card : ℝ) =
    score G γ * (Fintype.card V : ℝ) ^ (1 + γ) := by
  by_cases he : G.edgeFinset.card = 0
  · simp [score_eq G, he]
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast vertex_pos_of_edge_pos G (Nat.pos_of_ne_zero he)
  rw [score_eq]
  exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn _).ne').symm

omit [Fintype V] [DecidableRel G.Adj] in
private theorem score_iso {U : Type} {J : SimpleGraph U}
    (f : J ≃g G) (γ : ℝ) : score J γ = score G γ := by
  rw [score, score, Nat.card_congr f.mapEdgeSet, Nat.card_congr f.toEquiv]

omit [DecidableRel G.Adj] in
/-- Find an induced subgraph attaining the maximum of the powered density,
with the maximizing inequality expressed for its own induced subgraphs. -/
theorem exists_maximizer (γ : ℝ) : ∃ s : Set V,
    score G γ ≤ score (G.induce s) γ ∧
    ∀ T : Finset s, score ((G.induce s).induce (T : Set s)) γ ≤ score (G.induce s) γ := by
  let val (s : Set V) := score (G.induce s) γ
  obtain ⟨s, _, hs⟩ := univ.exists_max_image val univ_nonempty
  have bound {U : Type} {J : SimpleGraph U} (f : J ↪g G) :
      score J γ ≤ val s :=
    (score_iso _ f.isoInduceRange γ).le.trans (hs (Set.range f) (mem_univ _))
  refine ⟨s, bound (RelEmbedding.refl G.Adj), fun T => ?_⟩
  exact bound ((Embedding.induce (G := G.induce s) (T : Set s)).trans (Embedding.induce s))

/-- Choose the number of blocks large enough for the factor of `M` from
counting blocks to be absorbed by the extra power `γ`. -/
theorem exists_scale {γ : ℝ} (hγ : 0 < γ) :
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) * (3 / (M : ℝ)) ^ (1 + γ) ≤ 1 / 2 := by
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 <|
    ((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (2 * (3 : ℝ) ^ (1 + γ)))
  let M : ℕ := k+1
  have hM : 0 < M := Nat.succ_pos _
  have hp : 2 * (3 : ℝ) ^ (1 + γ) ≤ (M : ℝ) ^ γ := hk M (by omega)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨M, hM, ?_⟩
  calc
    _ = (3 : ℝ) ^ (1 + γ) / (M : ℝ) ^ γ := by
      rw [Real.div_rpow (by norm_num) hMr.le, Real.rpow_add hMr, Real.rpow_one]
      field_simp
    _ ≤ 1 / 2 := (div_le_iff₀ (Real.rpow_pos_of_pos hMr γ)).mpr (by linarith)

/-- The total cost of `M` blocks of this size is at most half the edges.
Here `T` can be taken to be the block extension having the most edges. -/
theorem small_set_bound {γ : ℝ} (hγ : 0 < γ) {M : ℕ} (hM : 0 < M)
    (hscale : (M : ℝ) * (3 / (M : ℝ)) ^ (1 + γ) ≤ 1 / 2)
    (T : Finset V) (hs : T.card * M ≤ 3 * Fintype.card V)
    (hmax : score (G.induce (T : Set V)) γ ≤ score G γ) :
    2 * (M * (G.induce (T : Set V)).edgeFinset.card) ≤ G.edgeFinset.card := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hcard : (T.card : ℝ) ≤ (3 / (M : ℝ)) * Fintype.card V := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hMr]
    exact_mod_cast hs
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by linarith : 0 ≤ 1 + γ)
  let J := G.induce (T : Set V)
  have hJ : (J.edgeFinset.card : ℝ) = score J γ * (T.card : ℝ) ^ (1 + γ) := by
    rw [edges_eq_score_mul J γ, Fintype.card_of_finset' (p := (T : Set V)) T (fun _ => Iff.rfl)]
  have hbound : (M : ℝ) * J.edgeFinset.card ≤ (1 / 2) * G.edgeFinset.card := calc
    _ = (M : ℝ) * (score J γ * (T.card : ℝ) ^ (1 + γ)) := by rw [hJ]
    _ ≤ (M : ℝ) * (score G γ * ((3 / (M : ℝ)) * Fintype.card V) ^ (1 + γ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hmax hpow (by positivity) (score_nonneg G γ)) hMr.le
    _ = ((M : ℝ) * (3 / (M : ℝ)) ^ (1 + γ)) * (score G γ * (Fintype.card V : ℝ) ^ (1 + γ)) := by
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
      ring
    _ ≤ _ := by rw [← edges_eq_score_mul]; exact mul_le_mul_of_nonneg_right hscale (by positivity)
  exact_mod_cast (show 2 * ((M : ℝ) * J.edgeFinset.card) ≤ G.edgeFinset.card by linarith)

end TuranLift.RegularProof
