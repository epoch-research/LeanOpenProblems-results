import Submission.RootTemplate
import Submission.SeedBound
import Submission.RationalSteps

/-! The rooted two-edge path supplies the starting template. Its two-arm power also
realizes exponent one: it is a tree but contains two disjoint edges, unlike a star. -/

namespace Erdos571.Start

open SimpleGraph Filter Asymptotics

private def low (e : Fin 2) : Fin 1 ⊕ Fin 2 :=
  if e = 0 then .inl 0 else .inr 1

private def pathTemplate : RootTemplate where
  R := Fin 1
  U := Fin 2
  E := Fin 2
  l := low
  h := fun _ => .inr 0
  side := Sum.elim (fun _ => false) (fun u => decide (u = 0))
  side_l := by intro e; fin_cases e <;> rfl
  side_h := fun _ => rfl
  inj := by intro e f; fin_cases e <;> fin_cases f <;> decide
  nonroot := fun _ => Or.inr ⟨0, rfl⟩

private theorem pathTemplate_graph (t : ℕ) : pathTemplate.graph t = spiderGraph t := by
  ext x y
  rcases x with r | ⟨i,a⟩ <;> rcases y with s | ⟨j,b⟩ <;>
    (try fin_cases a) <;> (try fin_cases b) <;>
    simp [RootTemplate.graph, pathTemplate, fromRel_adj, Fin.exists_fin_two, low, spiderGraph,
      Prod.ext_iff, eq_comm] <;>
    exact congrArg Sum.inl (@Subsingleton.elim (Fin 1) _ _ _)

/-- Two nonroots and two edges, with connected powers of linear extremal number. -/
theorem seed : ∃ P : RootTemplate, Fintype.card P.U = 2 ∧ Fintype.card P.E = 2 ∧ P.Both ∧
    ∀ t : ℕ, 1 ≤ t → (P.graph t).Connected ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, (extremalNumber n (P.graph t) : ℝ) ≤ C * (n : ℝ) := by
  refine ⟨pathTemplate, Fintype.card_fin 2, Fintype.card_fin 2, ?_, ?_⟩
  · intro s
    cases s
    · exact ⟨(1 : Fin 2), rfl⟩
    · exact ⟨(0 : Fin 2), rfl⟩
  · intro t _
    rw [pathTemplate_graph]
    refine ⟨(spiderGraph_isTree t).connected, ((2 * t - 1 : ℕ) : ℝ), Nat.cast_nonneg _, ?_⟩
    intro n
    exact_mod_cast spiderGraph_extremalNumber_le t n

/-- Both wing edges would have to meet the center, contradicting injectivity. -/
private theorem spider_two_free_star {V : Type*} (c : V) : (spiderGraph 2).Free (starGraph c) := by
  rintro ⟨f⟩
  let v (i j : Fin 2) : Fin 1 ⊕ Fin 2 × Fin 2 := .inr (i, j)
  have hits (i : Fin 2) : ∃ j : Fin 2, f (v i j) = c := by
    have h : (spiderGraph 2).Adj (v i 0) (v i 1) := ⟨rfl, by decide⟩
    rcases (starGraph_adj.mp (f.toHom.map_adj h)).2 with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  obtain ⟨a, ha⟩ := hits 0
  obtain ⟨b, hb⟩ := hits 1
  have hp : ((0 : Fin 2), a) = (1, b) := Sum.inr.inj (f.injective (ha.trans hb.symm))
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst hp)

private theorem spider_two_lower (n : ℕ) (hn : 0 < n) :
    n - 1 ≤ extremalNumber n (spiderGraph 2) := by
  let c : Fin n := ⟨0, hn⟩
  calc
    n - 1 = (starGraph c).degree c := by rw [degree_starGraph_center, Fintype.card_fin]
    _ ≤ (starGraph c).edgeFinset.card := (starGraph c).degree_le_card_edgeFinset c
    _ ≤ extremalNumber n (spiderGraph 2) := by
      simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber (spider_two_free_star c)

/-- Exponent one is realized by the two-arm spider, relabeled on `Fin 5`. -/
theorem endpoint : ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  apply finWitnessOfBounds (spiderGraph 2) (spiderGraph_isTree 2).isBipartite 1
  · obtain ⟨C, hC⟩ := spiderGraph_linear 2
    exact graph_bound_isBigO (C := C) _ (fun n => by simpa only [Real.rpow_one] using hC n)
  · apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    rw [Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h := spider_two_lower n (by omega)
    exact_mod_cast (show n ≤ 2 * extremalNumber n (spiderGraph 2) by omega)

end Erdos571.Start
