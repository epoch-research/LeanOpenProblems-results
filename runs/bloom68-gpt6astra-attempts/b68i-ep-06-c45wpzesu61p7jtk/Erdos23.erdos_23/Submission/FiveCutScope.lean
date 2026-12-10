import Submission.ClebschCase
/-!
# Scope of the conditional five-cut criterion

This file proves that the five-cut hypothesis need not hold for a triangle-free
graph. The witness is the 11-vertex Andrásfai graph. Giving the eleven edges of
one cyclic length weight three and the other eleven weight one yields total
weight 44. Every cut deletes weight at least ten, so five cuts cannot cover each
edge monochromatically at most once. All finite checks use kernel `decide`.

This does not disprove the original Erdős bipartization conjecture.
-/
open SimpleGraph
open scoped BigOperators
namespace Erdos23CutCriterion
private def a11Adj (u v : Fin 11) : Prop :=
  u + 4 = v ∨ v + 4 = u ∨ u + 5 = v ∨ v + 5 = u
private instance : DecidableRel a11Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
private def a11 : SimpleGraph (Fin 11) := SimpleGraph.fromRel a11Adj
private instance : DecidableRel a11.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (a11Adj u v ∨ a11Adj v u)))
private lemma a11_adj_iff : ∀ u v : Fin 11, a11.Adj u v ↔ a11Adj u v := by decide
private def a11Cost (c : Fin 11 → Bool) : ℕ :=
  ∑ j, ((3 * if c j = c (j + 4) then 1 else 0) +
    (if c j = c (j + 5) then 1 else 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma a11Cost_lower : ∀ c : Fin 11 → Bool, 10 ≤ a11Cost c := by
  decide
private lemma a11_trianglefree : a11.CliqueFree 3 := by
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := a11.is3Clique_iff.mp hs
  have hn : ∀ u v w : Fin 11, a11Adj u v → a11Adj u w → ¬a11Adj v w := by decide
  exact hn u v w ((a11_adj_iff _ _).mp huv)
    ((a11_adj_iff _ _).mp huw) ((a11_adj_iff _ _).mp hvw)

/-- Triangle-freeness does not imply the extra five-cut hypothesis.
This is not a counterexample to the original bipartization conjecture. -/
theorem triangleFree_without_five_cuts :
    ∃ G : SimpleGraph (Fin 11), G.CliqueFree 3 ∧
      ¬ (∃ c : Fin 5 → Fin 11 → Bool, ∀ u v, G.Adj u v →
        (Finset.univ.filter fun i => c i u = c i v).card ≤ 1) := by
  refine ⟨a11, a11_trianglefree, ?_⟩
  rintro ⟨c, hc⟩
  have h4 (j : Fin 11) :
      (∑ i : Fin 5, if c i j = c i (j + 4) then 1 else 0) ≤ 1 := by
    have h := hc j (j + 4) ((a11_adj_iff _ _).mpr (Or.inl rfl))
    simpa only [Finset.card_eq_sum_ones, Finset.sum_filter] using h
  have h5 (j : Fin 11) :
      (∑ i : Fin 5, if c i j = c i (j + 5) then 1 else 0) ≤ 1 := by
    have h := hc j (j + 5) ((a11_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl rfl))))
    simpa only [Finset.card_eq_sum_ones, Finset.sum_filter] using h
  have hlo : 50 ≤ ∑ i : Fin 5, a11Cost (c i) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5)))
      (fun i _ => a11Cost_lower (c i))
    simpa using h
  have hhi : (∑ i : Fin 5, a11Cost (c i)) ≤ 44 := by
    simp only [a11Cost]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _j : Fin 11, (4 : ℕ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hfour := h4 j
        have hfive := h5 j
        omega
      _ = 44 := by simp
  omega

/-- Equivalently, a triangle-free graph need not map to Clebsch. -/
theorem triangleFree_without_clebsch_map :
    ∃ G : SimpleGraph (Fin 11), G.CliqueFree 3 ∧
      ¬ (∃ f : Fin 11 → ClebschVertex,
        ∀ u v, G.Adj u v → clebschAdj (f u) (f v)) := by
  obtain ⟨G, hG, h⟩ := triangleFree_without_five_cuts
  exact ⟨G, hG, fun hf => h ((five_cuts_iff_clebsch_map G).mpr hf)⟩

end Erdos23CutCriterion
