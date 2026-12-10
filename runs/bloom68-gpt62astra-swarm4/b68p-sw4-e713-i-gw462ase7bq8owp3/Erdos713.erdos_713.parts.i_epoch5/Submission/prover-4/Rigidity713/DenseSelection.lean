import Submission.Rigidity713.DenseEnergy

/-! # Choosing a center and three anchors

If the total degree exceeds twice the degree on the excluded set plus `2n`,
there is a retained center with at least three retained neighbors. In this
selection, too, points and lines range over the same vertex set.
-/

open Finset SimpleGraph
open scoped Classical

namespace Rigidity713.Dense

section Incidences

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem subset_degree_count (S : Finset V) :
    ∑ a ∈ S, G.degree a = ∑ o, (S.filter (G.Adj o)).card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := univ) G.Adj
  have eq (o : V) : S.bipartiteBelow G.Adj o = S.filter (G.Adj o) := by
    ext a; simp only [mem_bipartiteBelow, mem_filter, G.adj_comm a o]
  simpa only [bipartiteAbove, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree,
    eq] using h

theorem exists_center [DecidableEq V] (S : Finset V)
    (h : 2 * Fintype.card V + 2 * (∑ a ∈ Sᶜ, G.degree a) < ∑ a, G.degree a) :
    ∃ o ∈ S, 3 ≤ (S.filter (G.Adj o)).card := by
  by_contra! hno
  have hin : (∑ o ∈ S, (S.filter (G.Adj o)).card) ≤ 2 * Fintype.card V := by
    calc
      _ ≤ ∑ _o ∈ S, 2 := sum_le_sum fun o ho => by have := hno o ho; omega
      _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_left 2 S.card_le_univ
  have hout : (∑ o ∈ Sᶜ, (S.filter (G.Adj o)).card) ≤ ∑ o ∈ Sᶜ, G.degree o := by
    apply sum_le_sum
    intro o _
    rw [← G.card_neighborFinset_eq_degree]
    exact card_le_card fun x hx => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
  have h1 := sum_add_sum_compl S (fun o => (S.filter (G.Adj o)).card)
  have h2 := sum_add_sum_compl S (fun o => G.degree o)
  have h3 := subset_degree_count G S
  omega

end Incidences

/-- The center and the three distinct axes all meet the local error cutoff. -/
theorem exists_three_good {n : ℕ} (G : SimpleGraph (Fin n)) (hl : Linear G) {r : ℝ}
    (hr : 10^60 ≤ r) (h2 : r^2 = n) (he : (1 - 1e-120) * n * r ≤ ∑ a, (G.degree a : ℝ)) :
    ∃ o ∈ good G r, ∃ a : Fin 3 ↪ Fin n, ∀ i, a i ∈ good G r ∧ G.Adj (a i) o := by
  have hr₀ : 0 < r := by linarith only [hr]
  have hn : 0 < (n : ℝ) := h2 ▸ sq_pos_of_pos hr₀
  have hb := bad_volume_le G hr₀ h2 (sum_energy_le G hl hr h2 he)
  have hv : 2*(n : ℝ) + 2*(∑ a ∈ (good G r)ᶜ, (G.degree a : ℝ)) <
      ∑ a, (G.degree a : ℝ) := by
    have h : 0 < (n : ℝ) * (0.6*r - 2) := mul_pos hn (by linarith only [hr])
    linarith only [h, hb, he, mul_pos hn hr₀]
  obtain ⟨o, ho, hdeg⟩ := exists_center G (good G r) (by
    rw [Fintype.card_fin]; exact_mod_cast hv)
  let S := (good G r).filter (G.Adj o)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := ↥S) (by
    simpa only [S, Fintype.card_fin, Fintype.card_coe] using hdeg)
  refine ⟨o, ho, f.trans (Function.Embedding.subtype _), fun i => ?_⟩
  have hi := mem_filter.mp (f i).property
  exact ⟨hi.1, hi.2.symm⟩

end Rigidity713.Dense
