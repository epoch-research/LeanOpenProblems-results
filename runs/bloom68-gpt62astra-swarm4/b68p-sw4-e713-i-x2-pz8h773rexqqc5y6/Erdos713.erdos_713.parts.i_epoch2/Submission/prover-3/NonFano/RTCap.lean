import Submission.NonFano.RTCount

/-! Capping every vertex degree by deleting only the necessary incident edges. -/

namespace NonFano.Reiman
open Finset SimpleGraph
noncomputable section
open scoped Classical

/-- At each vertex choose just its excess over `d` in incident edges and delete the
union of all these choices. An edge chosen twice is deleted only once. -/
theorem exists_degree_cap {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    ∃ R : SimpleGraph V, R ≤ G ∧ (∀ v, R.degree v ≤ d) ∧
      edgeCount G ≤ edgeCount R + ∑ v, (G.degree v - d) := by
  have pick (v : V) : ∃ s ⊆ G.incidenceFinset v, s.card = G.degree v - d :=
    exists_subset_card_eq (by rw [card_incidenceFinset_eq_degree]; exact Nat.sub_le _ _)
  choose S hS hcard using pick
  let U := univ.biUnion S
  have hsU (v : V) : S v ⊆ U := subset_biUnion_of_mem S (mem_univ v)
  let R := G.deleteEdges (U : Set (Sym2 V))
  let : DecidableRel R.Adj := fun _ _ => Classical.propDecidable _
  have hed : R.edgeFinset = G.edgeFinset \ U := edgeFinset_deleteEdges U
  refine ⟨R, G.deleteEdges_le _, ?_, ?_⟩
  · intro v
    have hinc : R.incidenceFinset v ⊆ G.incidenceFinset v \ S v := by
      intro e he
      rw [incidenceFinset_eq_filter, hed] at he
      obtain ⟨he', hev⟩ := mem_filter.mp he
      obtain ⟨heG,heU⟩ := mem_sdiff.mp he'
      exact mem_sdiff.mpr ⟨by rw [incidenceFinset_eq_filter]; exact mem_filter.mpr ⟨heG,hev⟩,
        fun heS => heU (hsU v heS)⟩
    have hi := card_le_card hinc
    rw [card_incidenceFinset_eq_degree, card_sdiff_of_subset (hS v),
      card_incidenceFinset_eq_degree, hcard] at hi
    have hd : G.degree v - (G.degree v - d) ≤ d := by omega
    exact hi.trans hd
  · simp only [edgeCount, Nat.card_eq_fintype_card, ← edgeFinset_card, hed]
    have h1 := card_sdiff_add_card_inter G.edgeFinset U
    have h2 : (G.edgeFinset ∩ U).card ≤ U.card := card_le_card inter_subset_right
    have h3 : U.card ≤ ∑ v, (G.degree v - d) := by
      simpa only [hcard] using (card_biUnion_le (s := univ) (t := S))
    omega

private theorem cast_degree_over_ceil_le (k : ℕ) (x : ℝ) :
    ((k - ⌈x⌉₊ : ℕ) : ℝ) ≤ |(k : ℝ) - x| := by
  by_cases h : ⌈x⌉₊ ≤ k
  · rw [Nat.cast_sub h]
    exact (sub_le_sub_left (Nat.le_ceil x) _).trans (le_abs_self _)
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    exact abs_nonneg _

/-- Cauchy–Schwarz bounds the number of required deletions by `√n` times the
Euclidean norm of the degree deviations. -/
theorem exists_sqrt_cap {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ R : SimpleGraph (Fin n), R ≤ G ∧ (∀ v, R.degree v ≤ ⌈Real.sqrt n⌉₊) ∧
      (edgeCount G : ℝ) - edgeCount R ≤ Real.sqrt n * Real.sqrt (degreeVariance G) := by
  obtain ⟨R, hRG, hcap, hloss⟩ := exists_degree_cap G ⌈Real.sqrt n⌉₊
  refine ⟨R, hRG, hcap, ?_⟩
  calc
    (edgeCount G : ℝ) - edgeCount R ≤ ∑ v, ((G.degree v - ⌈Real.sqrt n⌉₊ : ℕ) : ℝ) := by
      apply sub_le_iff_le_add'.mpr
      exact_mod_cast hloss
    _ ≤ ∑ v, |(G.degree v : ℝ) - Real.sqrt n| :=
      sum_le_sum fun v _ => cast_degree_over_ceil_le _ _
    _ ≤ _ := by
      simpa [degreeVariance] using Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Fin n => (1 : ℝ))
        (fun v => |(G.degree v : ℝ) - Real.sqrt n|)

end
end NonFano.Reiman
