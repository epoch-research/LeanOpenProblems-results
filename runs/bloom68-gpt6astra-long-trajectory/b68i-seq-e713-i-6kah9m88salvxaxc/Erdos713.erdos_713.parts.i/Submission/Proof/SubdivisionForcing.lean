import Submission.Proof.SubdivisionBounds
import Submission.Proof.CliqueFinite

/-! # Full degree-capped prescribed-shore one-subdivision forcing
The positive constants and large-order threshold depend only on `t,c,D`.
The conclusion is an ordinary globally injective Mathlib `Copy` on the explicit
one-subdivision graph. No C4-freeness, almost-regularity, removal oracle, or
upstream good-versus-bad counting assumption occurs in the endpoint.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
open Finset Fintype
namespace Subdivision
universe u

/-- A finite bound for all cliques that could have a repeated edge witness.
It counts all neighborhood triples, which only overcounts bad cliques. -/
lemma hasCopy_of_many_light_cliques {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t)
    {U V : Finset α} (hUV : G.IsBipartiteWith (U : Set α) V) {D : ℝ}
    (hcap : ∀ v, (G.degree v : ℝ) ≤ D * Real.sqrt (Fintype.card α))
    (hcount : (Fintype.card α : ℝ) * (D * Real.sqrt (Fintype.card α))^3 *
      (Fintype.card α : ℝ)^(t-3) < ((light G t U).cliqueFinset t).card) :
    HasCopy G U V t := by
  classical
  by_contra hncopy
  have hcover : ∀ C ∈ (light G t U).cliqueFinset t, ∃ v, 3 ≤ (C ∩ G.neighborFinset v).card := by
    intro C hC
    by_contra! hn
    exact hncopy (hasCopy_of_clean_light_clique (by omega) hUV
      (SimpleGraph.mem_cliqueFinset_iff.1 hC) (fun v => by have := hn v; omega))
  have hcountN := triple_cover_count ((light G t U).cliqueFinset t) (fun v => G.neighborFinset v) ht
    (fun C hC => (SimpleGraph.mem_cliqueFinset_iff.1 hC).card_eq) hcover
  have hbound : (((light G t U).cliqueFinset t).card : ℝ) ≤
      (Fintype.card α : ℝ) * (D * Real.sqrt (Fintype.card α))^3 * (Fintype.card α : ℝ)^(t-3) := by
    calc
      _ ≤ ∑ v : α, (G.degree v : ℝ)^3 * (Fintype.card α : ℝ)^(t-3) := by
        simpa only [G.card_neighborFinset_eq_degree, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
          using (show (((light G t U).cliqueFinset t).card : ℝ) ≤
            (∑ v : α, (G.neighborFinset v).card^3 * (Fintype.card α)^(t-3) : ℕ) by
              exact_mod_cast hcountN)
      _ ≤ ∑ _v : α, (D * Real.sqrt (Fintype.card α))^3 * (Fintype.card α : ℝ)^(t-3) := by
        apply sum_le_sum
        intro v _
        gcongr
        exact hcap v
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring
  exact (hcount.trans_le hbound).false

/-- The fully quantified forcing theorem in the `Fintype` / `n sqrt n` form.
It applies the locally rebuilt general `DeleteFar.le_card_cliqueFinset` theorem.
The light graph has the entire original carrier, with non-`U` vertices isolated. -/
theorem prescribed_shore_forcing_fintype (t : ℕ) (ht : 3 ≤ t)
    (c D : ℝ) (hc : 0 < c) (_hD : 0 < D) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (α : Type u) [Fintype α] [DecidableEq α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (U V : Finset α),
      G.IsBipartiteWith (U : Set α) V → U ∪ V = univ → N ≤ Fintype.card α →
      c * Fintype.card α * Real.sqrt (Fintype.card α) ≤ G.edgeFinset.card →
      (∀ v, (G.degree v : ℝ) ≤ D * Real.sqrt (Fintype.card α)) → HasCopy G U V t := by
  let ε := deletionEpsilon t c
  have hε : 0 < ε := deletionEpsilon_pos ht hc
  let δ := SimpleGraph.cliqueRemovalBound t (ε/2)
  have hδ : 0 < δ := SimpleGraph.cliqueRemovalBound_pos t (half_pos hε)
  obtain ⟨N, hNpos, hN⟩ := exists_order_sqrt_gt
    (max (D * (ramseyBound t t : ℝ)^2 / c^2) (D^3 / δ))
  refine ⟨N, hNpos, ?_⟩
  intro α _ _ G _ U V hUV _hcover hn hedges hcap
  have hnpos : 0 < Fintype.card α := lt_of_lt_of_le (by omega : 0 < N) hn
  have hdel : D * (ramseyBound t t : ℝ)^2 / c^2 ≤ Real.sqrt (Fintype.card α) :=
    ((le_max_left _ _).trans_lt (hN _ hn)).le
  have hcoll : D^3 / δ < Real.sqrt (Fintype.card α) :=
    (le_max_right _ _).trans_lt (hN _ hn)
  by_cases hH : (heavy G t U).CliqueFree t
  · have hfar := light_deleteFar ht hUV hH hc hnpos hedges hcap hdel
    have hmany : δ * (Fintype.card α : ℝ)^t ≤ ((light G t U).cliqueFinset t).card :=
      SimpleGraph.DeleteFar.le_card_cliqueFinset (by omega) hε hfar
    apply hasCopy_of_many_light_cliques ht hUV hcap
    exact (collision_budget_lt ht (by exact_mod_cast hnpos) hδ hcoll).trans_le hmany
  · simp only [SimpleGraph.CliqueFree, not_forall, not_not] at hH
    obtain ⟨C, hC⟩ := hH
    exact hasCopy_of_heavy_clique (by omega) hUV hC

/-- **Mandatory endpoint.** Every sufficiently large finite bipartite graph of
edge density at least `c n^(3/2)` and maximum degree at most `D sqrt n` contains
an ordinary `S(K_t)` whose branch vertices lie in the PRESCRIBED named shore.
`n = Nat.card α` counts every original vertex, including isolated vertices.

The two named shores are disjoint (inside `IsBipartiteWith`) and explicitly cover
the whole original carrier. The returned `Copy` is globally injective; all root
witnesses are in `V` and outside `U`. There are no enumerations or decidability
instances among the public finite hypotheses. -/
theorem prescribed_shore_subdivision_forcing (t : ℕ) (ht : 3 ≤ t)
    (c D : ℝ) (hc : 0 < c) (hD : 0 < D) :
    ∃ N : ℕ, ∀ (α : Type u) [Finite α] (G : SimpleGraph α) (U V : Set α),
      G.IsBipartiteWith U V → U ∪ V = Set.univ → N ≤ Nat.card α →
      c * (Nat.card α : ℝ) ^ (3 / 2 : ℝ) ≤ (Nat.card G.edgeSet : ℝ) →
      (∀ v, (Nat.card (G.neighborSet v) : ℝ) ≤ D * Real.sqrt (Nat.card α)) →
      ∃ f : (SubdivisionKt t).Copy G,
        (∀ i, f (.inl i) ∈ U) ∧ (∀ p, f (.inr p) ∈ V) ∧ (∀ p, f (.inr p) ∉ U) := by
  obtain ⟨N, _, hN⟩ := prescribed_shore_forcing_fintype.{u} t ht c D hc hD
  refine ⟨N, ?_⟩
  intro α _ G U V hUV hcover hn hedges hcap
  classical
  let := Fintype.ofFinite α
  have hUV' : G.IsBipartiteWith (U.toFinset : Set α) V.toFinset := by simpa using hUV
  have hcover' : U.toFinset ∪ V.toFinset = univ := by
    apply coe_injective
    simpa using hcover
  have heq : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset, Set.toFinset_card]
  have hedge' : c * Fintype.card α * Real.sqrt (Fintype.card α) ≤ G.edgeFinset.card := by
    rw [heq, Nat.card_eq_fintype_card, rpow_three_halves (by positivity), ← mul_assoc] at hedges
    exact hedges
  have hcap' : ∀ v, (G.degree v : ℝ) ≤ D * Real.sqrt (Fintype.card α) := by
    intro v
    simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree] using hcap v
  have h := hN α G U.toFinset V.toFinset hUV' hcover'
    (by simpa only [Nat.card_eq_fintype_card] using hn) hedge' hcap'
  simpa only [HasCopy, Set.coe_toFinset] using h

/-- Equivalent finite-enumerated API with a literal maximum-degree hypothesis. -/
theorem prescribed_shore_forcing_maxDegree (t : ℕ) (ht : 3 ≤ t)
    (c D : ℝ) (hc : 0 < c) (hD : 0 < D) :
    ∃ N : ℕ, ∀ (α : Type u) [Fintype α] [DecidableEq α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (U V : Finset α),
      G.IsBipartiteWith (U : Set α) V → U ∪ V = univ → N ≤ Fintype.card α →
      c * (Fintype.card α : ℝ)^(3/2 : ℝ) ≤ G.edgeFinset.card →
      (G.maxDegree : ℝ) ≤ D * Real.sqrt (Fintype.card α) → HasCopy G U V t := by
  obtain ⟨N, _, hN⟩ := prescribed_shore_forcing_fintype.{u} t ht c D hc hD
  refine ⟨N, ?_⟩
  intro α _ _ G _ U V hUV hcover hn he hd
  apply hN α G U V hUV hcover hn
  · simpa only [rpow_three_halves (show (0 : ℝ) ≤ Fintype.card α by positivity), mul_assoc] using he
  · intro v
    exact (by exact_mod_cast G.degree_le_maxDegree v : (G.degree v : ℝ) ≤ G.maxDegree).trans hd

end Subdivision
