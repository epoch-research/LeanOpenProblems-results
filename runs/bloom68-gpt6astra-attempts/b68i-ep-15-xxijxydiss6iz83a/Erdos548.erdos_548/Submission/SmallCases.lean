import Submission.Endpoint

/-!
# Small parameters of the Erdős–Sós statement

The critical induced-subgraph reduction and the strengthened greedy endpoint
prove the original conclusion for `k ≤ 3`. This module does not import or use
either unproved main declaration, and does not claim the unrestricted result.
-/

set_option autoImplicit false

open SimpleGraph

universe u

namespace SimpleGraph

variable {V : Type u}

/-- The degree-sum formula forces a degree exceeding a strict average bound. -/
theorem exists_degree_gt_of_strict_average [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℚ)
    (hdensity : a * Fintype.card V < 2 * (G.edgeSet.ncard : ℚ)) :
    ∃ v, a < (G.degree v : ℚ) := by
  classical
  by_contra h
  push Not at h
  have hs : (∑ v, (G.degree v : ℚ)) ≤ ∑ _v : V, a :=
    Finset.sum_le_sum (fun v _ ↦ h v)
  have hn : (∑ v, G.degree v) = 2 * G.edgeSet.ncard := by
    simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using
      G.sum_degrees_eq_twice_card_edges
  have hq : (∑ v, (G.degree v : ℚ)) = 2 * (G.edgeSet.ncard : ℚ) := by
    exact_mod_cast hn
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  linarith

end SimpleGraph

namespace Erdos548

/-- The precise margin-one statement for `k ≤ 3`, without restricting the host.
This is a partial result only; it does not settle the arbitrary-`k` theorem. -/
theorem erdos_548_of_k_le_three (n k : ℕ) (hk : k + 1 ≤ n) (hk3 : k ≤ 3)
    (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G := by
  classical
  by_cases hk0 : k = 0
  · subst k
    let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact hT.isContained_of_degree (d := 0) (by simp) (fun _ ↦ Nat.zero_le _)
  · have hkpos : 1 ≤ k := by omega
    obtain ⟨S, _hS, hc⟩ := exists_densityCritical_of_original_bound n k G H
    let J := G.induce (S : Set (Fin n))
    have hmin : ∀ v, k - 1 ≤ J.degree v := by
      intro v
      have h := hc.degree_gt v
      have hk3q : (k : ℚ) ≤ 3 := by exact_mod_cast hk3
      have hlt : (k : ℚ) < (J.degree v : ℚ) + 2 := by
        dsimp [J]
        linarith
      have hn : k < J.degree v + 2 := by exact_mod_cast hlt
      omega
    have hd : ((k : ℚ) - 1) * Fintype.card (S : Set (Fin n)) <
        2 * (J.edgeSet.ncard : ℚ) := by
      have h : ((k : ℚ) - 1) / 2 * (Fintype.card (S : Set (Fin n)) : ℚ) <
          (J.edgeSet.ncard : ℚ) := by
        simpa [J] using hc.density
      linarith
    obtain ⟨v, hv⟩ := J.exists_degree_gt_of_strict_average ((k : ℚ) - 1) hd
    have hhigh : k ≤ J.degree v := by
      have hlt : (k : ℚ) < (J.degree v : ℚ) + 1 := by linarith
      have hn : k < J.degree v + 1 := by exact_mod_cast hlt
      omega
    have hcopy : T.IsContained J :=
      hT.isContained_of_degree_endpoint (d := k - 1)
        (by simp only [Fintype.card_fin]; omega) hmin ⟨v, by omega⟩
    exact hcopy.trans (Copy.induce G (S : Set (Fin n))).isContained

end Erdos548

namespace Erdos548

/-- Any counterexample has `k ≥ 4` and a density-critical induced subgraph
with a vertex of degree at most `k - 2`. This is a necessary obstruction,
not a proof that such a counterexample exists. -/
theorem critical_low_degree_of_counterexample (n k : ℕ) (hk : k + 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (hnot : ¬ T.IsContained G) :
    4 ≤ k ∧ ∃ S : Finset (Fin n),
      (G.induce (S : Set (Fin n))).IsDensityCritical (((k : ℚ) - 1) / 2) ∧
      ∃ v, (G.induce (S : Set (Fin n))).degree v ≤ k - 2 := by
  classical
  have hk4 : 4 ≤ k := by
    by_contra h
    exact hnot (erdos_548_of_k_le_three n k hk (by omega) G H T hT)
  refine ⟨hk4, ?_⟩
  obtain ⟨S, _, hc⟩ := exists_densityCritical_of_original_bound n k G H
  refine ⟨S, hc, ?_⟩
  let J := G.induce (S : Set (Fin n))
  change ∃ v, J.degree v ≤ k - 2
  by_contra hlow
  push Not at hlow
  have hmin : ∀ v, k - 1 ≤ J.degree v := by
    intro v
    have := hlow v
    omega
  have hd : ((k : ℚ) - 1) * Fintype.card (S : Set (Fin n)) <
      2 * (J.edgeSet.ncard : ℚ) := by
    have h : ((k : ℚ) - 1) / 2 * (Fintype.card (S : Set (Fin n)) : ℚ) <
        (J.edgeSet.ncard : ℚ) := by simpa [J] using hc.density
    linarith
  obtain ⟨v, hv⟩ := J.exists_degree_gt_of_strict_average ((k : ℚ) - 1) hd
  have hhigh : k ≤ J.degree v := by
    have hlt : (k : ℚ) < (J.degree v : ℚ) + 1 := by linarith
    have hn : k < J.degree v + 1 := by exact_mod_cast hlt
    omega
  have hcopy : T.IsContained J :=
    hT.isContained_of_degree_endpoint (d := k - 1)
      (by simp only [Fintype.card_fin]; omega) hmin ⟨v, by omega⟩
  exact hnot (hcopy.trans (Copy.induce G (S : Set (Fin n))).isContained)

end Erdos548
