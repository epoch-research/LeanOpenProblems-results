import Submission.Support.ReplicationFilling
import Submission.Support.WeightedBoundary
import Submission.Support.AffineReplicationAsymptotic
import Submission.Support.LinearLowerBound
import Submission.Support.SuperadditiveAsymptotic

/-!
# Finite forbidden graphs with linear extremal growth have a limiting ratio

The forbidden graph need not be connected, and isolated vertices are allowed.
The proof cleans partial embedding profiles outside a bounded boundary, absorbs
expensive cleanup sets into that boundary, and replicates the resulting block.
Partial final blocks supply every sufficiently large order. In particular, no
closure of disconnected-graph freeness under disjoint sums is assumed.
-/

namespace Erdos713

open Filter SimpleGraph
open scoped Classical Topology

/-- For any finite forbidden graph with an edge, an eventual linear extremal
upper bound implies convergence of its extremal ratio. -/
theorem extremalNumber_ratio_limit_of_eventually_le {V : Type*} [Fintype V]
    (F : SimpleGraph V) (hne : F ≠ ⊥) {C : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, (extremalNumber n F : ℝ) ≤ C * (n : ℝ)) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ C ∧
      Tendsto (fun n : ℕ => (extremalNumber n F : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
  apply exists_ratio_limit_of_affine_replication
    (fun n => (extremalNumber n F : ℝ)) (fun n => Nat.cast_nonneg _) hC
  intro ε hε
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * C / ε)
  have hLC : 2 * C < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hL
  let B := WeightedBoundary.bound (BoundaryReplication.cleanupBound (Fintype.card V)) L
  refine ⟨(B : ℝ) ^ 2, ?_⟩
  filter_upwards [hC, eventually_gt_atTop (0 : ℕ)] with n hCn hn
  obtain ⟨G, instG, hG⟩ := exists_isExtremal_free (V := Fin n) hne
  have heG : G.edgeFinset.card = extremalNumber n F := by
    simpa only [Fintype.card_fin] using card_edgeFinset_of_isExtremal_free hG
  have htotal : (∑ v : Fin n, (G.degree v : ℝ)) ≤ (2 * C) * (n : ℝ) := by
    have hsum : (∑ v : Fin n, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [hsum, heG]
    nlinarith
  have hbudget : (∑ v : Fin n, (G.degree v : ℝ)) < (L : ℝ) * (ε * (n : ℝ)) := by
    calc
      _ ≤ (2 * C) * (n : ℝ) := htotal
      _ < ((L : ℝ) * ε) * (n : ℝ) := mul_lt_mul_of_pos_right hLC (Nat.cast_pos.mpr hn)
      _ = _ := mul_assoc _ _ _
  obtain ⟨S, D, hSB, _, _, hrob, hweight⟩ := WeightedBoundary.exists_small_cleanup
    (BoundaryReplication.cleanupBound (Fintype.card V))
    (BoundaryReplication.cleanupBound_mono (Fintype.card V))
    (BoundaryReplication.Robust F G) (BoundaryReplication.exists_cleanup F G)
    (fun v => (G.degree v : ℝ)) (fun v => Nat.cast_nonneg _) L (ε * (n : ℝ)) hbudget
  let E := (BoundaryReplication.keptGraph G S D).edgeFinset.card
  obtain ⟨b, hb⟩ := BoundaryReplication.exists_affine_lower hG.prop hrob
    (by simpa only [Fintype.card_fin] using hn)
  refine ⟨(E : ℝ) / (n : ℝ), b, ?_, ?_⟩
  · have hloss : (G.edgeFinset.card : ℝ) ≤ (E : ℝ) +
        (∑ v ∈ D, (G.degree v : ℝ)) + (S.card : ℝ) ^ 2 := by
      exact_mod_cast BoundaryReplication.card_edges_le_kept_add G S D
    have hSB' : (S.card : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by
      have : S.card ≤ B := hSB
      gcongr
    have hcancel : (E : ℝ) / (n : ℝ) * (n : ℝ) = (E : ℝ) :=
      div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne'
    rw [heG] at hloss
    rw [hcancel]
    linarith
  · simpa only [Fintype.card_fin] using hb

/-- The uniform half-linear lower bound in a form suitable for limiting ratios. -/
theorem half_mul_sub_one_le_extremalNumber {V : Type*} [Fintype V]
    (F : SimpleGraph V) (hedges : 2 ≤ F.edgeFinset.card) (n : ℕ) :
    (1 / 2 : ℝ) * (n : ℝ) - 1 ≤ (extremalNumber n F : ℝ) := by
  have h := half_le_extremalNumber F hedges n
  have hnat : n ≤ 2 * extremalNumber n F + 1 := by omega
  have hreal : (n : ℝ) ≤ 2 * (extremalNumber n F : ℝ) + 1 := by exact_mod_cast hnat
  linarith

/-- The positive linear-growth reduction for every finite forbidden graph with
at least two edges, without any connectedness assumption. -/
theorem extremalNumber_linear_limit_of_eventually_le {V : Type*} [Fintype V]
    (F : SimpleGraph V) (hedges : 2 ≤ F.edgeFinset.card) {C : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, (extremalNumber n F : ℝ) ≤ C * (n : ℝ)) :
    ∃ c : ℝ, (1 / 2 : ℝ) ≤ c ∧ c ≤ C ∧
      Tendsto (fun n : ℕ => (extremalNumber n F : ℝ) / (n : ℝ)) atTop (𝓝 c) ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n F : ℝ))
        (fun n : ℕ => c * (n : ℝ)) := by
  have hne : F ≠ ⊥ := edgeFinset_nonempty.mp (Finset.card_pos.mp (by omega))
  obtain ⟨c, _, hcC, hlim⟩ := extremalNumber_ratio_limit_of_eventually_le F hne hC
  have hhalf : (1 / 2 : ℝ) ≤ c := by
    rw [← hlim.liminf_eq]
    exact affine_lower_le_liminf _ hlim.isBoundedUnder_le
      (half_mul_sub_one_le_extremalNumber F hedges)
  have hpos : 0 < c := lt_of_lt_of_le (by norm_num) hhalf
  exact ⟨c, hhalf, hcC, hlim, isEquivalent_linear_of_ratio_tendsto hpos.ne' hlim⟩

/-- Linear asymptotics from an eventual linear upper bound, now also for
forbidden graphs with multiple nontrivial connected components. -/
theorem extremalNumber_linear_asymptotic_of_eventually_le {V : Type*} [Fintype V]
    (F : SimpleGraph V) (hedges : 2 ≤ F.edgeFinset.card) {C : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, (extremalNumber n F : ℝ) ≤ C * (n : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n F : ℝ))
      (fun n : ℕ => c * (n : ℝ)) := by
  obtain ⟨c, hc, _, _, heq⟩ := extremalNumber_linear_limit_of_eventually_le F hedges hC
  exact ⟨c, lt_of_lt_of_le (by norm_num) hc, heq⟩

end Erdos713
