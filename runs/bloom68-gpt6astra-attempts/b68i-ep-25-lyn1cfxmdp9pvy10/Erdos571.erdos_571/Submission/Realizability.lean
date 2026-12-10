import Submission.AnchoredUpper
import Submission.AnchoredBalanced
import Submission.BalancedLower
import Submission.RealizabilityBase
import Submission.DensityArithmetic

/-!
# Realizing all rational extremal exponents

The arithmetic induction retains a connected balanced rooted graph with exact
nonroot and edge counts and upper bounds for every sufficiently large fixed
power. Anchored subdivisions preserve this invariant. The general balanced
rooted lower bound then gives a single fixed graph with matching bounds.
-/

namespace Erdos571Proof

open SimpleGraph

/-- The invariant used in the arithmetic induction. All graphs and power
thresholds are fixed independently of the order of the host graph. -/
def BalancedlyRealizable (a b : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧
  ∃ (R U : Type) (_ : Fintype R) (_ : Fintype U) (_ : Nonempty R) (_ : Nonempty U),
    ∃ (F : RootedGraph R U) (_fc : F.Bicoloring),
      F.graph.Connected ∧ F.Balanced ∧ Fintype.card U = a ∧ F.edgeCount = b ∧
      ∃ T : ℕ, 2 ≤ T ∧ ∀ t : ℕ, T ≤ t →
        HasExtremalUpper (F.power t).graph (2 - (a : ℝ) / (b : ℝ))

/-- The rooted edge supplies the initial pair. Its positive powers of size at
least two are stars with a linear extremal upper bound. -/
theorem balancedlyRealizable_one : BalancedlyRealizable 1 1 := by
  refine ⟨by decide, le_rfl, Unit, Unit, inferInstance, inferInstance,
    inferInstance, inferInstance, baseRooted, baseRooted_bicoloring,
    baseRooted_connected, baseRooted_balanced, rfl, baseRooted_edgeCount,
    2, le_rfl, ?_⟩
  intro t ht
  convert baseRooted_power_hasExtremalUpper ht using 1
  norm_num

/-- The two forms of the exponent produced by the anchored operation agree. -/
theorem anchored_exponent_identity {a b k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hk : 1 ≤ k) :
    1 + 1 / ((k : ℝ) + 2 - (2 - (a : ℝ) / (b : ℝ))) =
      2 - ((a + (k - 1) * b : ℕ) : ℝ) / ((a + k * b : ℕ) : ℝ) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : (k : ℝ) + 2 - (2 - (a : ℝ) / (b : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos haR hbR
    linarith
  have hnew : (a : ℝ) + (k : ℝ) * (b : ℝ) ≠ 0 := by positivity
  push_cast
  rw [Nat.cast_sub hk]
  push_cast
  have hnew' : (b : ℝ) * (k : ℝ) + (a : ℝ) ≠ 0 := by positivity
  field_simp [hden, hnew, hnew', hbR.ne']
  ring_nf
  field_simp [hnew']
  ring

/-- Anchored subdivisions preserve the balanced realizability invariant. -/
theorem BalancedlyRealizable.anchored {a b : ℕ} (h : BalancedlyRealizable a b)
    (k : ℕ) (hk : 1 ≤ k) :
    BalancedlyRealizable (a + (k - 1) * b) (a + k * b) := by
  classical
  obtain ⟨ha, hab, R, U, iR, iU, nR, nU, F, fc, hconn, hbal, hcard, hedge,
    T, hT, hupper⟩ := h
  let := iR
  let := iU
  let := nR
  let := nU
  have hb : 0 < b := ha.trans_le hab
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hγ : 1 ≤ 2 - (a : ℝ) / (b : ℝ) := by
    have hdiv : (a : ℝ) / (b : ℝ) ≤ 1 := (div_le_one₀ hbR).mpr habR
    linarith
  have hγ2 : 2 - (a : ℝ) / (b : ℝ) < 2 := by
    have hdiv : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos haR hbR
    linarith
  let F' := AnchoredGraph.P F fc k
  refine ⟨by omega, Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.sub_le k 1)) a,
    AnchoredGraph.PRoot F fc, AnchoredGraph.PNonroot F fc k,
    inferInstance, inferInstance, inferInstance, inferInstance,
    F', AnchoredGraph.P.bicoloring F fc k,
    AnchoredGraph.P.connected F fc k (by omega) hconn,
    AnchoredGraph.P.balanced F fc k hk hbal, ?_, ?_, T, hT, ?_⟩
  · simpa only [hcard, hedge] using AnchoredGraph.P.card_nonroots F fc k
  · simpa only [hcard, hedge] using AnchoredGraph.P.edgeCount F fc k
  · intro t ht
    have htpos : 0 < t := by omega
    have hpc := F.power_connected htpos hconn
    have hnb : (F.power t).graph ≠ ⊥ := by
      obtain ⟨y, hy⟩ := F.power_noIsolates htpos hconn
        (Sum.inl (Classical.choice (inferInstance : Nonempty R)))
      intro he
      simp only [he, bot_adj] at hy
    have hQ := anchored_upper (F.power t).graph (F.powerColoring fc t)
      hpc hnb hγ hγ2 hk (hupper t ht)
    have hP := HasExtremalUpper.of_isContained
      (AnchoredGraph.P.power_isContained_Q F fc k t) hQ
    simpa only [anchored_exponent_identity ha hb hk] using hP

/-- Every positive ordered coprime pair is realized by this fixed-graph invariant. -/
theorem balancedlyRealizable_of_coprime {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hcop : a.Coprime b) : BalancedlyRealizable a b :=
  coprime_pair_closure balancedlyRealizable_one
    (fun _ _ k hk h => h.anchored k hk) ha hab hcop

/-- Matching upper and lower bounds for a single power, relabelled onto a finite
initial segment. This is where a sufficiently large fixed power is chosen. -/
theorem BalancedlyRealizable.exists_graph {a b : ℕ} (h : BalancedlyRealizable a b) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta Filter.atTop
        (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / (b : ℝ))) := by
  classical
  obtain ⟨_ha, hab, R, U, iR, iU, nR, nU, F, fc, hconn, hbal, hcard, hedge,
    T, _hT, hupper⟩ := h
  let := iR
  let := iU
  let := nR
  let := nU
  have habF : Fintype.card U ≤ F.edgeCount := by simpa only [hcard, hedge] using hab
  obtain ⟨L, _hL, hlower⟩ := F.exists_power_hasExtremalLower hconn hbal fc habF
  let t := max T L
  have hU := hupper t (le_max_left _ _)
  have hL := hlower t (le_max_right _ _)
  rw [hcard, hedge] at hL
  have hB := F.power_isBipartite t (F.isBipartite_iff_nonempty_bicoloring.mpr ⟨fc⟩)
  exact exists_fin_graph_of_extremal_bounds hB hU hL

/-- Every rational exponent in the stated interval is realized by one finite
bipartite forbidden graph. -/
theorem rational_extremal_exponents (α : ℚ) (hα₁ : 1 ≤ α) (hα₂ : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta Filter.atTop
        (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  obtain ⟨a, b, ha, _hb, hab, hcop, heq⟩ := rational_density_representation α hα₁ hα₂
  rw [heq]
  exact (balancedlyRealizable_of_coprime ha hab hcop).exists_graph

end Erdos571Proof
