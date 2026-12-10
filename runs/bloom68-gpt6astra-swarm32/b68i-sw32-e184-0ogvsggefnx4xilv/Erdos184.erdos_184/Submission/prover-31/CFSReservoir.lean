import Submission.CFSLayerGrowth
import Submission.CFSReservoirRouting
import Submission.CFSNumeric
import Submission.SmallHittingPool

/-!
# Existence of a robust small CFS reservoir

This module combines actual cut-expansion growth, finite Bernoulli sampling, and
rank descent. It constructs the reservoir and every requested connector; neither
probability nor routing existence is a hypothesis of the final theorem.
-/

namespace CFS

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Sample simultaneously the predecessor sets of every root's layering and all
ordinary neighbor sets. There are at most `n^2+n` requirements. -/
theorem exists_pool_for_layerings (G : SimpleGraph V) {L Q : ℕ}
    (C : ∀ root : V, Layering G root L Q) (p : ℝ) (R : ℕ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpn : 0 < p * (Fintype.card V : ℝ))
    (hN : ∀ v, Q ≤ (G.neighborFinset v).card)
    (hthreshold : 2 * (R : ℝ) ≤ p * (Q : ℝ))
    (hfailure : ((Fintype.card V : ℝ)^2 + Fintype.card V) *
      Real.exp (-(p * (Q : ℝ)) / 8) < 1 / 4) :
    ∃ U : Finset V,
      (U.card : ℝ) < 2 * p * (Fintype.card V : ℝ) ∧
      (∀ v, R ≤ (G.neighborFinset v ∩ U).card) ∧
      (∀ root v, 2 ≤ (C root).rank v →
        R ≤ (predecessors G (C root).rank v ∩ U).card) := by
  classical
  let A : Finset (V ⊕ (V × V)) := Finset.univ.filter (fun i ↦
    match i with
    | .inl _ => True
    | .inr z => 2 ≤ (C z.1).rank z.2)
  let N : V ⊕ (V × V) → Finset V := fun i ↦
    match i with
    | .inl v => G.neighborFinset v
    | .inr z => predecessors G (C z.1).rank z.2
  have hsize : ∀ i ∈ A, (Q : ℝ) ≤ ((N i).card : ℝ) := by
    intro i hi
    cases i with
    | inl v => exact_mod_cast hN v
    | inr z =>
      have hz : 2 ≤ (C z.1).rank z.2 := (Finset.mem_filter.mp hi).2
      exact_mod_cast (C z.1).pred_card_ge z.2 hz
  have hcard : (A.card : ℝ) ≤ (Fintype.card V : ℝ)^2 + Fintype.card V := by
    have h := Finset.card_le_univ A
    simp only [Fintype.card_sum, Fintype.card_prod] at h
    exact_mod_cast (show A.card ≤ Fintype.card V ^ 2 + Fintype.card V by
      simpa [pow_two, Nat.add_comm] using h)
  have hfail : (A.card : ℝ) * Real.exp (-(p * (Q : ℝ)) / 8) < 1 / 4 :=
    (mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)).trans_lt hfailure
  obtain ⟨U, hU, hhit⟩ := OwnedSpokeSampling.exists_small_pool_hits A N p (Q : ℝ) R
    hp0 hp1 hpn hsize hthreshold hfail
  refine ⟨U, hU, ?_, ?_⟩
  · intro v
    exact hhit (.inl v) (by simp [A])
  · intro root v hv
    exact hhit (.inr (root, v)) (by simp [A, hv])

/-- A reservoir can connect any distinct outside endpoints after bounded vertex
and internal-edge deletions. The edge-touch requirement excludes unsafe direct
outside edges when the connector is used to close an outside path. -/
def RobustReservoir (G : SimpleGraph V) (U : Finset V)
    (lengthBound vertexBudget edgeBudget : ℕ) : Prop :=
  ∀ (W : Finset V) (E : Finset (Sym2 V)),
    W ⊆ U → W.card ≤ vertexBudget → E ⊆ G.edgeFinset → InternalEdges E U →
    E.card ≤ edgeBudget →
    ∀ x y : V, x ∉ U → y ∉ U → x ≠ y →
      ∃ p : G.Walk x y,
        p.IsPath ∧ 2 ≤ p.length ∧ p.length ≤ lengthBound ∧
        (∀ v ∈ p.support, v = x ∨ v = y ∨ (v ∈ U ∧ v ∉ W)) ∧
        (∀ e ∈ p.edges, e ∉ E) ∧
        (∀ e ∈ p.edges, ∃ v ∈ e, v ∈ U)

/-- Explicit integer-parameter robust reservoir theorem, in the nontrivial order
range. Its vertex cardinality is strictly below `2*n/m`. -/
theorem exists_robust_reservoir_of_two_le (G : SimpleGraph V) (m : ℕ)
    (hm : 4 ≤ m) (hn2 : 2 ≤ Fintype.card V)
    (hn : Fintype.card V ≤ m ^ 9) (hexp : CutExpansion G (Numeric.s m)) :
    ∃ U : Finset V,
      (U.card : ℝ) < 2 * Numeric.p m * (Fintype.card V : ℝ) ∧
      RobustReservoir G U (Numeric.L m + 2) 4
        (Fintype.card V * (Numeric.L m + 2)) := by
  classical
  let C : ∀ root : V, Layering G root (Numeric.L m + 1) (Numeric.q m) := fun root ↦
    Classical.choice (layering_of_cutExpansion G (Numeric.s m) (Numeric.q m) (Numeric.L m)
      (Numeric.q_pos hm) (Numeric.four_mul_n_mul_q_le_s_sq hn)
      (Numeric.n_le_q_mul_L hn) (Numeric.two_mul_q_le_s hm) hexp root)
  have hN (v : V) : Numeric.q m ≤ (G.neighborFinset v).card := by
    have hdeg := hexp.growthNeighbors_univ_card_ge hn2 v
    have heq : growthNeighbors G Finset.univ v = G.neighborFinset v := by
      ext w
      simp only [mem_growthNeighbors, Finset.mem_univ, true_and, G.mem_neighborFinset]
    rw [heq] at hdeg
    have hqs := Numeric.two_mul_q_le_s hm
    omega
  obtain ⟨U, hU, hneighbors, hpred⟩ := exists_pool_for_layerings G C (Numeric.p m)
    (Numeric.R m) (Numeric.p_nonneg m) (Numeric.p_le_one hm)
    (Numeric.p_mul_n_pos hm (by omega)) hN (Numeric.two_mul_R_le_p_mul_q hm)
    (Numeric.failure_probability_lt_quarter hm hn)
  refine ⟨U, hU, ?_⟩
  intro W E hWU hW hE hEU hEcard x y hx hy hxy
  have hbudget : 2 * E.card ≤ Numeric.τ m * Numeric.H m :=
    (Nat.mul_le_mul_left 2 hEcard).trans (Numeric.two_mul_usage_le_tau_mul_H hm hn)
  have hmargin : W.card + Numeric.H m + Numeric.τ m < Numeric.R m := by
    have h := Numeric.reservoir_margin hm
    omega
  exact (C y).exists_reservoir_path U W E hE hEU hWU hy hx hxy
    (Numeric.tau_pos hm) hbudget hmargin (hpred y) (hneighbors x)

/-- Every finite expanding graph has a small robust reservoir. Empty and singleton
vertex types are included: their empty reservoir has no distinct outside pair. -/
theorem exists_robust_reservoir (G : SimpleGraph V) (m : ℕ)
    (hm : 4 ≤ m) (hn : Fintype.card V ≤ m ^ 9)
    (hexp : CutExpansion G (8 * m ^ 8)) :
    ∃ U : Finset V,
      m * U.card ≤ 2 * Fintype.card V ∧
      RobustReservoir G U (m ^ 2 + 2) 4 (Fintype.card V * (m ^ 2 + 2)) := by
  classical
  by_cases hn2 : 2 ≤ Fintype.card V
  · obtain ⟨U, hU, hrobust⟩ := exists_robust_reservoir_of_two_le G m hm hn2 hn hexp
    refine ⟨U, ?_, hrobust⟩
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hm0 : (m : ℝ) ≠ 0 := hmpos.ne'
    have hmul := mul_lt_mul_of_pos_left hU hmpos
    have heq : (m : ℝ) * (2 * Numeric.p m * Fintype.card V) =
        2 * Fintype.card V := by
      unfold Numeric.p
      field_simp
    rw [heq] at hmul
    exact_mod_cast hmul.le
  · let : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨∅, by simp, ?_⟩
    intro W E hWU hW hE hEU hEcard x y hx hy hxy
    exact False.elim (hxy (Subsingleton.elim x y))

end CFS
