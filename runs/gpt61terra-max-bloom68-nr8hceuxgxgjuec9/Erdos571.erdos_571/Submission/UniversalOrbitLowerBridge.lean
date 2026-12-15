import Submission.ThetaFamilyLower
import Submission.ThetaFamilySharpUpper

/-!
# Generic all-large-power lower-bound bridge

This file extends the existing balanced rooted lower theorem to every larger
fixed disjoint power by actual containment. It contains no new upper-bound
claim and does not use the proposed subdivision transfer.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571UniversalOrbitLowerBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The lower API does not list root independence separately: balance and
a nonempty nonroot set already force every edge to meet a nonroot. -/
theorem root_cover_of_balanced
    (T : SimpleGraph V) (U : Finset V)
    (hbalanced : E571Greedy.BalancedDensity T U) (hU : U.Nonempty) :
    ∀ ⦃x y⦄, T.Adj x y → x ∈ U ∨ y ∈ U := by
  classical
  have hUpos : 0 < U.card := Finset.card_pos.mpr hU
  have hsub : E571Greedy.incidentEdges T U ⊆ T.edgeFinset := by
    intro e he
    exact ((E571Greedy.mem_incidentEdges_iff T U e).mp he).1
  have hmul : U.card * T.edgeFinset.card ≤ U.card * (E571Greedy.incidentEdges T U).card := by
    simpa only [Nat.mul_comm] using hbalanced U (by rfl)
  have hcard : T.edgeFinset.card ≤ (E571Greedy.incidentEdges T U).card :=
    Nat.le_of_mul_le_mul_left hmul hUpos
  have heq : E571Greedy.incidentEdges T U = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard
  intro x y hxy
  have he : s(x,y) ∈ E571Greedy.incidentEdges T U := by
    rw [heq]
    exact SimpleGraph.mem_edgeFinset.mpr (T.mem_edgeSet.mpr hxy)
  obtain ⟨_, z, hzU, hz⟩ := (E571Greedy.mem_incidentEdges_iff T U s(x,y)).mp he
  have hzxy : z = x ∨ z = y := by simpa only [Sym2.mem_iff] using hz
  rcases hzxy with rfl | rfl
  · exact Or.inl hzU
  · exact Or.inr hzU

/-- The polynomial lower estimate from `RootedPowerLower` holds with the same
`P`, `N`, and constant for all powers `p ≥ P`. -/
theorem integral_lower_all_large
    (T : SimpleGraph V) (U : Finset V) (b : ℕ)
    (hbalanced : E571Greedy.BalancedDensity T U) (hb : T.edgeFinset.card = b)
    (hbpos : 0 < b) (hsize : U.card < 2*b) (hU : U.Nonempty)
    (hno : ∀ v, ∃ w, T.Adj v w) (hbip : T.IsBipartite) :
    ∃ P N : ℕ, 0 < P ∧ ∀ p ≥ P, ∀ n ≥ N,
      n^(2*b-U.card) ≤ (2^b * (2^(b+1))^(2*b-U.card)) *
        (SimpleGraph.extremalNumber n (E571RootedPower.graph T U p))^b := by
  obtain ⟨P, N, hP, _, hbound⟩ :=
    E571RootedPower.balanced_family_and_power_extremal_lower_exists_degree T U b
      hbalanced hb hbpos hsize hU hno hbip
  refine ⟨P, N, hP, ?_⟩
  intro p hp n hn
  have h₀ := (hbound n hn).2.2
  have hmono : SimpleGraph.extremalNumber n (E571RootedPower.graph T U P) ≤
      SimpleGraph.extremalNumber n (E571RootedPower.graph T U p) :=
    (E571RootedPower.power_contained T U hp).extremalNumber_le
  exact h₀.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmono b))

/-- Conversion to the real exponent `2-|U|/b` for every fixed large power. -/
theorem rpow_lower_all_large
    (T : SimpleGraph V) (U : Finset V) (b : ℕ)
    (hbalanced : E571Greedy.BalancedDensity T U) (hb : T.edgeFinset.card = b)
    (hbpos : 0 < b) (hsize : U.card < 2*b) (hU : U.Nonempty)
    (hno : ∀ v, ∃ w, T.Adj v w) (hbip : T.IsBipartite) :
    ∃ P : ℕ, 0 < P ∧ ∀ p ≥ P,
      (fun n : ℕ => (n : ℝ)^(2-(U.card : ℝ)/(b : ℝ))) =O[atTop]
        (fun n : ℕ => (SimpleGraph.extremalNumber n (E571RootedPower.graph T U p) : ℝ)) := by
  obtain ⟨P, N, hP, hpoly⟩ := integral_lower_all_large T U b hbalanced hb
    hbpos hsize hU hno hbip
  let E := 2*b - U.card
  let C := 2^b * (2^(b+1))^E
  have hC : 0 < C := by dsimp [C]; positivity
  have hble : U.card ≤ 2*b := le_of_lt hsize
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hexp : (E : ℝ)/(b : ℝ) = 2-(U.card : ℝ)/b := by
    dsimp [E]
    rw [Nat.cast_sub hble, Nat.cast_mul]
    push_cast
    field_simp
  refine ⟨P, hP, ?_⟩
  intro p hp
  apply Asymptotics.IsBigO.of_bound (C : ℝ)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hpoly' : n^E ≤ C * (SimpleGraph.extremalNumber n (E571RootedPower.graph T U p))^b := by
    simpa only [E, C] using hpoly p hp n hn
  have hreal := E571LowerDensity.rpow_le_of_integral_power_bound n
    (SimpleGraph.extremalNumber n (E571RootedPower.graph T U p)) b E C hbpos hC hpoly'
  rw [hexp] at hreal
  have hn0 : (0 : ℝ) ≤ (n : ℝ)^(2-(U.card : ℝ)/b) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have he0 : (0 : ℝ) ≤ SimpleGraph.extremalNumber n (E571RootedPower.graph T U p) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn0, abs_of_nonneg he0] using hreal

end E571UniversalOrbitLowerBridge

#print axioms E571RootedPower.balanced_finite_bipartite_power_lower
#print axioms E571RootedPower.power_contained
#print axioms E571ThetaFamilySharpUpper.theta_upper_all_p
#print axioms E571UniversalOrbitLowerBridge.root_cover_of_balanced
#print axioms E571UniversalOrbitLowerBridge.integral_lower_all_large
#print axioms E571UniversalOrbitLowerBridge.rpow_lower_all_large
