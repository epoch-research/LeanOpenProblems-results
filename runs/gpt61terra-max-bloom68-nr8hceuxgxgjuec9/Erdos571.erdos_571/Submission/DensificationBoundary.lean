import Submission.DensificationUpper
import Submission.SquareLower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A necessary restriction on the upper-transfer parameter

The one-edge graph has extremal number zero.  Adding one universal vertex
on each side produces a graph containing a four-cycle, which has extremal
number `Ω(n^(3/2))`.  Thus the naive formula at `α = 2` would predict the
false upper bound `O(n^(4/3))`.  In particular, the hypothesis `α ≤ 1` in
the upper-transfer theorem is not an artifact of the proof.
-/

open SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571DensificationBoundary

/-- The connected, properly two-coloured graph consisting of one edge. -/
def edgePattern : SimpleGraph Bool := ⊤

theorem edgePattern_connected : edgePattern.Connected := by
  letI : Nonempty Bool := ⟨false⟩
  refine ⟨?_⟩
  intro x y
  by_cases h : x = y
  · subst y
    exact SimpleGraph.Reachable.rfl
  · have hxy : edgePattern.Adj x y := by simpa [edgePattern] using h
    exact hxy.reachable

theorem edgePattern_proper :
    ∀ ⦃x y⦄, edgePattern.Adj x y → id x ≠ id y := by
  intro x y h
  simpa [edgePattern] using h

/-- Any edge of a host is a non-induced copy of the one-edge pattern. -/
def edgeCopyOfAdj {V : Type*} (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y) :
    edgePattern.Copy G := by
  let f : Bool → V := fun b => if b then y else x
  have hinj : Function.Injective f := by
    intro a b hab
    cases a <;> cases b <;> simp_all [f, hxy.ne]
  refine ⟨⟨f, ?_⟩, hinj⟩
  intro a b hab
  cases a <;> cases b <;> simp_all [f, edgePattern, hxy.symm]

/-- Forbidding a single edge forces the host to be edgeless. -/
theorem extremalNumber_edgePattern_zero (n : ℕ) :
    SimpleGraph.extremalNumber n edgePattern = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  have h := (SimpleGraph.extremalNumber_le_iff (V := Fin n) edgePattern 0).mpr (by
    intro G _ hfree
    have hbot : G = ⊥ := le_antisymm (by
      intro x y hxy
      exact (hfree ⟨edgeCopyOfAdj G hxy⟩).elim) bot_le
    have hempty : G.edgeFinset = ∅ := SimpleGraph.edgeFinset_eq_empty.mpr hbot
    rw [hempty]
    simp)
  simpa only [Fintype.card_fin] using h

/-- The four-cycle maps around the old edge and the new universal edge. -/
def cycleToDensification : Fin 4 → E571Densification.Vertex Bool 1 :=
  ![.inl false, .inl true, .inr (false,0), .inr (true,0)]

theorem cycle_contained_densified_edge :
    (SimpleGraph.cycleGraph 4).IsContained (E571Densification.graph edgePattern id 1) := by
  refine ⟨⟨⟨cycleToDensification, ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [cycleToDensification, E571Densification.graph, edgePattern,
        SimpleGraph.cycleGraph_adj] <;>
      exact (by decide : (-2 : Fin 4) ≠ 1) hij
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [cycleToDensification]

/-- Strictly smaller real powers of `n` are little-o at infinity. -/
theorem nat_rpow_isLittleO {r s : ℝ} (hrs : r < s) :
    (fun n : ℕ => (n : ℝ)^r) =o[atTop] (fun n : ℕ => (n : ℝ)^s) := by
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ)^s = 0 → (n : ℝ)^r = 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hne : (n : ℝ)^s ≠ 0 := (Real.rpow_pos_of_pos hnpos s).ne'
    exact fun h => (hne h).elim
  apply (Asymptotics.isLittleO_iff_tendsto' hev).mpr
  have hlim := (tendsto_rpow_neg_atTop (sub_pos.mpr hrs)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have heq : -(s-r) = r-s := by ring
  rw [heq] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact Real.rpow_sub hnpos r s

/-- The four-cycle lower bound applies to the densified edge. -/
theorem cycle_extremal_isBigO_densified_edge :
    (fun n : ℕ => (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ)) =O[atTop]
      (fun n : ℕ => (SimpleGraph.extremalNumber n
        (E571Densification.graph edgePattern id 1) : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [] with n
  have h := cycle_contained_densified_edge.extremalNumber_le (n := n)
  have h' : (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ) ≤
      SimpleGraph.extremalNumber n (E571Densification.graph edgePattern id 1) := by
    exact_mod_cast h
  have h₁ : (0 : ℝ) ≤ SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) :=
    Nat.cast_nonneg _
  have h₂ : (0 : ℝ) ≤ SimpleGraph.extremalNumber n
      (E571Densification.graph edgePattern id 1) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg h₂, one_mul] using h'

/-- For every `α > 1`, the one-edge graph satisfies the putative base
hypothesis but its densification violates the predicted upper bound. -/
theorem alpha_gt_one_counterexample (α : ℝ) (hα : 1 < α) :
    edgePattern.Connected ∧
    (∀ ⦃x y⦄, edgePattern.Adj x y → id x ≠ id y) ∧
    ((fun n : ℕ => (SimpleGraph.extremalNumber n edgePattern : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2-α))) ∧
    ¬ ((fun n : ℕ => (SimpleGraph.extremalNumber n
        (E571Densification.graph edgePattern id 1) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2-α/(1+α)))) := by
  refine ⟨edgePattern_connected, edgePattern_proper, ?_, ?_⟩
  · apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [] with n
    simp [extremalNumber_edgePattern_zero]
  · intro hwrong
    have hden : 0 < 1+α := by linarith
    have hfrac : (1 : ℝ)/2 < α/(1+α) := by
      apply (lt_div_iff₀ hden).mpr
      linarith
    have hpred : 2-α/(1+α) < (3 : ℝ)/2 := by linarith
    have hlarge : (fun n : ℕ => (n : ℝ)^((3 : ℝ)/2)) =O[atTop]
        (fun n : ℕ => (n : ℝ)^(2-α/(1+α))) :=
      (E571SquareLower.rpow_three_halves_isBigO.trans
        cycle_extremal_isBigO_densified_edge).trans hwrong
    have hsmall := nat_rpow_isLittleO hpred
    have hnonzero : ∃ᶠ n : ℕ in atTop, (n : ℝ)^(2-α/(1+α)) ≠ 0 := by
      apply Filter.Eventually.frequently
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      exact (Real.rpow_pos_of_pos hnpos _).ne'
    exact (hsmall.not_isBigO hnonzero) hlarge

/-- In particular, `α = 2` would incorrectly predict exponent `4/3`. -/
theorem alpha_two_counterexample :
    edgePattern.Connected ∧
    (∀ ⦃x y⦄, edgePattern.Adj x y → id x ≠ id y) ∧
    ((fun n : ℕ => (SimpleGraph.extremalNumber n edgePattern : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2-(2 : ℝ)))) ∧
    ¬ ((fun n : ℕ => (SimpleGraph.extremalNumber n
        (E571Densification.graph edgePattern id 1) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2-(2 : ℝ)/(1+2)))) :=
  alpha_gt_one_counterexample 2 (by norm_num)

end E571DensificationBoundary
