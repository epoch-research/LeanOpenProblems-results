import Submission.ProtectedRotationQuantile
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# One fixed subpower cutoff, independent of the graph

The cutoff is existential rather than a huge explicit numeral. It is chosen
once from the analytic estimate `96 h (log h)^2 ≤ h^(1001/1000)` and the fixed
lower cutoff `ceil(exp 32)`. `subpowerCutoff` has no graph or vertex-type
parameter. Thus the density constant `4`, exponent and cutoff all precede
and are independent of the graph quantifiers.
-/

set_option autoImplicit false

universe u

namespace ProtectedRotation

open SimpleGraph
open Filter

/-- One graph-independent integer cutoff for the exact requested exponent. -/
theorem exists_polylog_subpower_cutoff :
    ∃ H₀ : ℕ, ⌈Real.exp 32⌉₊ ≤ H₀ ∧
      ∀ h : ℕ, H₀ ≤ h →
        96 * (h : ℝ) * (Real.log h) ^ 2 ≤ (h : ℝ) ^ (1001 / 1000 : ℝ) := by
  have hsmall := isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (show (0 : ℝ) < 1 / 1000 by norm_num)
  have hevent := hsmall.bound (show (0 : ℝ) < 1 / 96 by norm_num)
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨max ⌈Real.exp 32⌉₊ (max 1 ⌈b⌉₊), le_max_left _ _, ?_⟩
  intro h hh
  have hh1 : 1 ≤ h := (le_max_left 1 ⌈b⌉₊).trans ((le_max_right _ _).trans hh)
  have hhb : ⌈b⌉₊ ≤ h := (le_max_right 1 ⌈b⌉₊).trans ((le_max_right _ _).trans hh)
  have hx : 0 < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hbr : b ≤ (h : ℝ) := (Nat.le_ceil b).trans (by exact_mod_cast hhb)
  have hbound := hb (h : ℝ) hbr
  simp only [Real.rpow_two, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (Real.log (h : ℝ))),
    abs_of_nonneg (Real.rpow_nonneg hx.le (1 / 1000))] at hbound
  have hm := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 96 * (h : ℝ) by positivity)
  have hmul : 96 * (h : ℝ) * (Real.log h) ^ 2 ≤ (h : ℝ) * (h : ℝ) ^ (1 / 1000 : ℝ) := by
    nlinarith
  calc
    96 * (h : ℝ) * (Real.log h) ^ 2 ≤ (h : ℝ) * (h : ℝ) ^ (1 / 1000 : ℝ) := hmul
    _ = (h : ℝ) ^ (1001 / 1000 : ℝ) := by
      rw [show (1001 / 1000 : ℝ) = 1 + 1 / 1000 by norm_num,
        Real.rpow_add hx, Real.rpow_one]

/-- Fixed before the vertex type and graph. No explicit numerical value is
claimed for this choice. -/
noncomputable def subpowerCutoff : ℕ := Classical.choose exists_polylog_subpower_cutoff

theorem subpowerCutoff_large : ⌈Real.exp 32⌉₊ ≤ subpowerCutoff :=
  (Classical.choose_spec exists_polylog_subpower_cutoff).1

theorem polylog_le_subpower {h : ℕ} (hh : subpowerCutoff ≤ h) :
    96 * (h : ℝ) * (Real.log h) ^ 2 ≤ (h : ℝ) ^ (1001 / 1000 : ℝ) :=
  (Classical.choose_spec exists_polylog_subpower_cutoff).2 h hh

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Adaptive original-star dichotomy with the once-fixed density constant
`4`, exponent `1001/1000`, and graph-independent `subpowerCutoff`. -/
theorem heavy_cycle_or_adaptive_subpower (hδ : subpowerCutoff ≤ G.minDegree) :
    (∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ 2 ≤ cycleWeight G C) ∨
    ∃ (P : Finset V) (h : ℕ),
      P.Nonempty ∧ IsDegreeMinimum G P h ∧ subpowerCutoff ≤ h ∧
      (closedNeighborhood G P).card ≤ 4 * P.card ∧
      ((closedNeighborhood G P).card : ℝ) ≤ (h : ℝ) ^ (1001 / 1000 : ℝ) := by
  rcases heavy_cycle_or_adaptive_polylog (subpowerCutoff_large.trans hδ) with hheavy | hpatch
  · exact Or.inl hheavy
  · obtain ⟨P, h, hP, hm, _, hfour, hpoly⟩ := hpatch
    have hh : subpowerCutoff ≤ h := hδ.trans hm.minDegree_le
    exact Or.inr ⟨P, h, hP, hm, hh, hfour, hpoly.trans (polylog_le_subpower hh)⟩

/-- Heavy-free subpower extraction at the same fixed cutoff. -/
theorem adaptive_subpower_of_all_cycles_light (hδ : subpowerCutoff ≤ G.minDegree)
    (hlight : ∀ (u : V) (C : G.Walk u u), C.IsCycle → cycleWeight G C < 2) :
    ∃ (P : Finset V) (h : ℕ),
      P.Nonempty ∧ IsDegreeMinimum G P h ∧ subpowerCutoff ≤ h ∧
      (closedNeighborhood G P).card ≤ 4 * P.card ∧
      ((closedNeighborhood G P).card : ℝ) ≤ (h : ℝ) ^ (1001 / 1000 : ℝ) := by
  rcases heavy_cycle_or_adaptive_subpower hδ with ⟨u, C, hC, hw⟩ | hp
  · exact (not_lt_of_ge hw (hlight u C hC)).elim
  · exact hp

end Graph

/-- Explicit quantifier order: one cutoff works for *all* finite graphs and
vertex types in the universe. In particular it is not chosen after the graph. -/
theorem exists_uniform_subpower_cutoff :
    ∃ H₀ : ℕ, ⌈Real.exp 32⌉₊ ≤ H₀ ∧
      ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
        (H : SimpleGraph W) [DecidableRel H.Adj], H₀ ≤ H.minDegree →
        (∃ (u : W) (C : H.Walk u u), C.IsCycle ∧ 2 ≤ cycleWeight H C) ∨
        ∃ (P : Finset W) (h : ℕ),
          P.Nonempty ∧ IsDegreeMinimum H P h ∧ H₀ ≤ h ∧
          (closedNeighborhood H P).card ≤ 4 * P.card ∧
          ((closedNeighborhood H P).card : ℝ) ≤ (h : ℝ) ^ (1001 / 1000 : ℝ) := by
  refine ⟨subpowerCutoff, subpowerCutoff_large, ?_⟩
  intro W _ _ _ H _ hH
  exact heavy_cycle_or_adaptive_subpower hH

end ProtectedRotation
