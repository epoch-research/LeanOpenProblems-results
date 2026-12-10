import Submission.SparseHalf.Averaging

/-!
The large-independent-set component of the sparse-half problem.
This is not a proof of the unrestricted Erdős problem 128.

All weights are arbitrary nonnegative real numbers, of total mass one.
No vertex splitting, rationality, positivity of individual weights, or parity
assumption is required. `energy` counts unordered edges, not ordered edges.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace SparseHalf
open Finset SparseHalfLocal
variable {V : Type*} [Fintype V]

theorem independent_half (G : SimpleGraph V) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (A : Finset V) (hA : G.IsIndepSet (A : Set V))
    (ha : 1/2 ≤ mass (restrict w A)) :
    ∃ x, Half w x ∧ energy G x = 0 := by
  let a := mass (restrict w A)
  have ha0 : 0 < a := by dsimp [a]; linarith
  let c := (1/2 : ℝ)/a
  have hc0 : 0 ≤ c := div_nonneg (by norm_num) ha0.le
  have hc1 : c ≤ 1 := (div_le_one ha0).mpr ha
  let x := fun v ↦ c * restrict w A v
  have hE : energy G (restrict w A) = 0 := by
    apply energy_independent G (A : Set V) _ hA
    intro v hv
    classical
    by_contra hn
    exact hv (by simp [restrict, show v ∉ A from hn])
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · intro v
    have hn := restrict_nonneg hw A v
    have hl := restrict_le hw A v
    constructor
    · exact mul_nonneg hc0 hn
    · dsimp [x]; nlinarith
  · change mass x = 1/2
    rw [show x = fun v ↦ c * restrict w A v from rfl, mass_smul]
    exact div_mul_cancel₀ _ (ne_of_gt ha0)
  · dsimp [x]
    rw [energy_smul, hE, mul_zero]

/-- Source theorem for a maximum-weight independent set of mass in [3/8,1/2). -/
theorem half_of_max_independent (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hw1 : mass w = 1)
    (A : Finset V) (hA : G.IsIndepSet (A : Set V))
    (hmax : ∀ C : Finset V, G.IsIndepSet (C : Set V) →
      mass (restrict w C) ≤ mass (restrict w A))
    (ha0 : 3/8 ≤ mass (restrict w A)) (ha1 : mass (restrict w A) < 1/2) :
    ∃ x, Half w x ∧ energy G x ≤ mass (restrict w A)/2*(1/2-mass (restrict w A)) := by
  let a := mass (restrict w A)
  obtain hearly | ⟨B, hAB, hab, hb, heB, hstop⟩ := greedy G w hw A hA ha1.le
  · obtain ⟨x, hx, he⟩ := hearly
    refine ⟨x, hx, he.trans ?_⟩
    have hp := mul_nonneg (show 0 ≤ 1/2-a by dsimp [a]; linarith)
      (show 0 ≤ 3*a-1 by dsimp [a]; linarith)
    change (1/2-a)^2 ≤ a/2*(1/2-a)
    nlinarith
  · obtain ⟨D, hD, hbox, hd, hdeg⟩ := low_capacity G hG w hw hw1 a ha1 hmax B hb hstop
    by_cases hc : ∃ v, 1/2-mass (restrict w B) ≤ degree G D v
    · obtain ⟨v, hv⟩ := hc
      obtain ⟨x, hx, he⟩ := high_neighbor_completion G hG w (restrict w B) D
        (restrict_nonneg hw B) hD hbox hb (fun v hv ↦ (hdeg v hv).2) v hv
      refine ⟨x, hx, ?_⟩
      have har := first_case_arithmetic a (mass (restrict w B)) ha0 hab
      dsimp [a] at har
      linarith
    · push Not at hc
      exact averaged_completion G hG w (restrict w B) D a (by dsimp [a]; linarith)
        ha1 hab hb (restrict_nonneg hw B) hD hbox hd heB hdeg (fun v ↦ (hc v).le)

/-- Weighted large-independence theorem, with a supplied lower bound on independent
mass. The supplied independent set need not be maximum. -/
theorem weighted_large_independent_half (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hw1 : mass w = 1)
    (ρ : ℝ) (hρ0 : 3/8 ≤ ρ) (hρ1 : ρ ≤ 1/2)
    (hI : ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ ρ ≤ mass (restrict w I)) :
    ∃ x : V → ℝ, Half w x ∧ energy G x ≤ ρ/2*(1/2-ρ) := by
  obtain ⟨I, hI, hρI⟩ := hI
  obtain ⟨A, hA, hmax⟩ := exists_max_independent G w
  have hρA : ρ ≤ mass (restrict w A) := hρI.trans (hmax I hI)
  by_cases ha : 1/2 ≤ mass (restrict w A)
  · obtain ⟨x, hx, he⟩ := independent_half G w hw A hA ha
    refine ⟨x, hx, ?_⟩
    rw [he]
    exact mul_nonneg (by linarith) (by linarith)
  · have ha1 : mass (restrict w A) < 1/2 := lt_of_not_ge ha
    obtain ⟨x, hx, he⟩ := half_of_max_independent G hG w hw hw1 A hA hmax
      (hρ0.trans hρA) ha1
    refine ⟨x, hx, he.trans ?_⟩
    have hp := mul_nonneg (sub_nonneg.mpr hρA)
      (show 0 ≤ mass (restrict w A)+ρ-1/2 by linarith)
    nlinarith

/-- Arbitrary real-weight version of the two-fifths sparse-half component. -/
theorem weighted_two_fifths (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hw1 : mass w = 1)
    (hI : ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ (2:ℝ)/5 ≤ mass (restrict w I)) :
    ∃ x : V → ℝ, Half w x ∧ energy G x ≤ 1/50 := by
  have hh := weighted_large_independent_half G hG w hw hw1 (2/5) (by norm_num) (by norm_num) hI
  norm_num at hh
  exact hh

end SparseHalf
