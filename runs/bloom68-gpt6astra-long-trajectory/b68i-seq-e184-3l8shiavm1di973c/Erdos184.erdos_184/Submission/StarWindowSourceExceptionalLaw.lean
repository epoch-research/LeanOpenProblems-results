import Submission.StarWindowSourceReturnLaw
import Submission.StarWindowReturnExceptionalHistory

/-!
# Actual exceptional adapted return-load law

Rates are collected by the ORIGINAL (source-host, port) keys and the same
prospective source coefficients proved before sampling. The actual history
kernel has predictable target budget at most `2W`, giving `Y <= 4W+s`, hence
the common conservative `Bret`. No request independence or conditioning on
future success appears. The theorem covers ALL source hosts in one history.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSource
open StarWindowAtom StarWindowReturn StarWindowFiniteKernel StarWindowScalar
variable {V H : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
variable (G : SimpleGraph V) (A X S : Finset V) (home : V → Option H)

def exceptionalSelectedLoad (i : H) (y : V) : ℝ := ∑ x ∈ exceptionalProspectivePorts G A X home i y,
  (selectedCount S (exceptionalRow G A home i x) : ℝ) / (exceptionalRow G A home i x).card

def exceptionalRate (i : H) (y : V) (key : H × V) : ℝ :=
  if key.1 = i then if key.2 ∈ exceptionalProspectivePorts G A X home i y then
    2 / (exceptionalRow G A home i key.2).card else 0 else 0

lemma exceptionalRate_nonneg (i : H) (y : V) (key : H × V) : 0 ≤ exceptionalRate G A X home i y key := by
  unfold exceptionalRate
  split_ifs <;> positivity

variable {n : ℕ}
lemma exceptional_schedule_rate (host : Fin n → H) (origin : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V) (fallback : V)
    (hports : ∀ j, origin j ∈ X) (hcross : ∀ j, home (origin j) ≠ some (host j))
    (hgood : ∀ j, ¬StarWindowBernoulli.bad (exceptionalRow G A home (host j) (origin j)).card
      (selectedCount S (exceptionalRow G A home (host j) (origin j))))
    (hcount : ∀ j x, (Finset.univ.filter fun k => (host k, origin k) = (j, x)).card ≤
      selectedCount S (exceptionalRow G A home j x)) (i : H) (y : V) (hy : home y = some i)
    (j : Fin n) (h : History V j.val) :
    (exceptionalScheduleKernel G A S home host origin firstEndpoint fallback j.val h).weight y ≤
      exceptionalRate G A X home i y (host j, origin j) := by
  by_cases hm : y ∈ exceptionalRow G A home (host j) (origin j)
  · have hj : host j = i := Option.some.inj (((mem_exceptionalRow G A home _ _ _).mp hm).2.2.symm.trans hy)
    have hp : origin j ∈ exceptionalProspectivePorts G A X home i y := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hports j, ?_, ?_, ?_⟩
      · simpa only [← hj] using hcross j
      · simpa only [← hj] using ((StarWindowBernoulli.good_iff _ _).mp (hgood j)).1
      · simpa only [← hj] using hm
    rw [exceptionalRate, if_pos hj, if_pos hp]
    simpa only [hj] using exceptional_schedule_bound G A S home host origin firstEndpoint fallback hgood hcount j h y
  · have hz : (exceptionalScheduleKernel G A S home host origin firstEndpoint fallback j.val h).weight y ≤ 0 := by
      apply le_of_not_gt
      intro hp
      exact hm ((mem_exceptionalAvailable _ _ _ _ _).mp
        (exceptional_schedule_support G A S home host origin firstEndpoint fallback hgood hcount j h y hp)).1
    exact hz.trans (exceptionalRate_nonneg G A X home i y _)

/-- Every physical request is charged to its original source-host/port key;
all OTHER source hosts have zero probability of hitting this receiver. -/
lemma exceptional_rate_budget (host : Fin n → H) (origin : Fin n → V)
    (hcount : ∀ j x, (Finset.univ.filter fun k => (host k, origin k) = (j, x)).card ≤
      selectedCount S (exceptionalRow G A home j x)) (i : H) (y : V) :
    (∑ j, exceptionalRate G A X home i y (host j, origin j)) ≤ 2 * exceptionalSelectedLoad G A X S home i y := by
  rw [← Finset.sum_fiberwise Finset.univ (fun j => (host j, origin j))
    (fun j => exceptionalRate G A X home i y (host j, origin j))]
  calc
    _ = ∑ k : H × V, ((Finset.univ.filter fun j => (host j, origin j) = k).card : ℝ) * exceptionalRate G A X home i y k := by
      apply Finset.sum_congr rfl
      intro k hk
      calc
        _ = ∑ _j ∈ Finset.univ.filter (fun j => (host j, origin j) = k), exceptionalRate G A X home i y k :=
          Finset.sum_congr rfl fun j hj => congrArg _ (Finset.mem_filter.mp hj).2
        _ = _ := by simp
    _ ≤ ∑ k : H × V, (selectedCount S (exceptionalRow G A home k.1 k.2) : ℝ) * exceptionalRate G A X home i y k := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount k.1 k.2) (exceptionalRate_nonneg G A X home i y k)
    _ = 2 * exceptionalSelectedLoad G A X S home i y := by
      unfold exceptionalRate exceptionalSelectedLoad
      simp only [Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring

/-- Adapted target count for the actual source-private law. -/
theorem exceptional_schedule_load_tail (host : Fin n → H) (origin : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V) (fallback : V)
    (hports : ∀ j, origin j ∈ X) (hcross : ∀ j, home (origin j) ≠ some (host j))
    (hgood : ∀ j, ¬StarWindowBernoulli.bad (exceptionalRow G A home (host j) (origin j)).card
      (selectedCount S (exceptionalRow G A home (host j) (origin j))))
    (hcount : ∀ j x, (Finset.univ.filter fun k => (host k, origin k) = (j, x)).card ≤
      selectedCount S (exceptionalRow G A home j x)) (i : H) (y : V) (hy : home y = some i) (s : ℝ) :
    (historyLaw (exceptionalScheduleKernel G A S home host origin firstEndpoint fallback) n).prob
      (fun h => 4 * exceptionalSelectedLoad G A X S home i y + s <
        partialSum (fun _ _ z => if z = y then 1 else 0) n h) ≤ Real.exp (-s) := by
  let q : ℕ → ℝ := fun t => if ht : t < n then exceptionalRate G A X home i y (host ⟨t, ht⟩, origin ⟨t, ht⟩) else 0
  have hbudget : (∑ t ∈ Finset.range n, q t) ≤ 2 * exceptionalSelectedLoad G A X S home i y := by
    rw [← Fin.sum_univ_eq_sum_range q n]
    have he : (∑ j : Fin n, q j.val) = ∑ j, exceptionalRate G A X home i y (host j, origin j) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [q, dif_pos j.isLt]
    rw [he]
    exact exceptional_rate_budget G A X S home host origin hcount i y
  have ht := adapted_indicator_tail (exceptionalScheduleKernel G A S home host origin firstEndpoint fallback)
    (fun _ _ z => z = y) (fun t _ => q t) (m := 2 * exceptionalSelectedLoad G A X S home i y) n (by
      intro t ht h hh
      rw [prob_singleton]
      change _ ≤ q t
      rw [show q t = exceptionalRate G A X home i y (host ⟨t, ht⟩, origin ⟨t, ht⟩) by simp only [q, dif_pos ht]]
      exact exceptional_schedule_rate G A X S home host origin firstEndpoint fallback hports hcross hgood hcount i y hy ⟨t, ht⟩ h)
    (by intro h hh; rw [partialSum_deterministic]; exact hbudget) s
  have he : 2 * (2 * exceptionalSelectedLoad G A X S home i y) = 4 * exceptionalSelectedLoad G A X S home i y := by ring
  rw [he] at ht
  convert ht using 1 <;> congr!

/-- The smaller exceptional `4W+s` load is safely at most the common `Bret`. -/
theorem exceptional_schedule_Bret_tail {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    (host : Fin n → H) (origin : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V) (fallback : V)
    (hports : ∀ j, origin j ∈ X) (hcross : ∀ j, home (origin j) ≠ some (host j))
    (hgood : ∀ j, ¬StarWindowBernoulli.bad (exceptionalRow G A home (host j) (origin j)).card
      (selectedCount S (exceptionalRow G A home (host j) (origin j))))
    (hcount : ∀ j x, (Finset.univ.filter fun k => (host k, origin k) = (j, x)).card ≤
      selectedCount S (exceptionalRow G A home j x)) (i : H) (y : V) (hy : home y = some i) (s : ℝ) (hs : 0 ≤ s)
    (hsource : exceptionalSelectedLoad G A X S home i y ≤ 2 * (p * t) + (t / 32) * s) :
    (historyLaw (exceptionalScheduleKernel G A S home host origin firstEndpoint fallback) n).prob
      (fun h => Bret p t s < partialSum (fun _ _ z => if z = y then 1 else 0) n h) ≤ Real.exp (-s) := by
  apply (prob_mono _ (P := fun h => Bret p t s < partialSum (fun _ _ z => if z = y then 1 else 0) n h)
    (Q := fun h => 4 * exceptionalSelectedLoad G A X S home i y + s <
      partialSum (fun _ _ z => if z = y then 1 else 0) n h) (fun h hh => ?_)).trans
    (exceptional_schedule_load_tail G A X S home host origin firstEndpoint fallback hports hcross hgood hcount i y hy s)
  exact lt_of_le_of_lt (exceptional_return_load hp ht hs hsource (le_refl _)) hh
end StarWindowSource
