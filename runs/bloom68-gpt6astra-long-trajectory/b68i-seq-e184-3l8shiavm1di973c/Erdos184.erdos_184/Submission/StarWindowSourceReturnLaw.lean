import Submission.StarWindowSourceGeometry

/-!
# Actual adapted return-count law

The per-target predictable budget is computed from the complete original
request counts and the fixed prospective rows. The finite MGF is applied to
the actual history kernel, not to independent requests or a law conditioned
on later success. This supplies `Y <= 8 W + s`, and hence `Bret`, on its
complementary event.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSource
open StarWindowReturn StarWindowAtom StarWindowFiniteKernel StarWindowScalar
variable {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H]
variable (G : SimpleGraph V) (A X S : Finset V) (home : V → Option H)

/-- Selected-source version of the prospective load, on one passing sample. -/
def normalSelectedLoad (y : V) : ℝ := ∑ x ∈ normalProspectivePorts G A X home y,
  (selectedCount S (StarWindowReturn.externalAnchors G A home x) : ℝ) /
    (StarWindowReturn.externalAnchors G A home x).card

def normalRate (y x : V) : ℝ := if x ∈ normalProspectivePorts G A X home y then
  4 / (StarWindowReturn.externalAnchors G A home x).card else 0

lemma normalRate_nonneg (y x : V) : 0 ≤ normalRate G A X home y x := by unfold normalRate; split_ifs <;> positivity

variable {n : ℕ}
lemma normal_schedule_rate (origin otherPort : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V) (fallback : V)
    (hports : ∀ i, origin i ∉ X)
    (hgood : ∀ i, ¬StarWindowBernoulli.bad (StarWindowReturn.externalAnchors G A home (origin i)).card
      (selectedCount S (StarWindowReturn.externalAnchors G A home (origin i))))
    (hcount : ∀ x, (Finset.univ.filter fun j : Fin n => origin j = x).card ≤
      selectedCount S (StarWindowReturn.externalAnchors G A home x))
    (i : Fin n) (h : History V i.val) (y : V) :
    (normalScheduleKernel G A S home origin otherPort firstEndpoint fallback i.val h).weight y ≤
      normalRate G A X home y (origin i) := by
  by_cases hy : y ∈ normalRow G A home (origin i)
  · have hmem : origin i ∈ normalProspectivePorts G A X home y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hports i, ((StarWindowBernoulli.good_iff _ _).mp (hgood i)).1, hy⟩
    rw [normalRate, if_pos hmem]
    exact schedule_kernel_bound G A S home origin otherPort firstEndpoint fallback hgood hcount i h y
  · have hnonpos : (normalScheduleKernel G A S home origin otherPort firstEndpoint fallback i.val h).weight y ≤ 0 := by
      apply le_of_not_gt
      intro hp
      have hm := schedule_kernel_support G A S home origin otherPort firstEndpoint fallback hgood hcount i h y hp
      exact hy ((mem_available _ _ _ _ _ _).mp hm).1
    exact hnonpos.trans (normalRate_nonneg G A X home y (origin i))

/-- Double count by ORIGINAL ports. The random targets have disappeared from
this budget; repeated requests at a port are bounded by its original raw row. -/
lemma normal_rate_budget (origin : Fin n → V)
    (hcount : ∀ x, (Finset.univ.filter fun j : Fin n => origin j = x).card ≤
      selectedCount S (StarWindowReturn.externalAnchors G A home x)) (y : V) :
    (∑ i, normalRate G A X home y (origin i)) ≤ 4 * normalSelectedLoad G A X S home y := by
  rw [← Finset.sum_fiberwise Finset.univ origin (fun i => normalRate G A X home y (origin i))]
  calc
    _ = ∑ x, ((Finset.univ.filter fun i : Fin n => origin i = x).card : ℝ) * normalRate G A X home y x := by
      apply Finset.sum_congr rfl
      intro x hx
      calc
        _ = ∑ _i ∈ Finset.univ.filter (fun i => origin i = x), normalRate G A X home y x :=
          Finset.sum_congr rfl fun i hi => congrArg _ (Finset.mem_filter.mp hi).2
        _ = _ := by simp
    _ ≤ ∑ x, (selectedCount S (StarWindowReturn.externalAnchors G A home x) : ℝ) * normalRate G A X home y x := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount x) (normalRate_nonneg G A X home y x)
    _ = 4 * normalSelectedLoad G A X S home y := by
      unfold normalRate normalSelectedLoad
      simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring

/-- Actual normal-history target count has the audited adapted scalar tail. -/
theorem normal_schedule_load_tail (origin otherPort : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V) (fallback : V)
    (hports : ∀ i, origin i ∉ X)
    (hgood : ∀ i, ¬StarWindowBernoulli.bad (StarWindowReturn.externalAnchors G A home (origin i)).card
      (selectedCount S (StarWindowReturn.externalAnchors G A home (origin i))))
    (hcount : ∀ x, (Finset.univ.filter fun j : Fin n => origin j = x).card ≤
      selectedCount S (StarWindowReturn.externalAnchors G A home x)) (y : V) (s : ℝ) :
    (historyLaw (normalScheduleKernel G A S home origin otherPort firstEndpoint fallback) n).prob
      (fun h => 8 * normalSelectedLoad G A X S home y + s <
        partialSum (fun _ _ z => if z = y then 1 else 0) n h) ≤ Real.exp (-s) := by
  let q : ℕ → ℝ := fun t => if ht : t < n then normalRate G A X home y (origin ⟨t, ht⟩) else 0
  have hbudget : (∑ t ∈ Finset.range n, q t) ≤ 4 * normalSelectedLoad G A X S home y := by
    rw [← Fin.sum_univ_eq_sum_range q n]
    have he : (∑ i : Fin n, q i.val) = ∑ i, normalRate G A X home y (origin i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [q, dif_pos i.isLt]
    rw [he]
    exact normal_rate_budget G A X S home origin hcount y
  have ht := adapted_indicator_tail (normalScheduleKernel G A S home origin otherPort firstEndpoint fallback)
    (fun _ _ z => z = y) (fun t _ => q t) (m := 4 * normalSelectedLoad G A X S home y) n (by
      intro t ht h hh
      rw [prob_singleton]
      change _ ≤ q t
      rw [show q t = normalRate G A X home y (origin ⟨t, ht⟩) by simp only [q, dif_pos ht]]
      exact normal_schedule_rate G A X S home origin otherPort firstEndpoint fallback hports hgood hcount ⟨t, ht⟩ h y)
    (by intro h hh; rw [partialSum_deterministic]; exact hbudget) s
  have he : 2 * (4 * normalSelectedLoad G A X S home y) = 8 * normalSelectedLoad G A X S home y := by ring
  rw [he] at ht
  convert ht using 1 <;> congr!

/-- On a passing original source sample the adapted return threshold is
EXACTLY the complete `16pt + (t/4)s + s` bound, not the obsolete `2/k` tariff. -/
theorem normal_schedule_Bret_tail {p t : ℝ} (origin otherPort : Fin n → V)
    (firstEndpoint : (i : Fin n) → History V i.val → Option V) (fallback : V)
    (hports : ∀ i, origin i ∉ X)
    (hgood : ∀ i, ¬StarWindowBernoulli.bad (StarWindowReturn.externalAnchors G A home (origin i)).card
      (selectedCount S (StarWindowReturn.externalAnchors G A home (origin i))))
    (hcount : ∀ x, (Finset.univ.filter fun j : Fin n => origin j = x).card ≤
      selectedCount S (StarWindowReturn.externalAnchors G A home x)) (y : V) (s : ℝ)
    (hsource : normalSelectedLoad G A X S home y ≤ 2 * (p * t) + (t / 32) * s) :
    (historyLaw (normalScheduleKernel G A S home origin otherPort firstEndpoint fallback) n).prob
      (fun h => Bret p t s < partialSum (fun _ _ z => if z = y then 1 else 0) n h) ≤ Real.exp (-s) := by
  apply (prob_mono _ (P := fun h => Bret p t s < partialSum (fun _ _ z => if z = y then 1 else 0) n h)
    (Q := fun h => 8 * normalSelectedLoad G A X S home y + s <
      partialSum (fun _ _ z => if z = y then 1 else 0) n h) (fun h hh => ?_)).trans
    (normal_schedule_load_tail G A X S home origin otherPort firstEndpoint fallback hports hgood hcount y s)
  exact lt_of_le_of_lt (normal_return_load hsource (le_refl _)) hh

end StarWindowSource
