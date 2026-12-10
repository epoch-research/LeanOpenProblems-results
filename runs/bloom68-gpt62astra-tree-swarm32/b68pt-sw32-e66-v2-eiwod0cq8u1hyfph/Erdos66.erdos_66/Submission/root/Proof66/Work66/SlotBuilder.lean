import Submission.Proof66.Work66.Model

/-! # Layout construction from local choices

A slot may depend on the entire prefix and an adaptive target scale. The first
few slots need not satisfy the target size (in particular `M 0 = 1`). For *any*
choices, the prefix logarithm grows at least linearly, so predetermined very
slow parameter changes can be used with arbitrary local thresholds.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.SlotBuilder
open Filter

/-- Product of physical slot sizes of an explicit prefix. -/
def prefProd {i : ℕ} (h : Fin i → Slot) : ℕ := ∏ j, (h j).size

@[simp] theorem prefProd_layout (L : Layout) (i : ℕ) :
    prefProd (fun j : Fin i ↦ L.slot j.val) = L.M i := by
  exact Fin.prod_univ_eq_prod_range (fun s ↦ (L.slot s).size) i

theorem two_pow_le_prefProd {i : ℕ} (h : Fin i → Slot) : 2 ^ i ≤ prefProd h := by
  simpa [prefProd] using (Finset.prod_le_prod (f := fun _ : Fin i ↦ (2:ℕ))
      (g := fun j ↦ (h j).size) (s := Finset.univ) (fun _ _ ↦ by decide)
      (fun j _ ↦ (h j).size_gt_one))

theorem log_lower_bound {i : ℕ} (h : Fin i → Slot) :
    (i : ℝ) * Real.log 2 ≤ Real.log (prefProd h : ℝ) := by
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) ?_
  exact_mod_cast (two_pow_le_prefProd h)

private noncomputable def historyRec {α : Type*} (next : (i : ℕ) → (Fin i → α) → α) (i : ℕ) : α :=
  Nat.strongRecOn i fun i rec ↦ next i (fun j ↦ rec j.val j.isLt)

private theorem historyRec_eq {α : Type*} (next : (i : ℕ) → (Fin i → α) → α) (i : ℕ) :
    historyRec next i = next i (fun j : Fin i ↦ historyRec next j.val) := by
  unfold historyRec
  rw [Nat.strongRecOn_eq]

/-- History-dependent realization of a local slot condition, with arbitrary seed
when no local slot exists.  In particular no availability assumption at `i=0`
is needed. This form allows choosing a canonical first prime satisfying a local
condition, but needs only existential availability. -/
theorem exists_layout_adaptive (seed : Slot) (bot J : ℕ → ℕ)
    (hbot : ∀ i, bot i ≤ i) (hJ : ∀ i, 0 < J i)
    (Good : (i : ℕ) → (Fin i → Slot) → Slot → Prop) :
    ∃ L : Layout, L.bot = bot ∧ L.J = J ∧
      ∀ i, (∃ s, Good i (fun j ↦ L.slot j.val) s) →
        Good i (fun j ↦ L.slot j.val) (L.slot i) := by
  classical
  let next := fun i h ↦ if hex : ∃ s, Good i h s then hex.choose else seed
  let L : Layout := ⟨historyRec next, bot, J, hbot, hJ⟩
  refine ⟨L,rfl,rfl,?_⟩
  intro i hi
  change Good i (fun j : Fin i ↦ historyRec next j.val) (historyRec next i)
  change ∃ s, Good i (fun j : Fin i ↦ historyRec next j.val) s at hi
  rw [historyRec_eq next i]
  simpa only [next, dif_pos hi] using hi.choose_spec

/-- Bounded size window (or arbitrary stronger `Local` data) from a usable
scale `log Mᵢ / Bᵢ`. The claim holds at *every* position at which the local
threshold is met, and hence eventually if thresholds are smaller than
`i log 2 / Bᵢ`. -/
theorem exists_layout_at_threshold (seed : Slot) (bot J : ℕ → ℕ)
    (hbot : ∀ i, bot i ≤ i) (hJ : ∀ i, 0 < J i)
    (B cost : ℕ → ℝ) (Local : (i : ℕ) → (Fin i → Slot) → ℝ → Slot → Prop)
    (available : ∀ i hist t, cost i ≤ t → ∃ s, Local i hist t s) :
    ∃ L : Layout, L.bot = bot ∧ L.J = J ∧ ∀ i,
      cost i ≤ Real.log (L.M i : ℝ) / B i →
      Local i (fun j ↦ L.slot j.val) (Real.log (L.M i : ℝ) / B i) (L.slot i) := by
  obtain ⟨L,h₁,h₂,hl⟩ := exists_layout_adaptive seed bot J hbot hJ (fun i h s ↦
      Local i h (Real.log (prefProd h : ℝ) / B i) s)
  refine ⟨L,h₁,h₂,fun i ht ↦ ?_⟩
  simpa only [prefProd_layout] using hl i (by simpa only [prefProd_layout] using available i _ _ ht)

/-- The predetermined (possibly history-independent) scale budget suffices for
all large slots, irrespective of the seed. -/
theorem exists_layout_eventually (seed : Slot) (bot J : ℕ → ℕ)
    (hbot : ∀ i, bot i ≤ i) (hJ : ∀ i, 0 < J i)
    (B cost : ℕ → ℝ) (Local : (i : ℕ) → (Fin i → Slot) → ℝ → Slot → Prop)
    (available : ∀ i hist t, cost i ≤ t → ∃ s, Local i hist t s)
    (budget : ∀ᶠ i : ℕ in atTop, 0 < B i ∧ cost i * B i ≤ i * Real.log 2) :
    ∃ L : Layout, L.bot = bot ∧ L.J = J ∧ ∀ᶠ i : ℕ in atTop,
      Local i (fun j ↦ L.slot j.val) (Real.log (L.M i : ℝ) / B i) (L.slot i) := by
  obtain ⟨L,h₁,h₂,hl⟩ := exists_layout_at_threshold seed bot J hbot hJ B cost Local available
  refine ⟨L,h₁,h₂,?_⟩
  filter_upwards [budget] with i hi
  apply hl i
  apply (le_div_iff₀ hi.1).2
  simpa only [prefProd_layout] using hi.2.trans (log_lower_bound (fun j : Fin i ↦ L.slot j.val))

/-- Logarithmic cost of adding the next slot. -/
theorem log_succ_sub (L : Layout) (i : ℕ) :
    Real.log (L.M (i+1) : ℝ) - Real.log (L.M i : ℝ) = Real.log ((L.slot i).size : ℝ) := by
  have hP : ∀ j, 0 < (L.slot j).size := fun j ↦ zero_lt_one.trans (L.slot j).size_gt_one
  have hM : 0 < L.M i := Finset.prod_pos fun j _ ↦ hP j
  have hsucc : L.M (i+1) = L.M i * (L.slot i).size := Finset.prod_range_succ _ _
  rw [hsucc, Nat.cast_mul, Real.log_mul (by exact_mod_cast hM.ne') (by exact_mod_cast (hP i).ne')]
  abel

/-- Given any family of thresholds `F`, with arbitrary local slot choices below
threshold and a prescribed size-window construction above threshold, one gets
uniform `Q` and eventual local and clock recurrence properties. The arithmetic
construction `Extra` may depend on the entire previous vector of fields, etc.
The use of the crude bound `i / 10` makes the budget independent of the warm
start and of `L.M 0 = 1`. -/
theorem exists_layout_schedule (bot J B : ℕ → ℕ)
    (hbot : ∀ i, bot i ≤ i) (hJ : ∀ i, 0 < J i) (hB : ∀ i, 0 < B i)
    (F : ℕ → ℝ) (Q : ℕ → Slot → Prop)
    (Extra : (i : ℕ) → (Fin i → Slot) → ℝ → Slot → Prop)
    (small : ∀ i, ∃ s, Q i s)
    (big : ∀ i hist t, F i ≤ t → ∃ s, Q i s ∧ Extra i hist t s ∧
      t ≤ Real.log (s.size : ℝ) ∧ Real.log (s.size : ℝ) ≤ 2*t)
    (budget : ∀ᶠ i : ℕ in atTop, F i * (B i : ℝ) ≤ (i : ℝ) / 10) :
    ∃ L : Layout, L.bot = bot ∧ L.J = J ∧ (∀ i, Q i (L.slot i)) ∧
      ∀ᶠ i : ℕ in atTop,
        let t := Real.log (L.M i : ℝ) / (B i : ℝ)
        Extra i (fun j ↦ L.slot j.val) t (L.slot i) ∧
        t ≤ Real.log (L.M (i+1) : ℝ) - Real.log (L.M i : ℝ) ∧
        Real.log (L.M (i+1) : ℝ) - Real.log (L.M i : ℝ) ≤ 2*t := by
  classical
  let t := fun i (h : Fin i → Slot) ↦ Real.log (prefProd h : ℝ) / (B i : ℝ)
  let Good := fun i h s ↦ Q i s ∧ (F i ≤ t i h → Extra i h (t i h) s ∧
      t i h ≤ Real.log (s.size : ℝ) ∧ Real.log (s.size : ℝ) ≤ 2*t i h)
  have avail : ∀ i h, ∃ s, Good i h s := by
    intro i h
    by_cases hb : F i ≤ t i h
    · obtain ⟨s,hs,hg⟩ := big i h (t i h) hb
      exact ⟨s,hs,fun _ ↦ hg⟩
    · obtain ⟨s,hs⟩ := small i
      exact ⟨s,hs,fun h' ↦ (hb h').elim⟩
  obtain ⟨L,h₁,h₂,hl⟩ := exists_layout_adaptive (small 0).choose bot J hbot hJ Good
  have hl' (i : ℕ) := hl i (avail i _)
  refine ⟨L,h₁,h₂,fun i ↦ (hl' i).1,?_⟩
  filter_upwards [budget] with i hi
  have hscale : F i ≤ t i (fun j ↦ L.slot j.val) := by
    refine (le_div_iff₀ (by exact_mod_cast hB i : (0:ℝ) < B i)).2 (hi.trans ?_)
    refine le_trans ?_ (log_lower_bound _)
    have h := Real.log_two_gt_d9
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (show 0 ≤ Real.log 2 - 1/10 by linarith)]
  simpa only [t, prefProd_layout, log_succ_sub] using (hl' i).2 hscale

end E66.SlotBuilder
