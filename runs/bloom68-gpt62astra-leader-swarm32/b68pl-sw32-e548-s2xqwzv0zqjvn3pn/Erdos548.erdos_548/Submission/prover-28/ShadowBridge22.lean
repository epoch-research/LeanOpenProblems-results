import FormalConjecturesUtil

/-! The (unnormalized) hitting-time cost of an increasing family is the total
number of failed prefixes. Inserting a marker at a slot thus turns the cost on a
palette with that marker deleted into a single-event count on all orders of the
full palette. -/

namespace Erdos548.ShadowBridge

open Finset

/-- A stopping time bounded by `m+1` counts precisely its failed slots in `[0,m]`. -/
theorem sum_fail_eq (m t : ℕ) (hit : ℕ → Prop) [DecidablePred hit]
    (final : t ≤ m + 1) (cut : ∀ i ≤ m, i < t ↔ ¬hit i) :
    ∑ i ∈ range (m + 1), (if hit i then 0 else 1 : ℕ) = t := by
  have h : (range (m + 1)).filter (· < t) = range t := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  calc
    _ = ∑ i ∈ range (m + 1), (if i < t then 1 else 0 : ℕ) := by
      refine sum_congr rfl fun i hi ↦ ?_
      have := cut i (by simpa using hi)
      split_ifs <;> tauto
    _ = ((range (m + 1)).filter (· < t)).card := by simp
    _ = t := by simp [h]

variable {V : Type*} [DecidableEq V]

/-- Generic adapter from a marker-insertion counting identity (`slot`) and
prefix survival (`cut`) to a predecessor tally, with no normalization/division. -/
theorem erase_cost_eq (o om : Finset (List V)) (pred : List V → Finset V)
    (F : Finset V → Prop) [DecidablePred F] (tau : List V → ℕ)
    (slot : ∀ c : Finset V → ℕ, ∑ l ∈ o, c (pred l) =
      ∑ l ∈ om, ∑ i ∈ range (l.length + 1), c ((l.take i).toFinset))
    (final : ∀ l ∈ om, tau l ≤ l.length + 1)
    (cut : ∀ l ∈ om, ∀ i ≤ l.length, i < tau l ↔ ¬F (l.take i).toFinset) :
    ∑ l ∈ om, tau l = ∑ l ∈ o, (if F (pred l) then 0 else 1 : ℕ) := by
  rw [slot (fun A ↦ if F A then 0 else 1)]
  exact sum_congr rfl fun l hl ↦ (sum_fail_eq _ _ _ (final l hl) (cut l hl)).symm

/-- Filter/card variant of `erase_cost_eq`. -/
theorem erase_cost_eq_card (o om : Finset (List V)) (pred : List V → Finset V)
    (F : Finset V → Prop) [DecidablePred F] (tau : List V → ℕ)
    (slot : ∀ c : Finset V → ℕ, ∑ l ∈ o, c (pred l) =
      ∑ l ∈ om, ∑ i ∈ range (l.length + 1), c ((l.take i).toFinset))
    (final : ∀ l ∈ om, tau l ≤ l.length + 1)
    (cut : ∀ l ∈ om, ∀ i ≤ l.length, i < tau l ↔ ¬F (l.take i).toFinset) :
    ∑ l ∈ om, tau l = #(o.filter fun l ↦ ¬F (pred l)) := by
  rw [erase_cost_eq o om pred F tau slot final cut]
  rw [card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun l _ ↦ ?_
  by_cases h : F (pred l) <;> simp [h]

end Erdos548.ShadowBridge
