import Submission.ScheduleCost
import Submission.ProductBernoulli

/-! # Uniform selector cap after discarding a finite prefix of keys

One cutoff suffices simultaneously for *all* targets, both ends of every row, and the
entire sequence of probabilistic models. The lower discarded physical stages have weight zero,
so the bound on a selector can be stated unconditionally on its parent cell.
-/
noncomputable section
namespace Erdos66.ScheduledCost

open Filter Erdos66.Stream Erdos66.StreamCal
variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Sliding.Chain Good F)
variable (S : ℕ → Finset ℕ) (c : ℕ → ℕ → ℕ)

/-- The selector has the calibrated envelope at every cell, provided its chain cutoff
is sufficiently large. Note that chain cutoff `cut` corresponds to physical `cut+1`. -/
theorem eventually_caps (arc : ℕ → ℝ) (prime : ℕ → ℕ)
    (hnn : ∀ a, 0 ≤ arc a) (hsq : ∀ a, (arc a)^2*((a:ℝ)+1) ≤ 1)
    (hslot : ∀ j, prime j ^ 2 ≤ s.augB j) :
    ∀ᶠ cut : ℕ in atTop, ∀ j x, x ∈ (s.config S c).cell j →
      weight (s.config S c) arc prime (cut+1) ((s.config S c).key j x) ≤ theta (s.config S c) j := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp s.suffix_bounds
  filter_upwards [eventually_ge_atTop M] with cut hcut j x hx
  by_cases hj : cut+1 ≤ j
  · cases j with
    | zero => omega
    | succ t =>
      apply weight_le_theta (s.config S c) hnn hsq (cut+1) (fun k ↦ zero_lt_one.trans (s.aug_pos k))
      · exact Nat.add_le_add_right (hM t (by omega)).2.2 1
      · exact Nat.add_le_add_right (Nat.sub_le t 2048) 1
      · exact fun k _ ↦ hslot k
      · exact hx
  · simp only [weight, Configuration.key, lt_of_not_ge hj, if_true, theta, Real.sqrt_nonneg]

/-- Common finite cutoff for deterministic cost estimates and all marginal probabilities. -/
theorem eventually_model (arc : ℕ → ℝ) (prime G : ℕ → ℕ)
    (hnn : ∀ a, 0 ≤ arc a) (hsq : ∀ a, (arc a)^2*((a:ℝ)+1) ≤ 1)
    (hslot : ∀ j, prime j ^ 2 ≤ s.augB j)
    (henv : ∀ᶠ i in atTop, Cost.Envelope (s.config S c) G (i+1) (s.X i)) :
    ∀ᶠ cut : ℕ in atTop,
      ProductBernoulli.Legal (weight (s.config S c) arc prime (cut+1)) ∧
      (∀ i ≥ cut, Cost.Envelope (s.config S c) G (i+1) (s.X i)) ∧
      ∀ j x, x ∈ (s.config S c).cell j →
        weight (s.config S c) arc prime (cut+1) ((s.config S c).key j x) ≤ theta (s.config S c) j := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp henv
  filter_upwards [eventually_ge_atTop M,eventually_caps s S c arc prime hnn hsq hslot] with cut hc hp
  exact ⟨fun k => weight_mem_Icc (s.config S c) arc hnn prime (cut+1) k,
    fun i hi ↦ hM i (hc.trans hi),hp⟩

/-- Choose one globally legal model for all rows and all finite horizons at once. -/
theorem exists_model (arc : ℕ → ℝ) (prime G W : ℕ → ℕ)
    (hnn : ∀ a, 0 ≤ arc a) (hsq : ∀ a, (arc a)^2*((a:ℝ)+1) ≤ 1)
    (hslot : ∀ j, prime j ^ 2 ≤ s.augB j)
    (henv : ∀ᶠ i in atTop, Cost.Envelope (s.config S c) G (i+1) (s.X i))
    (hW : ∀ᶠ i in atTop, weightLoss G ((s.config S c).lo (i+1)) (i+1+1) ≤ W (s.r i)) :
    ∃ cut : ℕ, ProductBernoulli.Legal (weight (s.config S c) arc prime (cut+1)) ∧
      (∀ i ≥ cut, Cost.Envelope (s.config S c) G (i+1) (s.X i)) ∧
      (∀ i ≥ cut, weightLoss G ((s.config S c).lo (i+1)) (i+1+1) ≤ W (s.r i)) ∧
      ∀ j x, x ∈ (s.config S c).cell j →
        weight (s.config S c) arc prime (cut+1) ((s.config S c).key j x) ≤ theta (s.config S c) j := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hW
  obtain ⟨cut, ⟨hlegal,hE,hθ⟩, hc⟩ :=
    ((eventually_model s S c arc prime G hnn hsq hslot henv).and (eventually_ge_atTop M)).exists
  exact ⟨cut,hlegal,hE,fun i hi ↦ hM i (hc.trans hi),hθ⟩

/-- Both raw-pair endpoint bounds needed by the sparse graph theorems. -/
theorem caps_raw {C : Configuration} {p : Key → ℝ} {θ : ℕ → ℝ}
    (hcap : ∀ j x, x ∈ C.cell j → p (C.key j x) ≤ θ j) {i j n : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ C.rawPairs i j n) : p (C.key i z.1) ≤ θ i ∧ p (C.key j z.2) ≤ θ j := by
  have h := C.mem_rawPairs.mp hz
  exact ⟨hcap i z.1 h.2.1.1,hcap j z.2 h.2.2.1⟩
end Erdos66.ScheduledCost
end
