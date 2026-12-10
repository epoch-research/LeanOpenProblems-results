import Submission.Compiler713.DyadicPower
import Submission.Compiler713.ExponentUpper
import Submission.Compiler713.PrunedMidpoint

/-!
# From a finite midpoint exclusion to the negation of the power-law assertion

This is the analytic endgame, **conditional** on the finite graph exclusion. It
uses the bare compiler only through the already-proved exponent upper bound and
pruning theorem. The binary lower count and the exclusion enter as parameters;
there are no imports of a binary construction, a contraction, or a conjecture.
-/

open Asymptotics Filter Finset SimpleGraph
open scoped Classical

namespace Compiler713.Bare

/-- Interface to the geometric obstruction: choose the order cutoff *after* the
maximum-degree coefficient, but *before* the host and dyadic index. All degree
and volume estimates use the final vertex type `Fin m`. -/
def FinMidpointExclusion (τ : ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ M : ℕ, ∀ {m : ℕ} (G : SimpleGraph (Fin m)) (k : ℕ),
    S.Free G → M ≤ m →
    (∀ x, (G.degree x : ℝ) ≤ D * Real.sqrt m) → (∀ x, 15 * (m : ℝ) ≤ (G.degree x : ℝ) ^ 2) →
    10 ^ 125 ≤ (2 : ℕ) ^ k →
    (1.995 * ((2 : ℝ) ^ k) ^ 2 ≤ (m : ℝ) / 28 ∧ (m : ℝ) / 28 ≤ 2.005 * ((2 : ℝ) ^ k) ^ 2) →
    (1 - τ) * (m : ℝ) * Real.sqrt (28 * (m : ℝ)) ≤ ∑ x, (G.degree x : ℝ) → False

variable (lower : ∀ k : ℕ, 6 ≤ k →
  28 ^ 2 * (2 ^ k) ^ 2 * (2 ^ k - 1) ≤ 2 * extremalNumber (28 * (2 ^ k) ^ 2) S)
include lower

/-- No pure power for `S` if the midpoint hosts of the stated quality are excluded. -/
theorem not_pure_of_midpoint_exclusion {τ α c : ℝ} (hτ : 0 < τ) (gap : FinMidpointExclusion τ)
    (hα : α ≤ 2) (hc : 0 < c) :
    ¬ IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n S : ℝ)) (fun n ↦ c * (n : ℝ) ^ α) := by
  intro hp
  obtain ⟨lo, coeff⟩ := DyadicPower.restriction (f := fun n ↦ extremalNumber n S) lower hp hc
  have eq := le_antisymm (pure_exponent_le hα hc hp) lo
  have hcoeff := coeff eq
  subst α
  obtain ⟨C, hC⟩ := Clipping.exists_powerBound_of_isEquivalent hp
  obtain ⟨D, hD, N, extract⟩ := Clipping.exists_pruned_midpoint S_ne_bot hC hcoeff
    (fun _ hε ↦ Clipping.eventually_bounds_of_isEquivalent hp hε) hτ
  obtain ⟨M, exclude⟩ := gap D hD
  -- Meet both cutoffs, allowing slack for the loss of vertices during pruning.
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
  obtain ⟨k, hk, hlarge⟩ := ((ht.eventually_ge_atTop (10 ^ 125)).and
    (ht.eventually_ge_atTop (max N (2 * M)))).exists
  let q : ℕ := 56 * (2 ^ k) ^ 2
  have hq : max N (2 * M) ≤ q := hlarge.trans (calc
    (2 : ℕ) ^ k ≤ (2 ^ k) ^ 2 := le_self_pow₀ (one_le_pow₀ (by decide)) two_ne_zero
    _ ≤ q := Nat.le_mul_of_pos_left _ (by decide : 0 < 56))
  obtain ⟨m, hmq, hmq', G, free, deg, density⟩ := extract q ((le_max_left ..).trans hq)
  have hm : M ≤ m := by
    have h : (2 : ℝ) * M ≤ q := by exact_mod_cast ((le_max_right N (2 * M)).trans hq)
    exact_mod_cast (show (M : ℝ) ≤ m by linarith only [h, hmq, Nat.cast_nonneg (α := ℝ) q])
  have order : 1.995 * ((2 : ℝ) ^ k) ^ 2 ≤ (m : ℝ) / 28 ∧
      (m : ℝ) / 28 ≤ 2.005 * ((2 : ℝ) ^ k) ^ 2 := by
    have cast_q : (q : ℝ) = 56 * ((2 : ℝ) ^ k) ^ 2 := by simp [q]
    have hup : (m : ℝ) ≤ q := Nat.cast_le.mpr hmq'
    rw [cast_q] at hmq hup
    constructor <;> linarith only [hmq, hup, sq_nonneg ((2 : ℝ) ^ k)]
  have volume : (∑ x, (G.degree x : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  exact exclude G k free hm (fun x ↦ (deg x).1) (fun x ↦ (deg x).2) hk order
    (density.trans_eq volume.symm)

/-- Conditional disproof in the exact form of the universal assertion. The `Fin`
isomorphism and its two eligibility conditions can be supplied by the binary peak
module. The statement and proof do not depend on a `Submission` declaration. -/
theorem disproof_of_midpoint_exclusion {τ : ℝ} (hτ : 0 < τ) (gap : FinMidpointExclusion τ)
    {s : ℕ} {F : SimpleGraph (Fin s)} (iso : S ≃g F) (bip : F.IsBipartite)
    (two : 2 ≤ F.edgeFinset.card) :
    ¬ (∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n ↦ c * (n : ℝ) ^ α)) := by
  intro claim
  obtain ⟨α, c, hα, hc, hp⟩ := claim s F bip two
  apply not_pure_of_midpoint_exclusion lower hτ gap hα.2.le hc
  simpa only [extremalNumber_congr_right iso] using hp

end Compiler713.Bare
