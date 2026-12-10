import Submission.InvBase
import Submission.InvTiltWeight
import Submission.InvTiltCounts

/-!
# Sharp tilted weight and pruning

`tilt_square_le` and `tilt_directed_le` are the two-shore upper estimates.
`tilt_edge_lower` is the matching lower estimate with a strict premium on
edges touching the discarded shore. `tilt_pruning` combines the estimates
for `good`, bounding both strong and overlapping-list exceptions, and
`tilt_lost_mass_le` solves it for the directed mass lost under restriction.
All error counts are natural numbers and all weights are real numbers.
-/

namespace Inv713
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

private theorem tilt_cost_sum (G : SimpleGraph V) (p : V → V → Prop) (c : ℝ) :
    (∑ x, ∑ y ∈ nb G x, if p x y then c else 0) = c * (tiltCount G p : ℝ) := by
  simp only [tiltCount_sum, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases hp : p x y <;> simp [hp]

/-- A single `UU` spine pays the base rate, and an ordinary spine pays the
larger rate. On an exceptional spine the error pays the entire charge. -/
private theorem tilt_local_charge (G : SimpleGraph V) (U : Finset V) (L r : ℕ) (hr : 0 < r)
    (x y : V) : tiltBase r + (if tiltTouch U x y then tiltRate r - tiltBase r else 0) ≤
      (raiseWt G U L r x y + raiseWt G U L r y x)/2 +
        (if tiltExceptional G U L r x y then tiltRate r else 0) := by
  by_cases ht : tiltTouch U x y
  · rw [if_pos ht]
    by_cases he : tiltExceptional G U L r x y
    · rw [if_pos he]
      linarith [raiseWt_nonneg G U L r x y, raiseWt_nonneg G U L r y x]
    · rw [if_neg he]
      have hs : ¬strong G L r x y := fun h ↦ he ⟨ht, Or.inl h⟩
      have hd : Disjoint (mates G L x y) (mates G L y x) := by
        by_contra ho
        exact he ⟨ht, Or.inr ho⟩
      linarith [tilt_ordinary_weight_le G U L r hr hs hd]
  · have hu : x ∈ U ∧ y ∈ U := not_not.mp ht
    have he : ¬tiltExceptional G U L r x y := fun h ↦ ht h.1
    rw [if_neg ht, if_neg he]
    linarith [tilt_uu_weight_le G U L r hu.1 hu.2]

/-- Finite weight lower bound for any shore. The loss term counts both
orientations of every edge touching its complement. -/
theorem tilt_edge_lower (G : SimpleGraph V) (U : Finset V) (L r : ℕ) (hr : 0 < r) :
    tiltBase r * (mass G : ℝ) + (tiltRate r - tiltBase r) * ↑(mass G - mass (restrict G U)) ≤
      tiltDirected G U L r + tiltRate r * (tiltCount G (tiltExceptional G U L r) : ℝ) := by
  have hc : (∑ x, ∑ _y ∈ nb G x, tiltBase r) = tiltBase r * (mass G : ℝ) := by
    simp [mass, sum_mul, mul_comm (tiltBase r)]
  have havg : (∑ x, ∑ y ∈ nb G x, (raiseWt G U L r x y + raiseWt G U L r y x)/2) =
      tiltDirected G U L r := by
    simp only [← sum_div, sum_add_distrib]
    rw [← tilt_sum_swap G (raiseWt G U L r)]
    unfold tiltDirected
    ring
  have hs := sum_le_sum (s := (univ : Finset V)) fun x _ ↦
    sum_le_sum (s := nb G x) fun y _ ↦ tilt_local_charge G U L r hr x y
  simpa only [sum_add_distrib, hc, havg, tilt_cost_sum, tiltCount_touch] using hs

/-- Combinatorial exceptional-incidence budget for the good shore. -/
def tiltExcBound (G : SimpleGraph V) (L s K : ℕ) : ℕ :=
  2 * Fintype.card V * s + mass G * K^2 / L

/-- The good-shore lower bound with fully explicit exceptional-incidence cost. -/
theorem tilt_good_lower (G : SimpleGraph V) (L r s K : ℕ) (hL : 0 < L) (hr : 0 < r)
    (hK : ∀ x y, G.Adj x y → h G L x y ≤ K) :
    let U := good G L r s
    tiltBase r * (mass G : ℝ) + (tiltRate r - tiltBase r) * ↑(mass G - mass (restrict G U)) ≤
      tiltDirected G U L r + tiltRate r * (tiltExcBound G L s K : ℝ) := by
  dsimp only
  apply (tilt_edge_lower G (good G L r s) L r hr).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  exact_mod_cast tilt_exceptional_count_le G L r s K hL hK

/-- **Sharp upper plus strict penalty.** `tiltBase r = 1/√r`, and
`tiltRate r = 1/√(r-1/2) > tiltBase r`. Hence the second summand on the left
forces any near-extremizer to have little mass touching the non-good shore. -/
theorem tilt_pruning (G : SimpleGraph V) (L r s K : ℕ) (hL : 0 < L) (hr : 0 < r)
    (hK : ∀ x y, G.Adj x y → h G L x y ≤ K) :
    let U := good G L r s
    let n : ℝ := Fintype.card V
    tiltBase r * (mass G : ℝ) + (tiltRate r - tiltBase r) * ↑(mass G - mass (restrict G U)) ≤
      Real.sqrt n * (n + 2*Real.sqrt (tiltErr G U L r)) + tiltRate r * (tiltExcBound G L s K : ℝ) := by
  dsimp only
  exact (tilt_good_lower G L r s K hL hr hK).trans (add_le_add_left (tilt_directed_le G (good G L r s) L r hr) _)

/-- Explicit mass pruned by replacing `G` with `restrict G U`; no nonempty
vertex-set or positive edge-count assumptions are needed. -/
theorem tilt_lost_mass_le (G : SimpleGraph V) (L r s K : ℕ) (hL : 0 < L) (hr : 0 < r)
    (hK : ∀ x y, G.Adj x y → h G L x y ≤ K) :
    let U := good G L r s
    let n : ℝ := Fintype.card V
    (↑(mass G - mass (restrict G U)) : ℝ) ≤
      (Real.sqrt n * (n + 2*Real.sqrt (tiltErr G U L r)) + tiltRate r * (tiltExcBound G L s K : ℝ)
        - tiltBase r * (mass G : ℝ)) / (tiltRate r - tiltBase r) := by
  dsimp only
  apply (le_div_iff₀ (sub_pos.mpr (tilt_rate_gt r hr))).mpr
  linarith only [tilt_pruning G L r s K hL hr hK]

/-- Dropping the nonnegative penalty gives the sharp unrestricted finite
upper bound on `mass = 2m`. -/
theorem tilt_mass_le (G : SimpleGraph V) (L r s K : ℕ) (hL : 0 < L) (hr : 0 < r)
    (hK : ∀ x y, G.Adj x y → h G L x y ≤ K) :
    let U := good G L r s
    let n : ℝ := Fintype.card V
    (mass G : ℝ) ≤ Real.sqrt r * (Real.sqrt n * (n + 2*Real.sqrt (tiltErr G U L r))
      + tiltRate r * (tiltExcBound G L s K : ℝ)) := by
  dsimp only
  have hpen : 0 ≤ (tiltRate r - tiltBase r) * ↑(mass G - mass (restrict G (good G L r s))) :=
    mul_nonneg (sub_nonneg.mpr (tilt_rate_gt r hr).le) (Nat.cast_nonneg _)
  have hp := tilt_pruning G L r s K hL hr hK
  dsimp only at hp
  have hbound := (le_add_of_nonneg_right hpen).trans hp
  rw [tiltBase, inv_mul_eq_div] at hbound
  rw [mul_comm (Real.sqrt r)]
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hr))).mp hbound

end
end Inv713
