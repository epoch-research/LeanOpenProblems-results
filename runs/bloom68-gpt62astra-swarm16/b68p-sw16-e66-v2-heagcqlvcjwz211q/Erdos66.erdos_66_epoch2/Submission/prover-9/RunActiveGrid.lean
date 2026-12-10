import Submission.RunGrid
import Submission.NearScale

/-! ## Residue-table estimates for the actual operands retained by the scheduled near cut -/

namespace Erdos66.RunActiveGrid

open Filter Finset RunBudgets WorldPeriod

variable {extra : ℕ → ℕ} (R : Scheduled extra)

/-- A retained operand up to the slab maximum lies in an eligible era. -/
lemma eligible_of_near {N x : ℕ}
    (hx : NearBands.near R.world.layout (NearScale.A R.G N + NearScale.Q R.world.layout N) x)
    (hxM : x ≤ 2 * N) : ScheduleNear.Eligible R.G N (R.world.ctx x).era :=
  NearScale.eligible R.G R.world.layout ⟨R.world_P, R.world_hi⟩ hx hxM

/-- Both eras of an active pair are eligible, witnessed by the two actual operands. -/
theorem eligible_of_activePair {N n i k : ℕ} (hn : n ≤ 2 * N)
    (h : NearBands.activePair R.world.layout n (2 * N)
      (NearScale.A R.G N + NearScale.Q R.world.layout N) i k) :
    ScheduleNear.Eligible R.G N i ∧ ScheduleNear.Eligible R.G N k := by
  obtain ⟨x, hx, rfl, rfl, hxM⟩ := h
  obtain ⟨_, ha, hb⟩ := NearBands.mem_set.mp hx
  exact ⟨eligible_of_near R ha hxM, eligible_of_near R hb ((Nat.sub_le ..).trans hn)⟩

/-- On every sufficiently late dyadic slab, all retained operands have ports below
and every active pair satisfies the ordinary and marked table bounds at that target. -/
theorem dyadic_bounds : ∀ᶠ b : ℕ in atTop,
    let N : ℕ := 2 ^ b
    let G := R.world
    let t := NearScale.A R.G N + NearScale.Q G.layout N
    ∀ n, N ≤ n → n < 2 * N →
      (∀ x ∈ NearBands.set G.layout n t, PortsBelow G (G.ctx x).era) ∧
      ∀ i k, NearBands.activePair G.layout n (2 * N) t i k →
        |(∑ u ∈ range (q G i k), full G i k n u) - (q G i k : ℝ)| ≤
          (2 * RunCaps.α R b) * q G i k ∧
        (∑ u ∈ range (q G i k), rare G i k n u) ≤
          (RunCaps.α R b / Real.exp (RunCaps.W R b)) * q G i k := by
  filter_upwards [RunGrid.dyadic_bounds R] with b hg
  dsimp only
  intro n _ hu
  constructor
  · intro x hx
    obtain ⟨hxn, hnear, _⟩ := NearBands.mem_set.mp hx
    have hi := eligible_of_near R hnear (hxn.trans hu.le)
    exact (hg _ _ hi hi).1.1
  · intro i k h
    obtain ⟨hi, hk⟩ := eligible_of_activePair R hu.le h
    exact (hg i k hi hk).2 n

end Erdos66.RunActiveGrid
