import Submission.ClockBase

/-! A slowly growing meter obtained by inverting rapidly growing thresholds. -/
namespace Erdos66.Clock
open Filter

/-- Take the first positive level whose next threshold exceeds `x`. -/
private lemma stair_inverse (ℓ : ℕ → ℝ) (hℓ : ∀ u, 2 ≤ ℓ u ∧ (u : ℝ) ≤ ℓ u)
    (hstep : ∀ u, ℓ u * ℓ u + 1 ≤ ℓ (u+1)) :
    ∃ m : ℝ → ℕ, Monotone m ∧ (∀ x, 1 ≤ m x) ∧ Tendsto m atTop atTop ∧
      ∀ᶠ x : ℝ in atTop, ℓ (m x) ≤ x ∧ m (x*x) ≤ m x + 1 := by
  have hmono : Monotone ℓ := monotone_nat_of_le_succ fun u ↦ by
    nlinarith only [(hℓ u).1, hstep u]
  have ex (x : ℝ) : ∃ u : ℕ, 1 ≤ u ∧ x < ℓ (u+1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    refine ⟨n+1, Nat.succ_pos _, hn.trans_le ?_⟩
    exact (Nat.cast_le.mpr (show n ≤ n+1+1 by omega)).trans (hℓ _).2
  let m (x : ℝ) := Nat.find (ex x)
  have spec (x : ℝ) : 1 ≤ m x ∧ x < ℓ (m x + 1) := Nat.find_spec (ex x)
  have ht : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun u ↦ ?_
    filter_upwards [eventually_ge_atTop (ℓ u)] with x hx
    exact le_of_not_gt fun h ↦ (spec x).2.not_ge ((hmono (Nat.succ_le_of_lt h)).trans hx)
  refine ⟨m, ?_, fun x ↦ (spec x).1, ht, ?_⟩
  · intro x y hxy
    exact Nat.find_min' (ex x) ⟨(spec y).1, hxy.trans_lt (spec y).2⟩
  filter_upwards [ht.eventually_ge_atTop 2, eventually_ge_atTop 0] with x hx hx0
  constructor
  · refine le_of_not_gt fun h ↦ Nat.find_min (ex x) (show m x - 1 < m x by omega)
      ⟨by omega, ?_⟩
    rwa [Nat.sub_add_cancel (spec x).1]
  · refine Nat.find_min' (ex (x*x)) ⟨Nat.succ_pos _, ?_⟩
    exact (mul_self_lt_mul_self hx0 (spec x).2).trans_le
      ((le_add_of_nonneg_right zero_le_one).trans (hstep _))

/-- A meter that eventually respects both the real and natural entry bounds. -/
theorem staircase (H : ℕ → ℝ) (T : ℕ → ℕ) :
    ∃ m : ℝ → ℕ, Meter m H ∧ ∀ᶠ b : ℕ in Filter.atTop, T (m b) ≤ b := by
  let B (u : ℕ) : ℝ := max (max 2 (u : ℝ)) (max (max (H u) ((u : ℝ)^4)) (T u : ℝ))
  let ℓ : ℕ → ℝ := Nat.rec (motive := fun _ ↦ ℝ) (B 0) fun u y ↦ max (B (u+1)) (y*y+1)
  have hstep (u : ℕ) : ℓ u * ℓ u + 1 ≤ ℓ (u+1) := le_max_right (B (u+1)) _
  have hB (u : ℕ) : B u ≤ ℓ u := by
    cases u with
    | zero => exact le_rfl
    | succ u => exact le_max_left (B (u+1)) (ℓ u * ℓ u + 1)
  simp only [B, max_le_iff] at hB
  obtain ⟨m, hm, hpos, ht, hev⟩ := stair_inverse ℓ (fun u ↦ (hB u).1) hstep
  refine ⟨m, ⟨hm, hpos, ht, ?_⟩, ?_⟩
  · filter_upwards [hev] with x hx
    obtain ⟨hH, hpow⟩ := (hB (m x)).2.1
    exact ⟨hH.trans hx.1, hpow.trans hx.1, hx.2⟩
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually hev] with b hb
    exact (Nat.cast_le (α := ℝ)).mp ((hB (m b)).2.2.trans hb.1)

end Erdos66.Clock
