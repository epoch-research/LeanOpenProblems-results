import FormalConjecturesUtil

/-! Divergent schedules respecting prescribed finite thresholds. -/

namespace Erdos74.Disproof
open Filter

/-- Any family of finite thresholds is respected by some divergent function. -/
theorem exists_slow_schedule (B : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ B i → f n ≤ i := by
  classical
  have h : ∀ n : ℕ, ∃ i, n ≤ max i (B i) := fun n => ⟨n, le_max_left _ _⟩
  let f : ℕ → ℕ := fun n => Nat.find (h n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro k
    let M := (Finset.range k).sup (fun i => max i (B i))
    refine ⟨M + 1, fun n hn => ?_⟩
    by_contra! hlt
    have hle : max (f n) (B (f n)) ≤ M :=
      Finset.le_sup (f := fun i => max i (B i)) (Finset.mem_range.mpr hlt)
    have hspec : n ≤ max (f n) (B (f n)) := Nat.find_spec (h n)
    omega
  · intro i n hn
    exact Nat.find_min' (h n) (hn.trans (le_max_right i (B i)))

def stageRadius (i : ℕ) : ℕ := 100 * (i + 2)^4

theorem stageRadius_mono : Monotone stageRadius := by
  intro i j hij
  dsimp [stageRadius]
  gcongr

theorem self_le_stageRadius (i : ℕ) : i ≤ stageRadius i := by
  unfold stageRadius
  ring_nf
  omega

/-- Uniform radius budget for the entire next layer, using the rough center count. -/
theorem cover_le_stageRadius {i m : ℕ} (hm : m ≤ 2 * (i + 2)^2) :
    (4 * (i + 1) + 4) * (m + 1) ≤ stageRadius i := by
  calc
    _ ≤ (4 * (i + 1) + 4) * (2 * (i + 2)^2 + 1) := by gcongr
    _ ≤ _ := by unfold stageRadius; ring_nf; omega

end Erdos74.Disproof
