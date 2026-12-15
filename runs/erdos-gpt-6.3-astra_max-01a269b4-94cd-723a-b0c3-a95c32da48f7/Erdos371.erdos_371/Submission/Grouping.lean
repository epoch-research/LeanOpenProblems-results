import Submission.TransferSetup

/-!
# Partition into blocks and slots

Each shift `d` has `d` consecutive blocks of length `X`. In its slot `j` we
allow `2 * 2^j` blocks and use only those indexed by `l < d`. A shift outside
all the chosen slots has zero contribution by the cutoff condition.
-/
noncomputable section
namespace ET.GP
open Finset

lemma avg_blocks (d X : ℕ) (F : ℕ → ℝ) :
    avg (d*X) F = (1 / (d:ℝ)) * ∑ l ∈ range d, avg X (fun n ↦ F (l*X+n)) := by
  have hs : (∑ n ∈ range (d*X), F (n+1)) =
      ∑ l ∈ range d, ∑ n ∈ range X, F (l*X+(n+1)) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_mul, sum_range_add, sum_range_succ _ d, ih]
      simp only [Nat.add_assoc]
  simp only [PD.avg_range, Nat.cast_mul, hs, ← sum_div]
  rw [div_mul_eq_div_div_swap, one_div, inv_mul_eq_div]

/-- Insert the block averages of a single shift into their unique slot. -/
lemma slot_blocks {J j d : ℕ} (hd : d ≤ 2 * 2^j) (X : ℕ) (F : ℕ → ℝ)
    (hz : ¬ j < J → ∀ n, F n = 0) :
    avg (d*X) F = ∑ i ∈ range J, ∑ l ∈ range (2 * 2^i),
      if j = i ∧ l < d then
        (1 / (2:ℝ)^i) * ((2:ℝ)^i / d * avg X (fun n ↦ F (l*X+n))) else 0 := by
  by_cases hj : j < J
  · have hf : (range (2 * 2^j)).filter (fun l ↦ l < d) = range d := by
      ext l
      simp only [mem_filter, mem_range]
      exact and_iff_right_of_imp fun hl ↦ hl.trans_le hd
    rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
    · simp only [true_and]
      rw [← sum_filter, hf, ← mul_sum, ← mul_sum, ← mul_assoc, ← mul_div_assoc,
        div_mul_cancel₀ _ (by positivity), avg_blocks]
    · intro i _ hi
      simp [Ne.symm hi]
  · simp [avg, hz hj]

end ET.GP

namespace ET.Transfer
open Finset Pad

theorem block_partition {P Q : Finset ℕ} {u : Cutoff} {J k : ℕ} {B δ : ℝ}
    (h : Ready P Q u J k B δ) (X : ℕ) (f g : ℕ → ℝ) :
    trimmed P Q u X f g = ∑ j ∈ range J, (1/(2:ℝ)^j) *
      ∑ l ∈ range (2 * 2^j), avg X (fun n ↦ grouped P Q u j l f g (l*X+n)) := by
  simp only [trimmed, grouped, avg_sum, mul_avg, mul_sum]
  simp_rw [sum_comm (t := P)]
  refine sum_congr rfl fun p hp ↦ ?_
  simp only [active, sum_filter]
  simp_rw [sum_comm (t := Q.powerset)]
  refine sum_congr rfl fun S hs ↦ ?_
  refine GP.slot_blocks (step_bounds h hp hs rfl).2.le X _ ?_
  intro hj n
  have hu : u n S = 0 := by
    by_contra hn
    exact hj (h.slots p hp n S hs hn)
  rw [term, hu, mul_zero, zero_mul]

end ET.Transfer
