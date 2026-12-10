import Submission.Hierarchy

/-! # The absolute order threshold for parent lists -/
namespace EG
noncomputable section
open Filter Hierarchy

/-- Absolute threshold in the order `S.card`, not the order of the ambient type. -/
def candidateThreshold : ℕ := (eventually_atTop.mp eventually_log_room).choose

namespace Candidate

/-- Incoming budget for a *single* round. -/
def slots (L : ℝ) : ℕ := ⌈3*L^50⌉₊

/-- Enough slots for Hall, cut budget for all rounds, and a small enough total
load. The cutoff supplies at least two vertices even in a proper cluster. -/
theorem bounds_at_threshold {n s : ℕ} (hn : candidateThreshold ≤ n)
    (hlo : (logOrder n)^3000 ≤ (s:ℝ)) :
    2 ≤ cutoff n (logOrder n) ∧ 3 ≤ kappa (logOrder n) * slots (logOrder n) ∧
    ((2 * listSize (logOrder n) : ℕ) : ℝ) ≤ (s:ℝ)/4 ∧
    2 * listSize (logOrder n) * slots (logOrder n) ≤ listCap (logOrder n) := by
  let L := logOrder n
  obtain ⟨_,h100,h24,_⟩ := (eventually_atTop.mp eventually_log_room).choose_spec n hn
  change 100 ≤ L at h100; change L^24 ≤ n at h24; change L^3000 ≤ (s:ℝ) at hlo
  have hL : 1 ≤ L := by linarith only [h100]
  have hpos : 0 < L := zero_lt_one.trans_le hL
  have ht : (listSize L:ℝ) ≤ 2*L^3 := calc
    (⌈L^3⌉₊:ℝ) ≤ L^3+1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by linarith only [one_le_pow₀ (n := 3) hL]
  have hr : (slots L:ℝ) ≤ 4*L^50 := calc
    (⌈3*L^50⌉₊:ℝ) ≤ 3*L^50+1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by linarith only [one_le_pow₀ (n := 50) hL]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 2 ≤ (n:ℝ)/L^12; apply (le_div_iff₀ (pow_pos hpos _)).mpr
    exact (coeff_pow_le hL (by linarith only [h100]) (show 12 < 24 by decide)).trans h24
  · calc (3:ℝ) = 1/L^50 * (3*L^50) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil (3*L^50)) (by positivity)
  · change ((2 * listSize L : ℕ):ℝ) ≤ _; push_cast
    have h16 := (coeff_pow_le hL (show 16 ≤ L by linarith only [h100]) (show 3 < 3000 by decide)).trans hlo
    linarith only [ht,h16]
  · have hu : 2*(listSize L:ℝ)*slots L ≤ L^60 := calc
      _ ≤ 2*(2*L^3)*(4*L^50) := by gcongr
      _ = 16*L^53 := by ring
      _ ≤ _ := coeff_pow_le hL (by linarith only [h100]) (by decide)
    exact_mod_cast hu.trans (Nat.le_ceil (L^60))

end Candidate
end
end EG
