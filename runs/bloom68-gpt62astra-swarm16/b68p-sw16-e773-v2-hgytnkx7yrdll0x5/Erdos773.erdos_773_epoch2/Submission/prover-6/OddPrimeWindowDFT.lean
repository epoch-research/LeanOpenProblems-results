import Submission.OddPrimeWindowFourier
import Submission.PeriodicMask773

/-! # The moving diamond window on one fixed finite frequency grid

Take `K ≥ 2B`, so `P = 2K+1 > 4B`. On `square B`, both `x+y` and `x−y`
are centered representatives modulo `P`. Even for arbitrarily wide strips,
clipping the strip radius at `K` is exact there. We use the unpunctured interval
DFT from `Erdos773.ChirpWindow`. Both the mode set and the summable envelope
are independent of the row radii. There is no periodicity assumption on the test.
-/

noncomputable section
namespace Erdos773.OddPrimeWindow
open Finset

abbrev Cycle (K : ℕ) := ZMod (ChirpWindow.period K)
abbrev Grid (K : ℕ) := Modes (Cycle K) (Cycle K)

def gridFreq {K : ℕ} (k : Cycle K) : ℝ := k.val / (ChirpWindow.period K : ℝ)

def gridSlope {K : ℕ} : Grid K → ℝ × ℝ := slope gridFreq gridFreq

def intervalCoeff (r K : ℕ) : Cycle K → ℂ := ChirpWindow.closedCoeff (min r K) K

def windowCoeff (R S K : ℕ) : Grid K → ℂ := coeff (intervalCoeff (2*R) K) (intervalCoeff (2*S) K)

theorem strip_fourier (r K : ℕ) {u : ℤ} (hu : |u| ≤ (K : ℤ)) :
    strip r u = ∑ k : Cycle K, intervalCoeff r K k * turn (gridFreq k * u) := by
  have hmem : u ∈ Erdos773.Bias.box K := Erdos773.Bias.mem_box.mpr (abs_le.mp hu)
  have hle : u.natAbs ≤ K := by rw [Int.abs_eq_natAbs] at hu; exact_mod_cast hu
  simp only [strip, Int.abs_eq_natAbs, Nat.cast_le]
  simpa only [ChirpWindow.char_int_turns, ChirpWindow.closed_on_box hmem, le_min_iff,
    hle, and_true, intervalCoeff, turn, gridFreq] using
    (ChirpWindow.closed_fourier (min r K) K (u : Cycle K)).symm

/-- Exact synthesis on the specified square, *without* assuming the diamond fits inside it. -/
theorem mask_fourier {B K : ℕ} (hK : 2*B ≤ K) (R S : ℕ) {z : Point} (hz : z ∈ square B) :
    mask R S z = ∑ j : Grid K, windowCoeff R S K j * twist (gridSlope j) z := by
  apply mask_of_strip_expansions
  · apply strip_fourier
    obtain ⟨hx,hy⟩ := mem_square.mp hz
    simp only [abs_le] at hx hy ⊢; omega
  · apply strip_fourier
    obtain ⟨hx,hy⟩ := mem_square.mp hz
    simp only [abs_le] at hx hy ⊢; omega

def intervalBound {K : ℕ} (k : Cycle K) : ℝ :=
  ChirpWindow.envelope k + (ChirpWindow.period K : ℝ)⁻¹

theorem norm_intervalCoeff_le (r K : ℕ) (k : Cycle K) :
    ‖intervalCoeff r K k‖ ≤ intervalBound k := ChirpWindow.norm_closedCoeff_le (min_le_right _ _) _

theorem intervalBound_nonneg {K : ℕ} (k : Cycle K) : 0 ≤ intervalBound k :=
  (norm_nonneg _).trans (norm_intervalCoeff_le 0 K k)

/-- A **common pointwise** majorant, so rows may have unrelated strip widths. -/
def modeBound {K : ℕ} (j : Grid K) : ℝ := intervalBound j.1 * intervalBound j.2.1 / 2

theorem norm_windowCoeff_le (R S K : ℕ) (j : Grid K) : ‖windowCoeff R S K j‖ ≤ modeBound j := by
  simp only [windowCoeff, coeff, modeBound, norm_div, Complex.norm_ofNat, norm_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul (norm_intervalCoeff_le ..) (norm_intervalCoeff_le ..)
    (norm_nonneg _) (intervalBound_nonneg _)) (by norm_num)

theorem modeBound_nonneg {K : ℕ} (j : Grid K) : 0 ≤ modeBound j :=
  (norm_nonneg _).trans (norm_windowCoeff_le 0 0 K j)

/-- With the minimal `K=2B`, this is `100 * log(4B+2)^2`. -/
def budget (K : ℕ) : ℝ := 100 * Real.log ((ChirpWindow.period K : ℝ)+1)^2

theorem sum_modeBound_le (K : ℕ) : (∑ j : Grid K, modeBound j) ≤ budget K := by
  have he : (∑ j : Grid K, modeBound j) = (∑ k : Cycle K, intervalBound k)^2 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, modeBound, sq, sum_mul_sum]
    exact sum_congr rfl (fun _ _ ↦ sum_congr rfl (fun _ _ ↦ by ring))
  rw [he, budget]
  have hb : (∑ k : Cycle K, intervalBound k) ≤ 10 * Real.log ((ChirpWindow.period K : ℝ)+1) :=
    ChirpWindow.sum_closedEnvelope_le K
  calc
    _ ≤ (10 * Real.log ((ChirpWindow.period K : ℝ)+1))^2 := by
      gcongr; exact sum_nonneg fun _ _ ↦ intervalBound_nonneg _
    _ = _ := by ring

theorem window_l1 (R S K : ℕ) : (∑ j : Grid K, ‖windowCoeff R S K j‖) ≤ budget K :=
  (sum_le_sum fun j _ ↦ norm_windowCoeff_le R S K j).trans (sum_modeBound_le K)

/-- Logarithmic budget on the user's external scale `N`, with the scale relation explicit. -/
theorem budget_le_log_sq {K N d : ℕ} (hP : ChirpWindow.period K + 1 ≤ N^d) :
    budget K ≤ (100 * (d : ℝ)^2) * (Real.log N)^2 := by
  have hp : 0 < (ChirpWindow.period K : ℝ) + 1 := by positivity
  have h := Real.log_le_log hp (show (ChirpWindow.period K : ℝ) + 1 ≤ (N : ℝ)^d by exact_mod_cast hP)
  rw [Real.log_pow] at h
  unfold budget
  calc
    _ ≤ 100 * ((d : ℝ)*Real.log N)^2 := by
      gcongr; exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (ChirpWindow.period K)])
    _ = _ := by ring

/-- No modulus parameter to choose: use `P=4B+1`. For instance `B ≤ N²` costs
at most `2500 * log(N)^2`, uniformly in the two original radii. -/
theorem bounded_expansion {B N d : ℕ} (hN : 2 ≤ N) (hB : B ≤ N^d) (R S : ℕ) :
    (∀ z ∈ square B, mask R S z =
      ∑ j : Grid (2*B), windowCoeff R S (2*B) j * twist (gridSlope j) z) ∧
    (∑ j : Grid (2*B), ‖windowCoeff R S (2*B) j‖) ≤
      (100 * ((d : ℝ)+3)^2) * (Real.log N)^2 := by
  refine ⟨fun _ hz ↦ mask_fourier le_rfl R S hz, (window_l1 ..).trans ?_⟩
  have hd : 0 < N^d := pow_pos (by omega) _
  have h3 : 8 ≤ N^3 := by simpa using (Nat.pow_le_pow_left hN 3)
  have hP : ChirpWindow.period (2*B) + 1 ≤ N^(d+3) := calc
    _ ≤ N^d * 8 := by dsimp [ChirpWindow.period]; omega
    _ ≤ N^d * N^3 := Nat.mul_le_mul_left _ h3
    _ = _ := (pow_add ..).symm
  simpa using budget_le_log_sq hP

end Erdos773.OddPrimeWindow
