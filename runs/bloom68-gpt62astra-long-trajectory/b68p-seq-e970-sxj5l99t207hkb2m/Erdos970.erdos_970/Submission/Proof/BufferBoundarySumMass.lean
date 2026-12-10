import Submission.Proof.BufferDefs
import Submission.Proof.EdgeBoundaryPrime

/-! # Prime mass and transport at buffered last rows

The whole stop band has bounded harmonic mass. The strip has a second,
smaller budget: its width in `log p` is only `2*H/3`. The prime interval
estimate uses a strict lower and an inclusive upper cut in both cases.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Real
noncomputable section

private theorem lastRow_log_bounds {T V s H : ℝ} {p : ℕ} (hT : 1 < T) (hs : 2 ≤ s)
    (hH : 0 ≤ H) (hL : 100*(H+1) ≤ log T) (hp : p ∈ lastRows T V s H) :
    log T/4 < log p ∧ log p ≤ log T/2 := by
  obtain ⟨he,hstop⟩ := mem_filter.mp hp
  obtain ⟨hpr,_,hz⟩ := mem_edgeChildren.mp he
  have hu := log_le_log (Nat.cast_pos.mpr hpr.pos) hz
  rw [log_rpow (zero_lt_one.trans hT)] at hu
  have hhalf := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hs)
    (log_pos hT).le
  exact ⟨by linarith only [hH,hL,hstop], by linarith only [hu,hhalf]⟩

/-- Fixed band containing every last row, including the buffered stops on
what would otherwise be the interior side of the cube cut. -/
theorem lastRow_prime_band {T V s H : ℝ} {p : ℕ} (hT : 1 < T) (hs : 2 ≤ s)
    (hH : 0 ≤ H) (hL : 100*(H+1) ≤ log T) (hp : p ∈ lastRows T V s H) :
    T^(1/4 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ sqrt T := by
  have hT₀ := zero_lt_one.trans hT
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr (mem_edgeChildren.mp (mem_filter.mp hp).1).1.pos
  obtain ⟨hl,hu⟩ := lastRow_log_bounds hT hs hH hL hp
  rw [← log_lt_log_iff (rpow_pos_of_pos hT₀ _) hp₀, ← log_le_log_iff hp₀ (sqrt_pos.mpr hT₀),
    log_rpow hT₀, log_sqrt hT₀.le]
  exact ⟨by linarith only [hl], hu⟩

/-- At `s = 4` the strict lower endpoint already excludes every candidate. -/
theorem lastRows_eq_empty_of_four_le {T V s H : ℝ} (hT : 1 < T) (hs : 4 ≤ s)
    (hH : 0 ≤ H) (hL : 100*(H+1) ≤ log T) : lastRows T V s H = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hl := (lastRow_prime_band hT ((by norm_num : (2:ℝ) ≤ 4).trans hs) hH hL hp).1
  have hu := (mem_edgeChildren.mp (mem_filter.mp hp).1).2.2
  exact hl.not_ge (hu.trans (rpow_le_rpow_of_exponent_le hT.le (one_div_le_one_div_of_le (by norm_num) hs)))

/-- The parent weight is bounded below only when the selected set is nonempty. -/
theorem lastRows_wt_lower {T V s H : ℝ} (hT : 1 < T) (hH : 0 ≤ H) (hL : 100*(H+1) ≤ log T)
    {R : Finset ℕ} (hR : R ⊆ lastRows T V s H) (hne : R.Nonempty) : (b / max 4 b)^5 ≤ wt s := by
  obtain ⟨p,hp⟩ := hne
  have hs : s < 4 := lt_of_not_ge fun h4 => by
    have he := hR hp
    rw [lastRows_eq_empty_of_four_le hT h4 hH hL] at he
    exact notMem_empty _ he
  have hb : 0 < b := by norm_num [b]
  rw [max_comm 4 b, wt]
  exact pow_le_pow_left₀ (div_nonneg hb.le (hb.le.trans (le_max_left ..)))
    (div_le_div_of_nonneg_left hb.le (hb.trans_le (le_max_left ..)) (max_le_max_left b hs.le)) 5

/-- One absolute coefficient for the full harmonic mass and the strip density. -/
def lastHarmonicConst : ℝ := 4*(primeReciprocalConst+1)

theorem lastHarmonicConst_pos : 0 < lastHarmonicConst := by
  unfold lastHarmonicConst; positivity [primeReciprocalConst_pos]

private theorem harmonic_le_of_log_bounds {R : Finset ℕ} {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hR : ∀ p ∈ R, p.Prime ∧ x < log p ∧ log p ≤ y) :
    (∑ p ∈ R, (p : ℝ)⁻¹) ≤ (y-x+primeReciprocalConst)/x := by
  have sub : R ⊆ Boundary.primeBand (exp x) (exp y) := by
    intro p hp
    obtain ⟨hpr,hl,hu⟩ := hR p hp
    have hpos : 0 < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    exact Boundary.mem_primeBand.mpr ⟨hpr, (lt_log_iff_exp_lt hpos).mp hl, (log_le_iff_le_exp hpos).mp hu⟩
  exact (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by positivity)).trans
    (Boundary.recipBand_exp_bounds (by linarith only [hx,add_one_le_exp x]) hxy).2

/-- Bounded harmonic mass on an arbitrary selection of last rows. -/
theorem last_harmonic_le {T V s H : ℝ} (hT : 1 < T) (hs : 2 ≤ s) (hH : 0 ≤ H)
    (hL : 100*(H+1) ≤ log T) {R : Finset ℕ} (hR : R ⊆ lastRows T V s H) :
    (∑ p ∈ R, (p : ℝ)⁻¹) ≤ lastHarmonicConst := by
  have hx : 1 ≤ log T/4 := by linarith only [hH,hL]
  have he := harmonic_le_of_log_bounds hx (show log T/4 ≤ log T/2 by linarith only [hx])
    (fun p hp => ⟨(mem_edgeChildren.mp (mem_filter.mp (hR hp)).1).1, lastRow_log_bounds hT hs hH hL (hR hp)⟩)
  refine he.trans ?_
  rw [show log T/2-log T/4 = log T/4 by ring, add_div, div_self (zero_lt_one.trans_le hx).ne', lastHarmonicConst]
  linarith only [div_le_self primeReciprocalConst_pos.le hx, primeReciprocalConst_pos]

/-- The full half-open strip estimate, before any restriction to the parent's
prime pool. Its discrepancy is paid only once, even on a sparse selection. -/
theorem log_strip_harmonic_le {T H : ℝ} (hH : 0 ≤ H) (hL : 100*(H+1) ≤ log T) {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ log T-H < 3*log p ∧ 3*log p ≤ log T+H) :
    (∑ p ∈ R, (p : ℝ)⁻¹) ≤ lastHarmonicConst*(H+1)/log T := by
  have hx : 1 ≤ log T/4 := by linarith only [hH,hL]
  have hlo : log T/4 ≤ (log T-H)/3 := by linarith only [hH,hL]
  have he := harmonic_le_of_log_bounds (hx.trans hlo)
    (show (log T-H)/3 ≤ (log T+H)/3 by linarith only [hH]) (fun p hp => by
      obtain ⟨hpr,hl,hu⟩ := hR p hp
      exact ⟨hpr, by linarith only [hl], by linarith only [hu]⟩)
  have hC := primeReciprocalConst_pos
  rw [show (log T+H)/3-(log T-H)/3 = 2*H/3 by ring] at he
  calc
    _ ≤ (2*H/3+primeReciprocalConst)/(log T/4) := he.trans
      (div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le hx) hlo)
    _ = (4*(2*H/3+primeReciprocalConst))/log T := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by unfold lastHarmonicConst; nlinarith only [mul_nonneg hC.le hH,hH])
      (by linarith only [hx])

/-- On `stripRows` the lower test comes from `lastRows` and the upper test
includes equality. No endpoint atom needs to be discarded. -/
theorem strip_harmonic_le {T V s H : ℝ} (hH : 0 ≤ H) (hL : 100*(H+1) ≤ log T)
    {R : Finset ℕ} (hR : R ⊆ stripRows T V s H) :
    (∑ p ∈ R, (p : ℝ)⁻¹) ≤ lastHarmonicConst*(H+1)/log T := by
  apply log_strip_harmonic_le hH hL
  intro p hp
  obtain ⟨hlast,hu⟩ := mem_filter.mp (hR hp)
  obtain ⟨he,hl⟩ := mem_filter.mp hlast
  exact ⟨(mem_edgeChildren.mp he).1, by linarith only [hl], hu⟩

private theorem secondary_ratio_sum_le_recip {T V s : ℝ} (hT : 1 < T) (hs : 2 ≤ s) (hsV : s ≤ V)
    {R : Finset ℕ} (hR : R ⊆ edgeChildren T V s) :
    (∑ p ∈ R, secondaryUnit (T/p)/secondaryUnit T) ≤ 4*∑ p ∈ R, (p : ℝ)⁻¹ := by
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have he := hR hp
  simpa only [div_eq_mul_inv] using (exit_unit_ratios_le hT (mem_edgeChildren.mp he).1
    (one_le_childParam_of_mem_edgeChildren hT hs hsV he)).1

/-- Secondary ratios on the entire stop band (or any subset). -/
theorem last_secondary_ratio_sum_le {T V s H : ℝ} (hT : 1 < T) (hs : 2 ≤ s) (hsV : s ≤ V)
    (hH : 0 ≤ H) (hL : 100*(H+1) ≤ log T) {R : Finset ℕ} (hR : R ⊆ lastRows T V s H) :
    (∑ p ∈ R, secondaryUnit (T/p)/secondaryUnit T) ≤ 4*lastHarmonicConst :=
  (secondary_ratio_sum_le_recip hT hs hsV (fun _ hp => (mem_filter.mp (hR hp)).1)).trans
    (mul_le_mul_of_nonneg_left (last_harmonic_le hT hs hH hL hR) (by norm_num))

/-- The secondary ratios retain the small `(H+1)/log T` factor on the strip. -/
theorem strip_secondary_ratio_sum_le {T V s H : ℝ} (hT : 1 < T) (hs : 2 ≤ s) (hsV : s ≤ V)
    (hH : 0 ≤ H) (hL : 100*(H+1) ≤ log T) {R : Finset ℕ} (hR : R ⊆ stripRows T V s H) :
    (∑ p ∈ R, secondaryUnit (T/p)/secondaryUnit T) ≤ 4*(lastHarmonicConst*(H+1)/log T) :=
  (secondary_ratio_sum_le_recip hT hs hsV (fun _ hp => (mem_filter.mp (mem_filter.mp (hR hp)).1).1)).trans
    (mul_le_mul_of_nonneg_left (strip_harmonic_le hH hL hR) (by norm_num))

/-- A baseline secondary unit on every row and `h+1` extra units only on
the strip cost boundedly many parent units, not `O(h+1)` parent units. -/
theorem last_allowance_sum_le {h T V s H : ℝ} (hh : 0 ≤ h) (hT : 1 < T) (hs : 2 ≤ s)
    (hsV : s ≤ V) (hH : 0 ≤ H) (hL : 100*(H+1) ≤ log T) (hw : (h+1)*(H+1) ≤ log T)
    {R : Finset ℕ} (hR : R ⊆ lastRows T V s H) :
    (∑ p ∈ R, (1 + (if p ∈ stripRows T V s H then h+1 else 0))*secondaryUnit (T/p)) ≤
      (8*lastHarmonicConst)*secondaryUnit T := by
  let W := R.filter (· ∈ stripRows T V s H)
  have hW : W ⊆ stripRows T V s H := fun _ hp => (mem_filter.mp hp).2
  have hF : 0 < secondaryUnit T := div_pos (zero_lt_one.trans hT) (sq_pos_of_pos (log_pos hT))
  apply (div_le_iff₀ hF).mp
  calc
    _ = (∑ p ∈ R, secondaryUnit (T/p)/secondaryUnit T) +
        (h+1)*∑ p ∈ W, secondaryUnit (T/p)/secondaryUnit T := by
      rw [sum_div, mul_sum, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    _ ≤ 4*lastHarmonicConst + (h+1)*(4*(lastHarmonicConst*(H+1)/log T)) := add_le_add
      (last_secondary_ratio_sum_le hT hs hsV hH hL hR) (mul_le_mul_of_nonneg_left
        (strip_secondary_ratio_sum_le hT hs hsV hH hL hW) (by linarith only [hh]))
    _ = 4*lastHarmonicConst + (4*lastHarmonicConst)*((h+1)*(H+1)/log T) := by ring
    _ ≤ _ := by
      have hr := (div_le_one (log_pos hT)).mpr hw
      linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 4*lastHarmonicConst by positivity [lastHarmonicConst_pos])]

end
end Erdos970.Research.Brun.Edge.Buffer
