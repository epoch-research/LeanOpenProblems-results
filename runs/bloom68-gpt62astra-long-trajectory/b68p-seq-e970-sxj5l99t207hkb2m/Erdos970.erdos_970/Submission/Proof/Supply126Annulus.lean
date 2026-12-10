import Submission.Proof.Supply126Columns
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Disjoint admissible doublings in the real annulus, with floors -/
namespace Erdos970.Research.Supply126
open Finset Real
noncomputable section

/-- The first integral dyad starts at `ceil z`; allocating half the width
absorbs this rounding without any loss growing with a slot parameter. -/
def blocks (W : ℝ) : ℕ := ⌊logb 2 (W/2)⌋₊
def start (z : ℝ) (i : ℕ) : ℕ := 2^i*⌈z⌉₊

theorem blocks_spec {W : ℝ} (hW : 16 ≤ W) :
    (2:ℝ)^(blocks W) ≤ W/2 ∧ log W / 2 ≤ blocks W := by
  have h : 0 < W/2 := by linarith
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hlog : 4*log 2 ≤ log W := by
    have := log_le_log (by norm_num : 0<(2:ℝ)^4) (by norm_num; exact hW : (2:ℝ)^4 ≤ W)
    simpa only [log_pow,Nat.cast_ofNat] using this
  have hlog' := log_div (show W ≠ 0 by linarith) (by norm_num : (2:ℝ)≠0)
  have hn : 0 ≤ logb 2 (W/2) := div_nonneg (log_nonneg (by linarith)) h₂.le
  constructor
  · rw [← rpow_natCast,← rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) h]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    exact Nat.floor_le hn
  · have hh := Nat.lt_floor_add_one (logb 2 (W/2))
    change log (W/2) /log 2 < (blocks W:ℝ) + 1 at hh
    rw [div_lt_iff₀ h₂,hlog'] at hh
    have := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) (blocks W))
    linarith only [hh,this,hlog,Nat.cast_nonneg (α := ℝ) (blocks W)]

/-- Harmonic sum over *every* qualifying integer in the annulus; the proof
uses the contained disjoint integer dyads only as a lower estimate. -/
theorem annulus_harmonic {T D S : Finset ℕ} {r : ℕ} {z W : ℝ} (hz : 1 ≤ z) (hW : 16 ≤ W)
    (adm : ∀ i < blocks W, Admissible T D S r (start z i)) :
    log W / 512 ≤ recip (annulus T D S r z W) := by
  classical
  let g (i : ℕ) := good T D S r (start z i)
  let U := (range (blocks W)).biUnion g
  have sep {i j : ℕ} (hij : i<j) : 2*start z i ≤ start z j := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    simp only [pow_succ] at hh
    dsimp only [start]; nlinarith only [Nat.mul_le_mul_right ⌈z⌉₊ hh]
  have hd : ((range (blocks W) : Finset ℕ) : Set ℕ).PairwiseDisjoint g := by
    intro i _ j _ hij
    apply disjoint_left.mpr; intro n hi hj
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_good.mp hi).1
    obtain ⟨h₃,h₄⟩ := mem_Ioc.mp (mem_good.mp hj).1
    rcases lt_or_gt_of_ne hij with h | h
    · have := sep h; omega
    · have := sep h; omega
  have hs : U ⊆ annulus T D S r z W := by
    intro n hn; obtain ⟨i,hi,hg⟩ := mem_biUnion.mp hn
    obtain ⟨hI,hrest⟩ := mem_good.mp hg
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hI
    have hs₁ : z ≤ start z i := (Nat.le_ceil z).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (pow_pos (by decide) i)))
    have hs₂ : 2*start z i ≤ 2^(blocks W)*⌈z⌉₊ := by
      have hh := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_of_lt (mem_range.mp hi))
      simp only [pow_succ] at hh
      dsimp only [start]; nlinarith only [Nat.mul_le_mul_right ⌈z⌉₊ hh]
    have hc : (⌈z⌉₊:ℝ) ≤ 2*z := by linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hz),hz]
    have hlast := mul_le_mul (blocks_spec hW).1 hc (Nat.cast_nonneg _) (by linarith : 0 ≤ W/2)
    refine (mem_annulus (zero_le_one.trans hz)).mpr ⟨hs₁.trans_lt (Nat.cast_lt.mpr h₁),?_,hrest⟩
    have hcast : (n:ℝ) ≤ (2:ℝ)^blocks W*⌈z⌉₊ := by exact_mod_cast h₂.trans hs₂
    linarith only [hcast,hlast]
  have hU : recip U = ∑ i ∈ range (blocks W), recip (g i) := sum_biUnion hd
  calc log W /512 ≤ (blocks W:ℝ)/256 := by linarith only [(blocks_spec hW).2]
       _ = ∑ _i ∈ range (blocks W), (1/256:ℝ) := by simp; ring
       _ ≤ ∑ i ∈ range (blocks W), recip (g i) := sum_le_sum fun i hi => dyad_harmonic (adm _ (mem_range.mp hi))
       _ = _ := hU.symm
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity

/-- Finite gain, with order of parameters visible: for the ordinary extra
family `P={1}`; with a defect the identical bound has `recip P` instead. -/
theorem extra_gain {T D S Q P : Finset ℕ} (b : Banks T D S Q P) {r : ℕ} {X W : ℝ} (hX : 0 ≤ X) (hW : 16 ≤ W)
    (hz : ∀ q ∈ Q, ∀ t ∈ P, 1 ≤ X/(base q:ℝ)/t)
    (adm : ∀ q ∈ Q, ∀ t ∈ P, ∀ i < blocks W, Admissible T D S r (start (X/(base q:ℝ)/t) i)) :
    recip Q * recip P * (log W/512) ≤ phiMass (extra T D S Q P r X W) :=
  extra_harmonic b hX fun q hq t ht => annulus_harmonic (hz q hq t ht) hW (adm q hq t ht)

end
end Erdos970.Research.Supply126
