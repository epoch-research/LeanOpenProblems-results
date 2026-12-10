import Mathlib

/-!
Uniformly transferring finite modular convolution counts to archimedean
subintervals.  This file uses the period on ℕ only for the *fixed-sum slice*
`f x`.  In particular, the two summands can have different templates provided
a common period exists.
-/
namespace Erdos66.PeriodicTransfer
open Finset

/-- Sum of consecutive terms, starting at `a` with length `len`. -/
def block (f : ℕ → ℝ) (a len : ℕ) : ℝ := ∑ i ∈ range len, f (a + i)

@[simp] lemma block_zero_length (f : ℕ → ℝ) (a : ℕ) : block f a 0 = 0 := by simp [block]

lemma block_eq_Ico (f : ℕ → ℝ) (a len : ℕ) : block f a len = ∑ i ∈ Ico a (a + len), f i := by
  rw [sum_Ico_eq_sum_range]; simp [block]

lemma block_add_length (f : ℕ → ℝ) (a x y : ℕ) :
    block f a (x+y) = block f a x + block f (a+x) y := by
  simp [block, sum_range_add, Nat.add_assoc]

lemma block_nonneg {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (a ℓ : ℕ) : 0 ≤ block f a ℓ :=
  sum_nonneg (fun i _ ↦ hf (a+i))

lemma block_mono_length {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (a : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    block f a x ≤ block f a y := by
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hxy) (fun i _ _ ↦ hf _)

lemma block_one_period {f : ℕ → ℝ} {P : ℕ} (hf : Function.Periodic f P) (a : ℕ) :
    block f a P = block f 0 P := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have h₁ := block_add_length f a 1 P
    have h₂ := block_add_length f a P 1
    simp only [block, sum_range_one, Nat.add_zero] at h₁ h₂
    change (∑ i ∈ range P, f (a+1+i)) = _
    rw [← ih]
    have hleft : (∑ i ∈ range (1+P), f (a+i)) = ∑ i ∈ range (P+1), f (a+i) := by
      rw [Nat.add_comm 1 P]
    have hper := hf a
    change f (a + P) = f a at hper
    rw [h₁,h₂,hper] at hleft
    change _ = ∑ i ∈ range P, f (a+i)
    linarith

lemma block_multiple_period {f : ℕ → ℝ} {P : ℕ} (hf : Function.Periodic f P) (a q : ℕ) :
    block f a (q*P) = q * block f 0 P := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, block_add_length, ih, block_one_period hf (a + q * P)]
    push_cast
    ring

/-- Whole lower and upper counts even for a cut which is shorter than the period. -/
lemma block_bounds {f : ℕ → ℝ} {P : ℕ} (hP : 0<P) (hper : Function.Periodic f P)
    (hf : ∀ i, 0 ≤ f i) (a ℓ : ℕ) :
    (ℓ/P : ℕ) * block f 0 P ≤ block f a ℓ ∧
    block f a ℓ ≤ ((ℓ/P : ℕ)+1:ℝ) * block f 0 P := by
  have hlo : ℓ/P*P ≤ ℓ := Nat.div_mul_le_self ..
  have hhi : ℓ ≤ (ℓ/P + 1)*P := by
    have h₁ := Nat.div_add_mod ℓ P
    have h₂ := Nat.mod_lt ℓ hP
    rw [Nat.mul_comm P] at h₁; rw [Nat.add_mul, Nat.one_mul]; omega
  constructor
  · simpa only [block_multiple_period hper] using block_mono_length hf a hlo
  · simpa only [block_multiple_period hper, Nat.cast_add, Nat.cast_one] using block_mono_length hf a hhi

/-- The discrepancy from the real period mean is at most one complete block. -/
lemma block_mean_error {f : ℕ → ℝ} {P : ℕ} (hP : 0<P) (hper : Function.Periodic f P)
    (hf : ∀ i, 0 ≤ f i) (a ℓ : ℕ) :
    |block f a ℓ - (ℓ:ℝ) * (block f 0 P / P)| ≤ block f 0 P := by
  have hpR : (0:ℝ) < P := by exact_mod_cast hP
  have hnn := block_nonneg hf 0 P
  rcases block_bounds hP hper hf a ℓ with ⟨hlo,hhi⟩
  have hδl : (ℓ/P:ℕ) * (P:ℝ) ≤ ℓ := by exact_mod_cast (Nat.div_mul_le_self ℓ P)
  have hδu : (ℓ:ℝ) ≤ ((ℓ/P:ℕ)+1:ℝ) * P := by
    have h₁ := Nat.div_add_mod ℓ P
    have h₂ := Nat.mod_lt ℓ hP
    have hh : ℓ ≤ (ℓ/P+1)*P := by
      rw [Nat.mul_comm P] at h₁; rw [Nat.add_mul, Nat.one_mul]; omega
    exact_mod_cast hh
  rw [abs_le]; constructor
  · have hh : (ℓ:ℝ)/P ≤ ((ℓ/P:ℕ)+1:ℝ) := (div_le_iff₀ hpR).2 hδu
    have hh' := mul_le_mul_of_nonneg_right hh hnn
    rw [div_mul_eq_mul_div, mul_div_assoc] at hh'
    linarith
  · have hh : ((ℓ/P:ℕ):ℝ) ≤ (ℓ:ℝ)/P := (le_div_iff₀ hpR).2 hδl
    have hh' := mul_le_mul_of_nonneg_right hh hnn
    rw [div_mul_eq_mul_div, mul_div_assoc] at hh'
    linarith

/-- If the single-period sum is `(1±ρ) * P * μ`, replace local counts by
`length * μ` up to the relative error and the missing end block. -/
lemma block_approx_error {f : ℕ → ℝ} {P : ℕ} {μ ρ : ℝ} (hP : 0<P)
    (hper : Function.Periodic f P) (hf : ∀ i, 0 ≤ f i)
    (hflat : |block f 0 P - P*μ| ≤ ρ*(P*μ)) (a ℓ : ℕ) :
    |block f a ℓ - ℓ*μ| ≤ ρ*(ℓ*μ) + (1+ρ)*(P*μ) := by
  have hpR : (0:ℝ) < P := by exact_mod_cast hP
  have hμ : |block f 0 P / P - μ| ≤ ρ*μ := by
    rw [div_sub' (ne_of_gt hpR), abs_div, abs_of_pos hpR, div_le_iff₀ hpR]
    simpa only [mul_comm μ, mul_assoc] using hflat
  have h' := mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg (α:=ℝ) ℓ)
  have hb := block_mean_error hP hper hf a ℓ
  have ht := abs_sub_le (block f a ℓ) ((ℓ:ℝ)*(block f 0 P/P)) ((ℓ:ℝ)*μ)
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) ℓ)] at ht
  have hflat' := (abs_le.mp hflat).2
  linarith

/-- Allows a varying nonnegative weight within the bin. `W` is its reference
value and `η` is the within-bin relative oscillation. -/
lemma block_weighted_error {f w : ℕ → ℝ} {P : ℕ} {μ ρ W η : ℝ}
    (hP : 0 < P) (hper : Function.Periodic f P) (hf : ∀ i, 0 ≤ f i)
    (hW : 0 ≤ W) (hη : 0 ≤ η) (hflat : |block f 0 P - P*μ| ≤ ρ*(P*μ))
    (a ℓ : ℕ) (hw : ∀ i ∈ Ico a (a+ℓ), |w i-W| ≤ η*W) :
    |block (fun i ↦ w i * f i) a ℓ - W*(ℓ*μ)| ≤
      W*((η+ρ+η*ρ)*(ℓ*μ)+(1+η)*(1+ρ)*(P*μ)) := by
  have hb := block_approx_error hP hper hf hflat a ℓ
  have h₁ : |block (fun i ↦ w i*f i) a ℓ - W*(block f a ℓ)| ≤ η*W*(block f a ℓ) := by
    unfold block
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum; intro i hi
    rw [← sub_mul, abs_mul, abs_of_nonneg (hf _)]
    exact mul_le_mul_of_nonneg_right (hw _ (mem_Ico.mpr ⟨by omega, by simp at hi; omega⟩)) (hf _)
  have h₂ := mul_le_mul_of_nonneg_left hb hW
  have ht := abs_sub_le (block (fun i ↦ w i * f i) a ℓ) (W*block f a ℓ) (W*(ℓ*μ))
  rw [← mul_sub, abs_mul, abs_of_nonneg hW] at ht
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (mul_nonneg hη hW)
  linarith

/-- Slice of a possibly asymmetric convolution on `ZMod P`. -/
def slice {P : ℕ} (f g : ZMod P → ℝ) (n a : ℕ) : ℝ := f (a:ZMod P) * g ((n:ZMod P)-a)

lemma slice_periodic {P : ℕ} (f g : ZMod P → ℝ) (n : ℕ) : Function.Periodic (slice f g n) P := by
  intro a
  simp [slice, Nat.cast_add]

lemma slice_of_le {P : ℕ} (f g : ZMod P → ℝ) {a n : ℕ} (h : a ≤ n) :
    slice f g n a = f (a:ZMod P) * g ((n-a:ℕ):ZMod P) := by
  simp [slice, Nat.cast_sub h]

/-- In an interval lying before `n+1`, the ordinary natural convolution slice
agrees with the periodic one. -/
lemma block_natSlice_eq {P : ℕ} (f g : ZMod P → ℝ) {a ℓ n : ℕ} (h : a+ℓ ≤ n+1) :
    block (fun x ↦ f (x:ZMod P)*g ((n-x:ℕ):ZMod P)) a ℓ = block (slice f g n) a ℓ := by
  apply sum_congr rfl; intro i hi; exact (slice_of_le f g (by simp at hi; omega)).symm

lemma sum_range_zmod {M : Type*} [AddCommMonoid M] {P : ℕ} [NeZero P] (f : ZMod P → M) :
    ∑ j ∈ range P, f (j:ZMod P) = ∑ r : ZMod P, f r := by
  refine sum_bij' (fun j _ ↦ (j:ZMod P)) (fun r _ ↦ r.val) (by simp)
    (fun r _ ↦ mem_range.mpr r.val_lt) (fun j hj ↦ ?_) (fun r _ ↦ r.natCast_zmod_val) (by simp)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hj)]

lemma block_slice_zmod {P : ℕ} [NeZero P] (f g : ZMod P → ℝ) (n : ℕ) :
    block (slice f g n) 0 P = ∑ r : ZMod P, f r * g ((n:ZMod P) - r) := by
  simpa only [block,slice,Nat.zero_add] using sum_range_zmod (fun r:ZMod P ↦ f r*g ((n:ZMod P)-r))

/-- Direct modular-to-interval weighted convolution transfer. -/
lemma weighted_slice_error {P : ℕ} [NeZero P] {f g : ZMod P → ℝ} {w : ℕ → ℝ} {μ ρ W η : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hW : 0 ≤ W) (hη : 0 ≤ η)
    {a ℓ n : ℕ} (hend : a+ℓ ≤ n+1)
    (hflat : |∑ r : ZMod P, f r*g ((n:ZMod P)-r) - P*μ| ≤ ρ*(P*μ))
    (hw : ∀ i ∈ Ico a (a+ℓ), |w i - W| ≤ η*W) :
    |(∑ x ∈ Ico a (a+ℓ), w x*f (x:ZMod P)*g ((n-x:ℕ):ZMod P)) - W*(ℓ*μ)| ≤
      W*((η+ρ+η*ρ)*(ℓ*μ)+(1+η)*(1+ρ)*(P*μ)) := by
  have h := block_weighted_error (NeZero.pos P) (slice_periodic f g n)
    (fun i ↦ mul_nonneg (hf _) (hg _)) hW hη ((block_slice_zmod f g n).symm ▸ hflat) a ℓ hw
  rw [block_eq_Ico] at h
  convert h using 4
  rename_i x hx
  rw [mem_Ico] at hx
  rw [slice_of_le f g (by omega : x ≤ n),mul_assoc]

end Erdos66.PeriodicTransfer
