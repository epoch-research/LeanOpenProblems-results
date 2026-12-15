import Submission.SieveData
import Submission.PrimeMass
/-! Extract primes giving distinct forbidden classes at short translates. -/
noncomputable section
namespace Moat.Sieve
open Finset Filter
open scoped BigOperators

set_option autoImplicit false

private lemma eventually_small_diameter (K : ℕ) :
    ∀ᶠ b : ℕ in atTop, 2 * (K*b)^2 < 2^b := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 2 (by norm_num : (1:ℝ) < 2)
  have h' := h.const_mul_left (2 * (K:ℝ)^2)
  filter_upwards [h'.eventuallyLT_norm_of_eventually_pos
    (Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (by positivity)]; positivity)] with b hb
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hb
  rw [mul_pow, ← mul_assoc]
  exact_mod_cast hb

/-- The primes annihilating the direction cost at most one unit of reciprocal mass. -/
private lemma discarded_mass {b : ℕ} {v : GaussianInt} (hv : v ≠ 0) (hn : nn v ≤ 2^(2^b))
    {I : Finset SP} (hlo : ∀ i ∈ I, 2^b ≤ i.p) (hz : ∀ i ∈ I, red i v = 0) :
    ∑ i ∈ I, (i.p : ℝ)⁻¹ ≤ 1 := by
  have hc : I.card ≤ 2^b := by
    apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
    calc
      2 ^ I.card = ∏ _i ∈ I, (2 : ℕ) := (prod_const _).symm
      _ ≤ ∏ i ∈ I, i.p := prod_le_prod' fun i _ ↦ i.prime.two_le
      _ ≤ nn v := Nat.le_of_dvd (nn_pos.mpr hv) (prod_dvd_nn I hz)
      _ ≤ 2^(2^b) := hn
  refine (sum_le_card_nsmul I (fun i ↦ (i.p : ℝ)⁻¹) ((2 : ℝ)^b)⁻¹
    (fun i hi ↦ inv_anti₀ (by positivity) (by exact_mod_cast hlo i hi))).trans ?_
  rw [nsmul_eq_mul, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ (by exact_mod_cast hc) (by positivity)

private lemma forbidden_card {b K : ℕ} {y : ℕ → GaussianInt} (hy : Walk K b y)
    (hb : 2 * (K*b)^2 < 2^b) {i : SP} (hi : 2^b ≤ i.p) {v : GaussianInt} (hv : red i v ≠ 0) :
    ((range b).image fun s ↦ -red i (y s) / red i v).card = b := by
  refine (card_image_of_injOn ?_).trans (card_range b)
  intro s hs t ht he
  have heq : red i (y s) = red i (y t) := neg_inj.mp ((div_left_inj' hv).mp he)
  apply hy.inj (mem_range.mp hs) (mem_range.mp ht)
  by_contra hne
  have hd : i.p ∣ nn (y s - y t) := dvd_nn i (by rw [map_sub, heq, sub_self])
  have hle := Nat.le_of_dvd (nn_pos.mpr (sub_ne_zero.mpr hne)) hd
  exact (hb.trans_le hi).not_ge (hle.trans (hy.diam (mem_range.mp hs) (mem_range.mp ht)).nn)

theorem reserve (D K : ℕ) : ∃ C : ℕ, ∀ᶠ b : ℕ in atTop,
    ∀ v : GaussianInt, v ≠ 0 → nn v ≤ 2^(2^b) →
    ∀ y : ℕ → GaussianInt, Walk K b y →
    ∃ (I : Finset SP) (A : Lists), (∀ i ∈ I, i.p < 2^(C*b)) ∧
      3*((D:ℝ)*b) ≤ ∑ i ∈ I, rate A i ∧
      ∀ m : ℕ, Avoid (2^(C*b)) b (fun s ↦ y s + m • v) → ∀ i ∈ I, (m : F i) ∉ A i := by
  obtain ⟨C, hC⟩ := prime_mass (3*D+1)
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_small_diameter K] with b h hb
  obtain ⟨I, hI, hsum⟩ := h
  intro v hv hn y hy
  let J := I.filter fun i ↦ red i v ≠ 0
  let A : Lists := fun i ↦ (range b).image fun s ↦ -red i (y s) / red i v
  have hJ (i : SP) (hi : i ∈ J) : i ∈ I ∧ red i v ≠ 0 := mem_filter.mp hi
  refine ⟨J, A, fun i hi ↦ (hI i (hJ i hi).1).2, ?_, ?_⟩
  · have hloss : (∑ i ∈ I with red i v = 0, (i.p : ℝ)⁻¹) ≤ 1 :=
      discarded_mass hv hn (fun i hi ↦ (hI i (mem_filter.mp hi).1).1)
        (fun i hi ↦ (mem_filter.mp hi).2)
    have hsplit : (∑ i ∈ I with red i v = 0, (i.p : ℝ)⁻¹) + (∑ i ∈ J, (i.p : ℝ)⁻¹) =
        ∑ i ∈ I, (i.p : ℝ)⁻¹ := sum_filter_add_sum_filter_not I (fun i ↦ red i v = 0) _
    have hmass : 3*(D:ℝ) ≤ ∑ i ∈ J, (i.p : ℝ)⁻¹ := by
      push_cast at hsum
      linarith only [hsum, hsplit, hloss]
    calc
      _ = (b:ℝ) * (3*D) := by ring
      _ ≤ (b:ℝ) * ∑ i ∈ J, (i.p : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi ↦ ?_
        have hc : (A i).card = b := forbidden_card hy hb (hI i (hJ i hi).1).1 (hJ i hi).2
        rw [rate, hc, div_eq_mul_inv]
  · intro m hm i hi hm'
    obtain ⟨s, hs, he⟩ := mem_image.mp hm'
    apply hm i (hI i (hJ i hi).1).2.le s (mem_range.mp hs)
    rw [map_add, map_nsmul, nsmul_eq_mul, ← (div_eq_iff (hJ i hi).2).mp he, add_neg_cancel]

end Moat.Sieve
