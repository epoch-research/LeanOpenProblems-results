import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Submission.PhysicalSpaceCS
import Submission.ZModEmbed

/-!
# Fourier-Free Kelley–Meka Step 1 on `ZMod p`

Combining `ZModAPFree 3 A` (`Submission.ZModEmbed`) with the physical-space convolution
Cauchy–Schwarz inequality `conv_pow_sq_le_corr_pow_mul` (`Submission.PhysicalSpaceCS`), this
module proves unconditionally and with zero Fourier analysis that every non-empty 3-AP-free subset
`A ⊆ ZMod p` (`p > 2` prime) has large `(2 * m)`-th centered autocorrelation moment:
$$\sum_{s \in \mathbb{Z}/p\mathbb{Z}} \mathrm{ucorr}(\mu_A - 1)(s)^{2m}
  \ge |A| \cdot \left(p - \frac{p^2}{|A|^2}\right)^{2m}.$$
In normalized expectation, this eliminates `Subcase 2` completely for `k = 3`:
$\|P_1(\mu_A) - 1\|_{L^{2m}(\mathbb{Z}/p\mathbb{Z})} \ge \alpha^{1/(2m)} (1 - (\alpha^2 p)^{-1})$.
-/

namespace Erdos3

section ThreeAPPhysical

/-- Normalized indicator `μ_A(x) = (p / |A|) · 1_A(x)` on `ZMod p`. -/
noncomputable def normInd {p : ℕ} (A : Finset (ZMod p)) (x : ZMod p) : ℝ :=
  if x ∈ A then (p : ℝ) / (A.card : ℝ) else 0

/-- Balanced indicator `(μ_A - 1)(x)` on `ZMod p`. -/
noncomputable def balInd {p : ℕ} (A : Finset (ZMod p)) (x : ZMod p) : ℝ :=
  normInd A x - 1

theorem sum_normInd_eq {p : ℕ} [NeZero p] {A : Finset (ZMod p)} (hA : A.Nonempty) :
    ∑ x : ZMod p, normInd A x = (p : ℝ) := by
  classical
  unfold normInd
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hcard_ne : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  exact mul_div_cancel₀ (p : ℝ) hcard_ne

theorem sum_balInd_eq_zero {p : ℕ} [NeZero p] {A : Finset (ZMod p)} (hA : A.Nonempty) :
    ∑ x : ZMod p, balInd A x = 0 := by
  unfold balInd
  rw [Finset.sum_sub_distrib, sum_normInd_eq hA]
  simp [Finset.sum_const, ZMod.card]

theorem uconv_balInd_eq {p : ℕ} [NeZero p] {A : Finset (ZMod p)} (hA : A.Nonempty) (z : ZMod p) :
    uconv (balInd A) (balInd A) z = uconv (normInd A) (normInd A) z - (p : ℝ) := by
  unfold uconv balInd
  have hexp : ∀ x : ZMod p,
      (normInd A x - 1) * (normInd A (z - x) - 1) =
        normInd A x * normInd A (z - x) - normInd A x - normInd A (z - x) + 1 := by
    intro x; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hshift : ∑ x : ZMod p, normInd A (z - x) = (p : ℝ) := by
    rw [← sum_normInd_eq hA]
    exact Fintype.sum_equiv (Equiv.subLeft z) _ _ fun _ ↦ rfl
  have hconst : ∑ _ : ZMod p, (1 : ℝ) = (p : ℝ) := by
    simp [Finset.sum_const, ZMod.card]
  rw [sum_normInd_eq hA, hshift, hconst]
  ring

/-- If `A ⊆ ZMod p` has no non-trivial 3-AP and `a ∈ A`, the only `x ∈ A` with `2 * a - x ∈ A`
is the trivial diagonal `x = a`. -/
theorem eq_of_mem_of_two_mul_sub_mem {p : ℕ} {A : Finset (ZMod p)}
    (hfree : ZModAPFree 3 A) {a x : ZMod p} (ha : a ∈ A) (hx : x ∈ A) (h2 : 2 * a - x ∈ A) :
    x = a := by
  by_contra hne
  have hr : a - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  refine hfree ⟨x, a - x, hr, ?_⟩
  intro j hj
  rcases j with _ | _ | _ | j'
  · simpa using hx
  · have h1 : x + (1 : ZMod p) * (a - x) = a := by ring
    rwa [Nat.cast_one, h1]
  · have h2' : x + ((2 : ℕ) : ZMod p) * (a - x) = 2 * a - x := by
      push_cast
      ring
    rwa [h2']
  · omega

theorem uconv_normInd_two_mul {p : ℕ} [NeZero p] {A : Finset (ZMod p)}
    (hfree : ZModAPFree 3 A) {a : ZMod p} (ha : a ∈ A) :
    uconv (normInd A) (normInd A) (2 * a) = ((p : ℝ) / (A.card : ℝ)) ^ 2 := by
  classical
  unfold uconv
  rw [Finset.sum_eq_single a]
  · have h2a : 2 * a - a = a := by ring
    rw [h2a]
    unfold normInd
    rw [if_pos ha]
    ring
  · intro x _ hxa
    unfold normInd
    by_cases hx : x ∈ A
    · by_cases h2 : 2 * a - x ∈ A
      · exfalso
        exact hxa (eq_of_mem_of_two_mul_sub_mem hfree ha hx h2)
      · simp [hx, h2]
    · simp [hx]
  · intro ha_univ
    exfalso
    exact ha_univ (Finset.mem_univ a)

/-- **Fourier-Free Kelley–Meka Step 1 on `ZMod p`**:
For every prime `p > 2`, every non-empty `ZModAPFree 3 A` subset `A ⊆ ZMod p`, and every `m ≥ 1`,
the `(2 * m)`-th centered autocorrelation sum is bounded below by the missing-3-AP deficit on
`2 • A`. -/
theorem zmodAPFree_three_autocorr_moment_ge {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    {A : Finset (ZMod p)} (hA : A.Nonempty) (hfree : ZModAPFree 3 A)
    {m : ℕ} (hm : 1 ≤ m) :
    (A.card : ℝ) * ((p : ℝ) - ((p : ℝ) / (A.card : ℝ)) ^ 2) ^ (2 * m) ≤
      ∑ s : ZMod p, (ucorr (balInd A) s) ^ (2 * m) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hinj2 : Function.Injective (fun a : ZMod p ↦ (2 : ZMod p) * a) :=
    mul_right_injective₀ h2_ne
  let B : Finset (ZMod p) := A.image (fun a : ZMod p ↦ (2 : ZMod p) * a)
  have hB_card : B.card = A.card := Finset.card_image_of_injective A hinj2
  have hconv_lower :
      (A.card : ℝ) * ((p : ℝ) - ((p : ℝ) / (A.card : ℝ)) ^ 2) ^ (2 * m) ≤
        ∑ z : ZMod p, (uconv (balInd A) (balInd A) z) ^ (2 * m) := by
    have hsub_univ :
        ∑ z ∈ B, (uconv (balInd A) (balInd A) z) ^ (2 * m) ≤
          ∑ z : ZMod p, (uconv (balInd A) (balInd A) z) ^ (2 * m) :=
      Finset.sum_le_univ_sum_of_nonneg fun z ↦ Even.pow_nonneg (even_two_mul m) _
    refine le_trans ?_ hsub_univ
    have hB_val : ∀ z ∈ B,
        (uconv (balInd A) (balInd A) z) ^ (2 * m) =
          ((p : ℝ) - ((p : ℝ) / (A.card : ℝ)) ^ 2) ^ (2 * m) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
      rw [uconv_balInd_eq hA (2 * a), uconv_normInd_two_mul hfree ha]
      have hneg :
          (((p : ℝ) / (A.card : ℝ)) ^ 2 - (p : ℝ)) ^ (2 * m) =
            ((p : ℝ) - ((p : ℝ) / (A.card : ℝ)) ^ 2) ^ (2 * m) := by
        rw [pow_mul, pow_mul]
        congr 1
        ring
      exact hneg
    rw [Finset.sum_congr rfl hB_val, Finset.sum_const, nsmul_eq_mul, hB_card]
  have hk : 2 * m = (2 * m - 1) + 1 := by omega
  have hcs :
      (∑ z : ZMod p, (uconv (balInd A) (balInd A) z) ^ (2 * m)) ^ 2 ≤
        (∑ s : ZMod p, (ucorr (balInd A) s) ^ (2 * m)) ^ 2 := by
    rw [hk, sq (∑ s : ZMod p, (ucorr (balInd A) s) ^ (2 * m - 1 + 1))]
    exact conv_pow_sq_le_corr_pow_mul (balInd A) (balInd A) (2 * m - 1)
  have hcorr_nn : 0 ≤ ∑ s : ZMod p, (ucorr (balInd A) s) ^ (2 * m) :=
    Finset.sum_nonneg fun s _ ↦ Even.pow_nonneg (even_two_mul m) _
  have hconv_le_corr :
      ∑ z : ZMod p, (uconv (balInd A) (balInd A) z) ^ (2 * m) ≤
        ∑ s : ZMod p, (ucorr (balInd A) s) ^ (2 * m) := by
    nlinarith [sq_nonneg (∑ z : ZMod p, (uconv (balInd A) (balInd A) z) ^ (2 * m) -
      ∑ s : ZMod p, (ucorr (balInd A) s) ^ (2 * m)), hcorr_nn]
  exact le_trans hconv_lower hconv_le_corr

/-- **Fourier-Free Kelley–Meka Step 1 + Step 2 (Positive Autocorrelation Moment) on `ZMod p`**:
Combining `zmodAPFree_three_autocorr_moment_ge` with `sum_abs_ucorr_odd_pow_le_two_mul_pos` and the
elementary threshold inequality `c * y^(2m) ≤ c^(2m+1) + y^(2m+1)`, every non-empty 3-AP-free set
`A ⊆ ZMod p` (`p > 2` prime) has large **positive-part** `(2 * m + 1)`-th autocorrelation moment
for every threshold `c > 0`. -/
theorem zmodAPFree_three_pos_autocorr_moment_ge {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    {A : Finset (ZMod p)} (hA : A.Nonempty) (hfree : ZModAPFree 3 A)
    {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) :
    c * ((A.card : ℝ) * ((p : ℝ) - ((p : ℝ) / (A.card : ℝ)) ^ 2) ^ (2 * m) -
        (p : ℝ) * c ^ (2 * m)) ≤
      2 * ∑ s : ZMod p, (max (ucorr (balInd A) s) 0) ^ (2 * m + 1) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hpt : ∀ y : ℝ, 0 ≤ y → c * y ^ (2 * m) ≤ c ^ (2 * m + 1) + y ^ (2 * m + 1) := by
    intro y hy
    rcases le_or_gt y c with hyc | hcy
    · have h1 : c * y ^ (2 * m) ≤ c * c ^ (2 * m) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyc (2 * m)) hc
      have h2 : c * c ^ (2 * m) = c ^ (2 * m + 1) := by rw [pow_succ']
      have h3 : 0 ≤ y ^ (2 * m + 1) := pow_nonneg hy _
      linarith
    · have h1 : c * y ^ (2 * m) ≤ y * y ^ (2 * m) :=
        mul_le_mul_of_nonneg_right hcy.le (pow_nonneg hy _)
      have h2 : y * y ^ (2 * m) = y ^ (2 * m + 1) := by rw [pow_succ']
      have h3 : 0 ≤ c ^ (2 * m + 1) := pow_nonneg hc _
      linarith
  have hsum_pt :
      c * (∑ s : ZMod p, (ucorr (balInd A) s) ^ (2 * m)) - (p : ℝ) * c ^ (2 * m + 1) ≤
        ∑ s : ZMod p, |ucorr (balInd A) s| ^ (2 * m + 1) := by
    have habs_even : ∀ s : ZMod p,
        (ucorr (balInd A) s) ^ (2 * m) = |ucorr (balInd A) s| ^ (2 * m) :=
      fun s ↦ ((even_two_mul m).pow_abs (ucorr (balInd A) s)).symm
    simp_rw [habs_even]
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p))) fun s _ ↦
      hpt |ucorr (balInd A) s| (abs_nonneg _)
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hle
    have hcard : ∑ _ : ZMod p, c ^ (2 * m + 1) = (p : ℝ) * c ^ (2 * m + 1) := by
      simp [Finset.sum_const, ZMod.card, nsmul_eq_mul]
    linarith
  have hstep1 := mul_le_mul_of_nonneg_left
    (zmodAPFree_three_autocorr_moment_ge hp2 hA hfree hm) hc
  have hstep2 := sum_abs_ucorr_odd_pow_le_two_mul_pos (balInd A) m
  have hc_pow : c * ((p : ℝ) * c ^ (2 * m)) = (p : ℝ) * c ^ (2 * m + 1) := by
    rw [pow_succ']
    ring
  linarith

end ThreeAPPhysical

end Erdos3
