import FormalConjecturesUtil
import Submission.Dubins

/-!
# Fourier-Free Base-8 Carleson-Sidon Bilinear Theorem

This module proves balanced base-8 representation uniqueness and the finite-combinatorial
Fourier-free Carleson-Sidon bilinear inequality (`sidon_bilinear_bound`) over `ℚ` using
hierarchical Riesz-type shift energies along `8 ^ j` dyadic scales.
-/

namespace Erdos120Disproof

/- ## 1. Balanced Base-8 Uniqueness -/

private theorem two_mul_sum_pow_eight_lt (k : ℕ) :
    2 * ∑ r ∈ Finset.range k, (8 : ℤ) ^ r < (8 : ℤ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hpos : (0 : ℤ) < (8 : ℤ) ^ k := by positivity
    linarith

/-- **Balanced Base-8 Uniqueness:** Any two ternary digit functions `η₁, η₂ : ℕ → ℤ`
bounded by `1` in absolute value on a finite set `E : Finset ℕ` with the same base-8 sum
must agree pointwise on `E`. -/
theorem balanced_base8_unique (E : Finset ℕ) (η₁ η₂ : ℕ → ℤ)
    (hη : ∀ r ∈ E, |η₁ r| ≤ 1 ∧ |η₂ r| ≤ 1)
    (hsum : ∑ r ∈ E, η₁ r * (8 : ℤ) ^ r = ∑ r ∈ E, η₂ r * (8 : ℤ) ^ r) :
    ∀ r ∈ E, η₁ r = η₂ r := by
  by_contra hnot
  push Not at hnot
  set D := E.filter (fun r ↦ η₁ r ≠ η₂ r)
  have hD_ne : D.Nonempty := by
    rcases hnot with ⟨r₀, hr₀E, hr₀ne⟩
    exact ⟨r₀, Finset.mem_filter.mpr ⟨hr₀E, hr₀ne⟩⟩
  set k := D.max' hD_ne
  have hkD : k ∈ D := Finset.max'_mem D hD_ne
  have hkE : k ∈ E := (Finset.mem_filter.mp hkD).1
  have hkne : η₁ k ≠ η₂ k := (Finset.mem_filter.mp hkD).2
  have hdiff_zero : ∑ r ∈ E, (η₁ r - η₂ r) * (8 : ℤ) ^ r = 0 := by
    have : ∑ r ∈ E, (η₁ r - η₂ r) * (8 : ℤ) ^ r =
        ∑ r ∈ E, η₁ r * (8 : ℤ) ^ r - ∑ r ∈ E, η₂ r * (8 : ℤ) ^ r := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    linarith
  have hsplit := Finset.add_sum_erase E (fun r ↦ (η₁ r - η₂ r) * (8 : ℤ) ^ r) hkE
  rw [hdiff_zero] at hsplit
  have herase_eq :
      ∑ r ∈ E.erase k, (η₁ r - η₂ r) * (8 : ℤ) ^ r =
        ∑ r ∈ D.erase k, (η₁ r - η₂ r) * (8 : ℤ) ^ r := by
    symm
    refine Finset.sum_subset (Finset.erase_subset_erase k (Finset.filter_subset _ E)) ?_
    intro r hrE hrD
    have hr_ne_k : r ≠ k := (Finset.mem_erase.mp hrE).1
    have hr_in_E : r ∈ E := (Finset.mem_erase.mp hrE).2
    have heq : η₁ r = η₂ r := by
      by_contra hne
      exact hrD (Finset.mem_erase.mpr ⟨hr_ne_k, Finset.mem_filter.mpr ⟨hr_in_E, hne⟩⟩)
    simp [heq]
  have hsub_range : D.erase k ⊆ Finset.range k := by
    intro r hr
    have hr_ne : r ≠ k := (Finset.mem_erase.mp hr).1
    have hr_le : r ≤ k := Finset.le_max' D r (Finset.mem_erase.mp hr).2
    exact Finset.mem_range.mpr (by omega)
  have hlow : (8 : ℤ) ^ k ≤ |(η₁ k - η₂ k) * (8 : ℤ) ^ k| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (8 : ℤ) ^ k)]
    have habs_ge : (1 : ℤ) ≤ |η₁ k - η₂ k| := by
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    calc (8 : ℤ) ^ k = 1 * (8 : ℤ) ^ k := (one_mul _).symm
      _ ≤ |η₁ k - η₂ k| * (8 : ℤ) ^ k :=
          mul_le_mul_of_nonneg_right habs_ge (by positivity)
  have h_eq_neg : (η₁ k - η₂ k) * (8 : ℤ) ^ k =
      -(∑ r ∈ D.erase k, (η₁ r - η₂ r) * (8 : ℤ) ^ r) := by
    rw [herase_eq] at hsplit
    linarith
  have hup : |(η₁ k - η₂ k) * (8 : ℤ) ^ k| ≤ 2 * ∑ r ∈ Finset.range k, (8 : ℤ) ^ r := by
    rw [h_eq_neg, abs_neg]
    calc |∑ r ∈ D.erase k, (η₁ r - η₂ r) * (8 : ℤ) ^ r|
        ≤ ∑ r ∈ D.erase k, |(η₁ r - η₂ r) * (8 : ℤ) ^ r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ D.erase k, 2 * (8 : ℤ) ^ r := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hrE : r ∈ E := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).1
          obtain ⟨h1, h2⟩ := hη r hrE
          have h12 : |η₁ r - η₂ r| ≤ 2 := by
            have := abs_sub (η₁ r) (η₂ r)
            linarith
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (8 : ℤ) ^ r)]
          exact mul_le_mul_of_nonneg_right h12 (by positivity)
      _ ≤ ∑ r ∈ Finset.range k, 2 * (8 : ℤ) ^ r := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun r _ _ ↦ by positivity
      _ = 2 * ∑ r ∈ Finset.range k, (8 : ℤ) ^ r := by rw [← Finset.mul_sum]
  have hlt := two_mul_sum_pow_eight_lt k
  linarith

/-- Binary base-8 subset-sum uniqueness: subsets of `E` have distinct base-8 sums. -/
private theorem subset_sum_pow_eight_inj {E F₁ F₂ : Finset ℕ}
    (hF₁ : F₁ ⊆ E) (hF₂ : F₂ ⊆ E)
    (heq : ∑ r ∈ F₁, (8 : ℤ) ^ r = ∑ r ∈ F₂, (8 : ℤ) ^ r) :
    F₁ = F₂ := by
  set η₁ : ℕ → ℤ := fun r ↦ if r ∈ F₁ then 1 else 0
  set η₂ : ℕ → ℤ := fun r ↦ if r ∈ F₂ then 1 else 0
  have hsum₁ : ∑ r ∈ E, η₁ r * (8 : ℤ) ^ r = ∑ r ∈ F₁, (8 : ℤ) ^ r := by
    have hsub : ∑ r ∈ F₁, η₁ r * (8 : ℤ) ^ r = ∑ r ∈ E, η₁ r * (8 : ℤ) ^ r := by
      refine Finset.sum_subset hF₁ fun r _ hrnot ↦ ?_
      simp [η₁, hrnot]
    rw [← hsub]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp [η₁, hr]
  have hsum₂ : ∑ r ∈ E, η₂ r * (8 : ℤ) ^ r = ∑ r ∈ F₂, (8 : ℤ) ^ r := by
    have hsub : ∑ r ∈ F₂, η₂ r * (8 : ℤ) ^ r = ∑ r ∈ E, η₂ r * (8 : ℤ) ^ r := by
      refine Finset.sum_subset hF₂ fun r _ hrnot ↦ ?_
      simp [η₂, hrnot]
    rw [← hsub]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp [η₂, hr]
  have hpt := balanced_base8_unique E η₁ η₂
    (fun r _ ↦ by constructor <;> · simp only [η₁, η₂]; split_ifs <;> norm_num)
    (by linarith)
  ext r
  constructor
  · intro hr₁
    have h := hpt r (hF₁ hr₁)
    simp only [η₁, η₂, hr₁, ↓reduceIte] at h
    by_contra hr₂
    simp [hr₂] at h
  · intro hr₂
    have h := hpt r (hF₂ hr₂)
    simp only [η₁, η₂, hr₂, ↓reduceIte] at h
    by_contra hr₁
    simp [hr₁] at h

/- ## 2. Carleson-Sidon Bilinear Definitions & Helpers -/

/-- Total weight `R(y) = ∑_{m=0}^M ρ(m, y)`. -/
def sidonR (M : ℕ) (ρ : ℕ → ℕ → ℚ) (y : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (M + 1), ρ m y

/-- Block-averaged weight `μ(j, u, m)` on standard dyadic cube `dyadicCube M (8^j) 0 u`. -/
def sidonMu (M : ℕ) (ρ : ℕ → ℕ → ℚ) (j u : ℕ) (m : ℤ) : ℚ :=
  if 0 ≤ m ∧ m.toNat ≤ M then
    (∑ y ∈ dyadicCube M (8 ^ j) 0 u, ρ m.toNat y) / (2 ^ (M - 8 ^ j) : ℚ)
  else 0

/-- Scale-`8^j` correlation `c(j, d)` at lag `d : ℤ`. -/
def sidonCorr (M : ℕ) (ρ : ℕ → ℕ → ℚ) (j : ℕ) (d : ℤ) : ℚ :=
  ∑ u ∈ Finset.range (2 ^ (8 ^ j)),
    (2 ^ (M - 8 ^ j) : ℚ) *
      ∑ m ∈ Finset.Icc (0 : ℤ) (M : ℤ), sidonMu M ρ j u m * sidonMu M ρ j u (m + d)

private def shiftSum (F : Finset ℕ) : ℤ :=
  ∑ r ∈ F, (8 : ℤ) ^ r

private def smax (n : ℕ) : ℤ :=
  shiftSum (Finset.Icc 1 n)

private def ibig (M n : ℕ) : Finset ℤ :=
  Finset.Icc (-smax n) ((M : ℤ) + smax n)

private def bop (E : Finset ℕ) (v : ℤ → ℚ) (m : ℤ) : ℚ :=
  ∑ F ∈ E.powerset, v (m - shiftSum F)

private def energy (M n : ℕ) (ρ : ℕ → ℕ → ℚ) (j : ℕ) (E : Finset ℕ) : ℚ :=
  (1 / (2 ^ E.card : ℚ)) *
    ∑ u ∈ Finset.range (2 ^ (8 ^ j)),
      (2 ^ (M - 8 ^ j) : ℚ) *
        ∑ m ∈ ibig M n, (bop E (sidonMu M ρ j u) m) ^ 2

private theorem shiftSum_nonneg (F : Finset ℕ) : 0 ≤ shiftSum F :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private theorem shiftSum_le_smax {n : ℕ} {F : Finset ℕ} (hF : F ⊆ Finset.Icc 1 n) :
    shiftSum F ≤ smax n :=
  Finset.sum_le_sum_of_subset_of_nonneg hF fun _ _ _ ↦ by positivity

private theorem sidonMu_nonneg {M : ℕ} {ρ : ℕ → ℕ → ℚ}
    (hρ : ∀ m ≤ M, ∀ y < 2 ^ M, 0 ≤ ρ m y) (j u : ℕ) (m : ℤ) :
    0 ≤ sidonMu M ρ j u m := by
  unfold sidonMu
  split_ifs with h
  · refine div_nonneg ?_ (by positivity)
    exact Finset.sum_nonneg fun y hy ↦ hρ m.toNat h.2 y (mem_dyadicCube_lt hy)
  · rfl

private theorem sidonMu_eq_zero_of_not_mem_Icc {M : ℕ} (ρ : ℕ → ℕ → ℚ) (j u : ℕ) {m : ℤ}
    (hm : m ∉ Finset.Icc (0 : ℤ) (M : ℤ)) :
    sidonMu M ρ j u m = 0 := by
  unfold sidonMu
  rw [Finset.mem_Icc] at hm
  have hnot : ¬ (0 ≤ m ∧ m.toNat ≤ M) := by omega
  exact if_neg hnot

private theorem sidonCorr_nonneg {M : ℕ} {ρ : ℕ → ℕ → ℚ}
    (hρ : ∀ m ≤ M, ∀ y < 2 ^ M, 0 ≤ ρ m y) (j : ℕ) (d : ℤ) :
    0 ≤ sidonCorr M ρ j d := by
  unfold sidonCorr
  refine Finset.sum_nonneg fun u _ ↦ mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun m _ ↦
    mul_nonneg (sidonMu_nonneg hρ j u m) (sidonMu_nonneg hρ j u (m + d))

/-- Elementary Cauchy-Schwarz on a finite set: `(∑ i ∈ s, f i)^2 ≤ |s| * ∑ i ∈ s, (f i)^2`. -/
private theorem sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℚ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℚ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℚ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i : α, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℚ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i
      have : ∀ j : α, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 :=
        fun j ↦ by ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    have hmid : ∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
      calc ∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j
          = ∑ x ∈ s, f x * (2 * ∑ j ∈ s, f j) := Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (∑ x ∈ s, f x) * (2 * ∑ j ∈ s, f j) := (Finset.sum_mul _ _ _).symm
        _ = 2 * (∑ i ∈ s, f i) ^ 2 := by ring
    rw [hmid]
    ring
  linarith

/-- Translation identity on `ibig M n` for compactly supported block averages. -/
private theorem sum_ibig_mul_shift (M n j u : ℕ) (ρ : ℕ → ℕ → ℚ) {s₁ s₂ : ℤ}
    (hs₁_lo : 0 ≤ s₁) (hs₁_hi : s₁ ≤ smax n) :
    ∑ m ∈ ibig M n, sidonMu M ρ j u (m - s₁) * sidonMu M ρ j u (m - s₂) =
      ∑ k ∈ Finset.Icc (0 : ℤ) (M : ℤ),
        sidonMu M ρ j u k * sidonMu M ρ j u (k + (s₁ - s₂)) := by
  have hsmax_nn : 0 ≤ smax n := shiftSum_nonneg _
  set supp := (Finset.Icc (0 : ℤ) (M : ℤ)).image (fun k ↦ k + s₁)
  have hsupp_sub : supp ⊆ ibig M n := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    unfold ibig
    rw [Finset.mem_Icc]
    omega
  have hred : ∑ m ∈ ibig M n, sidonMu M ρ j u (m - s₁) * sidonMu M ρ j u (m - s₂) =
      ∑ m ∈ supp, sidonMu M ρ j u (m - s₁) * sidonMu M ρ j u (m - s₂) := by
    symm
    refine Finset.sum_subset hsupp_sub fun m _ hmnot ↦ ?_
    have hk_not : m - s₁ ∉ Finset.Icc (0 : ℤ) (M : ℤ) := by
      intro hk_in
      exact hmnot (Finset.mem_image.mpr ⟨m - s₁, hk_in, by omega⟩)
    rw [sidonMu_eq_zero_of_not_mem_Icc ρ j u hk_not, zero_mul]
  rw [hred, Finset.sum_image (fun k₁ _ k₂ _ heq ↦ by omega)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : k + s₁ - s₁ = k := by omega
  have h2 : k + s₁ - s₂ = k + (s₁ - s₂) := by omega
  rw [h1, h2]

/-- Symmetry of `sidonCorr` for bounded nonnegative shifts. -/
private theorem sidonCorr_sub_comm (M n j : ℕ) (ρ : ℕ → ℕ → ℚ) {s₁ s₂ : ℤ}
    (hs₁_lo : 0 ≤ s₁) (hs₁_hi : s₁ ≤ smax n)
    (hs₂_lo : 0 ≤ s₂) (hs₂_hi : s₂ ≤ smax n) :
    sidonCorr M ρ j (s₁ - s₂) = sidonCorr M ρ j (s₂ - s₁) := by
  unfold sidonCorr
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  rw [← sum_ibig_mul_shift M n j u ρ hs₁_lo hs₁_hi,
    ← sum_ibig_mul_shift M n j u ρ hs₂_lo hs₂_hi]
  refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- Exact pair expansion of `energy M n ρ j E` in terms of `sidonCorr`. -/
private theorem energy_eq_pair_sum (M n j : ℕ) (ρ : ℕ → ℕ → ℚ) {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc 1 n) :
    energy M n ρ j E =
      (1 / (2 ^ E.card : ℚ)) *
        ∑ F₁ ∈ E.powerset, ∑ F₂ ∈ E.powerset,
          sidonCorr M ρ j (shiftSum F₁ - shiftSum F₂) := by
  unfold energy
  congr 1
  have hsq : ∀ (u : ℕ) (m : ℤ),
      (bop E (sidonMu M ρ j u) m) ^ 2 =
        ∑ F₁ ∈ E.powerset, ∑ F₂ ∈ E.powerset,
          sidonMu M ρ j u (m - shiftSum F₁) * sidonMu M ρ j u (m - shiftSum F₂) := by
    intro u m
    unfold bop
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  have hswap1 : ∀ u : ℕ,
      (2 ^ (M - 8 ^ j) : ℚ) *
        ∑ m ∈ ibig M n, ∑ F₁ ∈ E.powerset, ∑ F₂ ∈ E.powerset,
          sidonMu M ρ j u (m - shiftSum F₁) * sidonMu M ρ j u (m - shiftSum F₂) =
        ∑ F₁ ∈ E.powerset, ∑ F₂ ∈ E.powerset,
          (2 ^ (M - 8 ^ j) : ℚ) *
            ∑ m ∈ ibig M n,
              sidonMu M ρ j u (m - shiftSum F₁) * sidonMu M ρ j u (m - shiftSum F₂) := by
    intro u
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := ibig M n)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun F₁ _ ↦ ?_
    rw [Finset.mul_sum]
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F₁ hF₁ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F₂ _ ↦ ?_
  have hF₁_sub : F₁ ⊆ Finset.Icc 1 n := le_trans (Finset.mem_powerset.mp hF₁) hE
  unfold sidonCorr
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  exact sum_ibig_mul_shift M n j u ρ (shiftSum_nonneg F₁) (shiftSum_le_smax hF₁_sub)

/- ## 3. Energy Monotonicity, Difference Lower Bound, and Top-Scale Carleson Bound -/

/-- Step (a): Monotonicity `energy M n ρ j E ≤ energy M n ρ (j + 1) E` across dyadic refinements. -/
private theorem energy_mono {M n j : ℕ} (hj : j + 1 ≤ n) (hM : 8 ^ n ≤ M)
    (ρ : ℕ → ℕ → ℚ) (E : Finset ℕ) :
    energy M n ρ j E ≤ energy M n ρ (j + 1) E := by
  unfold energy
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h8j_le : 8 ^ j ≤ 8 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h8j1_le : 8 ^ (j + 1) ≤ M :=
    le_trans (Nat.pow_le_pow_right (by omega) hj) hM
  set dj := 8 ^ (j + 1) - 8 ^ j
  set Nj := 2 ^ dj
  have hNj_pos : (0 : ℚ) < (Nj : ℚ) := by positivity
  set children : ℕ → Finset ℕ := fun u ↦ Finset.Ico (u * Nj) ((u + 1) * Nj)
  have hchildren_card : ∀ u : ℕ, (children u).card = Nj := by
    intro u
    simp only [children, Nat.card_Ico]
    have : (u + 1) * Nj = u * Nj + Nj := by ring
    rw [this, Nat.add_sub_cancel_left]
  have hpow_split : (2 ^ (M - 8 ^ j) : ℚ) = (Nj : ℚ) * (2 ^ (M - 8 ^ (j + 1)) : ℚ) := by
    have : M - 8 ^ j = dj + (M - 8 ^ (j + 1)) := by omega
    rw [this, pow_add]
    dsimp only [Nj]
    push_cast
    rfl
  have hmu_avg : ∀ (u : ℕ) (m : ℤ), u < 2 ^ (8 ^ j) →
      sidonMu M ρ j u m = (1 / (Nj : ℚ)) * ∑ u' ∈ children u, sidonMu M ρ (j + 1) u' m := by
    intro u m hu
    unfold sidonMu
    split_ifs with hm
    · have hcubes := dyadicCube_eq_biUnion_subcubes h8j_le h8j1_le 0 u
      have hdisj : (children u : Set ℕ).PairwiseDisjoint (dyadicCube M (8 ^ (j + 1)) 0) := by
        intro u₁ hu₁ u₂ hu₂ hne
        have hu₁_lt : u₁ < 2 ^ (8 ^ (j + 1)) := by
          have := (Finset.mem_Ico.mp hu₁).2
          have hpow2 : 2 ^ (8 ^ j) * Nj = 2 ^ (8 ^ (j + 1)) := by
            show 2 ^ (8 ^ j) * 2 ^ (8 ^ (j + 1) - 8 ^ j) = 2 ^ (8 ^ (j + 1))
            rw [← pow_add, Nat.add_sub_of_le h8j_le]
          calc u₁ < (u + 1) * Nj := this
            _ ≤ 2 ^ (8 ^ j) * Nj := Nat.mul_le_mul_right _ (by omega)
            _ = 2 ^ (8 ^ (j + 1)) := hpow2
        have hu₂_lt : u₂ < 2 ^ (8 ^ (j + 1)) := by
          have := (Finset.mem_Ico.mp hu₂).2
          have hpow2 : 2 ^ (8 ^ j) * Nj = 2 ^ (8 ^ (j + 1)) := by
            show 2 ^ (8 ^ j) * 2 ^ (8 ^ (j + 1) - 8 ^ j) = 2 ^ (8 ^ (j + 1))
            rw [← pow_add, Nat.add_sub_of_le h8j_le]
          calc u₂ < (u + 1) * Nj := this
            _ ≤ 2 ^ (8 ^ j) * Nj := Nat.mul_le_mul_right _ (by omega)
            _ = 2 ^ (8 ^ (j + 1)) := hpow2
        exact disjoint_dyadicCube h8j1_le 0 hu₁_lt hu₂_lt hne
      have hsum_y : ∑ y ∈ dyadicCube M (8 ^ j) 0 u, ρ m.toNat y =
          ∑ u' ∈ children u, ∑ y ∈ dyadicCube M (8 ^ (j + 1)) 0 u', ρ m.toNat y := by
        rw [hcubes]
        exact Finset.sum_biUnion hdisj
      rw [hsum_y, hpow_split, ← Finset.sum_div]
      have hne1 : (Nj : ℚ) ≠ 0 := by positivity
      have hne2 : (2 ^ (M - 8 ^ (j + 1)) : ℚ) ≠ 0 := by positivity
      field_simp
    · simp
  have hbop_avg : ∀ (u : ℕ) (m : ℤ), u < 2 ^ (8 ^ j) →
      bop E (sidonMu M ρ j u) m =
        (1 / (Nj : ℚ)) * ∑ u' ∈ children u, bop E (sidonMu M ρ (j + 1) u') m := by
    intro u m hu
    unfold bop
    simp_rw [hmu_avg u _ hu]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hu_le : ∀ u ∈ Finset.range (2 ^ (8 ^ j)),
      (2 ^ (M - 8 ^ j) : ℚ) * ∑ m ∈ ibig M n, (bop E (sidonMu M ρ j u) m) ^ 2 ≤
        ∑ u' ∈ children u,
          (2 ^ (M - 8 ^ (j + 1)) : ℚ) *
            ∑ m ∈ ibig M n, (bop E (sidonMu M ρ (j + 1) u') m) ^ 2 := by
    intro u hu
    have hu_lt : u < 2 ^ (8 ^ j) := Finset.mem_range.mp hu
    have hm_le : ∀ m ∈ ibig M n,
        (2 ^ (M - 8 ^ j) : ℚ) * (bop E (sidonMu M ρ j u) m) ^ 2 ≤
          (2 ^ (M - 8 ^ (j + 1)) : ℚ) *
            ∑ u' ∈ children u, (bop E (sidonMu M ρ (j + 1) u') m) ^ 2 := by
      intro m _
      rw [hbop_avg u m hu_lt, mul_pow, hpow_split]
      have hcs := sq_sum_le_card_mul_sum_sq (children u)
        (fun u' ↦ bop E (sidonMu M ρ (j + 1) u') m)
      rw [hchildren_card u] at hcs
      have hne : (Nj : ℚ) ≠ 0 := by positivity
      have hcoeff : (Nj : ℚ) * (2 ^ (M - 8 ^ (j + 1)) : ℚ) * ((1 / (Nj : ℚ)) ^ 2 *
          (∑ u' ∈ children u, bop E (sidonMu M ρ (j + 1) u') m) ^ 2) ≤
        (Nj : ℚ) * (2 ^ (M - 8 ^ (j + 1)) : ℚ) * ((1 / (Nj : ℚ)) ^ 2 *
          ((Nj : ℚ) * ∑ u' ∈ children u, (bop E (sidonMu M ρ (j + 1) u') m) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hcs (by positivity)
      have hsimp : (Nj : ℚ) * (2 ^ (M - 8 ^ (j + 1)) : ℚ) * ((1 / (Nj : ℚ)) ^ 2 *
          ((Nj : ℚ) * ∑ u' ∈ children u, (bop E (sidonMu M ρ (j + 1) u') m) ^ 2)) =
        (2 ^ (M - 8 ^ (j + 1)) : ℚ) *
          ∑ u' ∈ children u, (bop E (sidonMu M ρ (j + 1) u') m) ^ 2 := by
        field_simp
      linarith
    calc (2 ^ (M - 8 ^ j) : ℚ) * ∑ m ∈ ibig M n, (bop E (sidonMu M ρ j u) m) ^ 2
        = ∑ m ∈ ibig M n, (2 ^ (M - 8 ^ j) : ℚ) * (bop E (sidonMu M ρ j u) m) ^ 2 :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ m ∈ ibig M n, (2 ^ (M - 8 ^ (j + 1)) : ℚ) *
            ∑ u' ∈ children u, (bop E (sidonMu M ρ (j + 1) u') m) ^ 2 :=
          Finset.sum_le_sum hm_le
      _ = ∑ u' ∈ children u, (2 ^ (M - 8 ^ (j + 1)) : ℚ) *
            ∑ m ∈ ibig M n, (bop E (sidonMu M ρ (j + 1) u') m) ^ 2 := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
  have hpart_u : (Finset.range (2 ^ (8 ^ j))).biUnion children =
      Finset.range (2 ^ (8 ^ (j + 1))) := by
    have hpow2 : 2 ^ (8 ^ j) * Nj = 2 ^ (8 ^ (j + 1)) := by
      show 2 ^ (8 ^ j) * 2 ^ (8 ^ (j + 1) - 8 ^ j) = 2 ^ (8 ^ (j + 1))
      rw [← pow_add, Nat.add_sub_of_le h8j_le]
    ext u'
    simp only [Finset.mem_biUnion, Finset.mem_range, children, Finset.mem_Ico]
    constructor
    · rintro ⟨u, hu, _, hu'2⟩
      calc u' < (u + 1) * Nj := hu'2
        _ ≤ 2 ^ (8 ^ j) * Nj := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (8 ^ (j + 1)) := hpow2
    · intro hu'
      have hNj_nat : 0 < Nj := by positivity
      refine ⟨u' / Nj, ?_, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hNj_nat, hpow2]
        exact hu'
      · have hmod := Nat.div_add_mod u' Nj
        calc (u' / Nj) * Nj = Nj * (u' / Nj) := by ring
          _ ≤ Nj * (u' / Nj) + u' % Nj := Nat.le_add_right _ _
          _ = u' := hmod
      · have hmod := Nat.div_add_mod u' Nj
        have hlt := Nat.mod_lt u' hNj_nat
        calc u' = Nj * (u' / Nj) + u' % Nj := hmod.symm
          _ < Nj * (u' / Nj) + Nj := by omega
          _ = (u' / Nj + 1) * Nj := by ring
  have hdisj_children : (Finset.range (2 ^ (8 ^ j)) : Set ℕ).PairwiseDisjoint children := by
    intro u₁ _ u₂ _ hne
    change Disjoint (children u₁) (children u₂)
    rw [Finset.disjoint_left]
    intro u' hu'1 hu'2
    simp only [children, Finset.mem_Ico] at hu'1 hu'2
    rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
    · have : (u₁ + 1) * Nj ≤ u₂ * Nj := Nat.mul_le_mul_right _ (by omega)
      omega
    · exact hne heq
    · have : (u₂ + 1) * Nj ≤ u₁ * Nj := Nat.mul_le_mul_right _ (by omega)
      omega
  calc ∑ u ∈ Finset.range (2 ^ (8 ^ j)),
        (2 ^ (M - 8 ^ j) : ℚ) * ∑ m ∈ ibig M n, (bop E (sidonMu M ρ j u) m) ^ 2
      ≤ ∑ u ∈ Finset.range (2 ^ (8 ^ j)), ∑ u' ∈ children u,
          (2 ^ (M - 8 ^ (j + 1)) : ℚ) *
            ∑ m ∈ ibig M n, (bop E (sidonMu M ρ (j + 1) u') m) ^ 2 :=
        Finset.sum_le_sum hu_le
    _ = ∑ u' ∈ (Finset.range (2 ^ (8 ^ j))).biUnion children,
          (2 ^ (M - 8 ^ (j + 1)) : ℚ) *
            ∑ m ∈ ibig M n, (bop E (sidonMu M ρ (j + 1) u') m) ^ 2 :=
        (Finset.sum_biUnion hdisj_children).symm
    _ = ∑ u' ∈ Finset.range (2 ^ (8 ^ (j + 1))),
          (2 ^ (M - 8 ^ (j + 1)) : ℚ) *
            ∑ m ∈ ibig M n, (bop E (sidonMu M ρ (j + 1) u') m) ^ 2 := by
        rw [hpart_u]

/-- Step (b): Exact difference formula and `(1 / 2)` lower bound when inserting `j` into `E`. -/
private theorem energy_insert_sub_ge {M n j : ℕ} {ρ : ℕ → ℕ → ℚ}
    (hρ : ∀ m ≤ M, ∀ y < 2 ^ M, 0 ≤ ρ m y)
    (hj_in : j ∈ Finset.Icc 1 n) {E F' : Finset ℕ}
    (hE : E ⊆ Finset.Icc 1 n) (hjE : j ∉ E) (hF' : F' ⊆ E) :
    (1 / 2 : ℚ) * ∑ k ∈ F', sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j) ≤
      energy M n ρ j (insert j E) - energy M n ρ j E := by
  have hinsE : insert j E ⊆ Finset.Icc 1 n := Finset.insert_subset_iff.mpr ⟨hj_in, hE⟩
  rw [energy_eq_pair_sum M n j ρ hinsE, energy_eq_pair_sum M n j ρ hE]
  rw [Finset.card_insert_of_notMem hjE, Finset.powerset_insert]
  have hdisj_ps : Disjoint E.powerset (E.powerset.image (insert j)) := by
    rw [Finset.disjoint_left]
    intro A hA hAim
    rcases Finset.mem_image.mp hAim with ⟨B, _, rfl⟩
    exact hjE (Finset.mem_powerset.mp hA (Finset.mem_insert_self j B))
  have hinj_ins : Set.InjOn (insert j) (E.powerset : Set (Finset ℕ)) := by
    intro B₁ hB₁ B₂ hB₂ heq
    have h1 : j ∉ B₁ := fun h ↦ hjE (Finset.mem_powerset.mp hB₁ h)
    have h2 : j ∉ B₂ := fun h ↦ hjE (Finset.mem_powerset.mp hB₂ h)
    have herase : (insert j B₁).erase j = (insert j B₂).erase j := by rw [heq]
    rwa [Finset.erase_insert h1, Finset.erase_insert h2] at herase
  have hshift_ins : ∀ B ∈ E.powerset, shiftSum (insert j B) = (8 : ℤ) ^ j + shiftSum B := by
    intro B hB
    have hjB : j ∉ B := fun h ↦ hjE (Finset.mem_powerset.mp hB h)
    unfold shiftSum
    exact Finset.sum_insert hjB
  have hsplit_outer :
      ∑ F₁ ∈ E.powerset ∪ E.powerset.image (insert j),
        ∑ F₂ ∈ E.powerset ∪ E.powerset.image (insert j),
          sidonCorr M ρ j (shiftSum F₁ - shiftSum F₂) =
      2 * (∑ B₁ ∈ E.powerset, ∑ B₂ ∈ E.powerset,
          sidonCorr M ρ j (shiftSum B₁ - shiftSum B₂)) +
      2 * (∑ B₁ ∈ E.powerset, ∑ B₂ ∈ E.powerset,
          sidonCorr M ρ j ((8 : ℤ) ^ j + shiftSum B₁ - shiftSum B₂)) := by
    rw [Finset.sum_union hdisj_ps, Finset.sum_image hinj_ins]
    have h_inner1 : ∀ B₁ ∈ E.powerset,
        ∑ F₂ ∈ E.powerset ∪ E.powerset.image (insert j),
          sidonCorr M ρ j (shiftSum B₁ - shiftSum F₂) =
        (∑ B₂ ∈ E.powerset, sidonCorr M ρ j (shiftSum B₁ - shiftSum B₂)) +
          (∑ B₂ ∈ E.powerset, sidonCorr M ρ j ((8 : ℤ) ^ j + shiftSum B₂ - shiftSum B₁)) := by
      intro B₁ hB₁
      rw [Finset.sum_union hdisj_ps, Finset.sum_image hinj_ins]
      congr 1
      refine Finset.sum_congr rfl fun B₂ hB₂ ↦ ?_
      rw [hshift_ins B₂ hB₂]
      have hB₁_sub : B₁ ⊆ Finset.Icc 1 n := le_trans (Finset.mem_powerset.mp hB₁) hE
      have hB₂ins_sub : insert j B₂ ⊆ Finset.Icc 1 n :=
        Finset.insert_subset_iff.mpr ⟨hj_in, le_trans (Finset.mem_powerset.mp hB₂) hE⟩
      have hs₂_le : (8 : ℤ) ^ j + shiftSum B₂ ≤ smax n := by
        rw [← hshift_ins B₂ hB₂]
        exact shiftSum_le_smax hB₂ins_sub
      exact sidonCorr_sub_comm M n j ρ (shiftSum_nonneg B₁) (shiftSum_le_smax hB₁_sub)
        (by have := shiftSum_nonneg B₂; positivity) hs₂_le
    have h_inner2 : ∀ B₁ ∈ E.powerset,
        ∑ F₂ ∈ E.powerset ∪ E.powerset.image (insert j),
          sidonCorr M ρ j (shiftSum (insert j B₁) - shiftSum F₂) =
        (∑ B₂ ∈ E.powerset, sidonCorr M ρ j ((8 : ℤ) ^ j + shiftSum B₁ - shiftSum B₂)) +
          (∑ B₂ ∈ E.powerset, sidonCorr M ρ j (shiftSum B₁ - shiftSum B₂)) := by
      intro B₁ hB₁
      rw [Finset.sum_union hdisj_ps, Finset.sum_image hinj_ins, hshift_ins B₁ hB₁]
      congr 1
      refine Finset.sum_congr rfl fun B₂ hB₂ ↦ ?_
      rw [hshift_ins B₂ hB₂]
      congr 1
      ring
    rw [Finset.sum_congr rfl h_inner1, Finset.sum_congr rfl h_inner2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hcomm_sum :
        ∑ B₁ ∈ E.powerset, ∑ B₂ ∈ E.powerset,
          sidonCorr M ρ j ((8 : ℤ) ^ j + shiftSum B₂ - shiftSum B₁) =
        ∑ B₁ ∈ E.powerset, ∑ B₂ ∈ E.powerset,
          sidonCorr M ρ j ((8 : ℤ) ^ j + shiftSum B₁ - shiftSum B₂) := Finset.sum_comm
    rw [hcomm_sum]
    ring
  rw [hsplit_outer]
  have hdiff_eq :
      (1 / (2 ^ (E.card + 1) : ℚ)) *
        (2 * ∑ B₁ ∈ E.powerset, ∑ B₂ ∈ E.powerset, sidonCorr M ρ j (shiftSum B₁ - shiftSum B₂) +
          2 * ∑ B₁ ∈ E.powerset, ∑ B₂ ∈ E.powerset,
            sidonCorr M ρ j ((8 : ℤ) ^ j + shiftSum B₁ - shiftSum B₂)) -
      (1 / (2 ^ E.card : ℚ)) *
        ∑ B₁ ∈ E.powerset, ∑ B₂ ∈ E.powerset, sidonCorr M ρ j (shiftSum B₁ - shiftSum B₂) =
      (1 / (2 ^ E.card : ℚ)) *
        ∑ p ∈ E.powerset ×ˢ E.powerset,
          sidonCorr M ρ j ((8 : ℤ) ^ j + shiftSum p.1 - shiftSum p.2) := by
    rw [Finset.sum_product, pow_succ]
    have hne : (2 ^ E.card : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hdiff_eq]
  set sig := F'.sigma (fun k ↦ (E.erase k).powerset)
  set emb : (k : ℕ) × Finset ℕ → Finset ℕ × Finset ℕ := fun q ↦ (q.2, insert q.1 q.2)
  have hemb_mem : ∀ q ∈ sig, emb q ∈ E.powerset ×ˢ E.powerset := by
    intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
    have hsub1 : q.2 ⊆ E := le_trans (Finset.mem_powerset.mp hq2) (Finset.erase_subset q.1 E)
    have hsub2 : insert q.1 q.2 ⊆ E := Finset.insert_subset_iff.mpr ⟨hF' hq1, hsub1⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hsub1, Finset.mem_powerset.mpr hsub2⟩
  have hemb_inj : Set.InjOn emb (sig : Set ((k : ℕ) × Finset ℕ)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hfst : q₁.2 = q₂.2 := Prod.mk.inj heq |>.1
    have hsnd : insert q₁.1 q₁.2 = insert q₂.1 q₂.2 := Prod.mk.inj heq |>.2
    have hnot1 : q₁.1 ∉ q₁.2 := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_sigma.mp hq₁).2 h)).1 rfl
    have hnot2 : q₂.1 ∉ q₁.2 := by
      rw [hfst]
      exact fun h ↦
        (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_sigma.mp hq₂).2 h)).1 rfl
    have hmem : q₁.1 ∈ insert q₂.1 q₁.2 := by
      rw [← hfst] at hsnd
      rw [← hsnd]
      exact Finset.mem_insert_self _ _
    have hk_eq : q₁.1 = q₂.1 := by
      rcases Finset.mem_insert.mp hmem with h | h
      · exact h
      · exact False.elim (hnot1 h)
    ext
    · exact hk_eq
    · simp [hfst]
  have hlow_sum :
      ∑ q ∈ sig, sidonCorr M ρ j ((8 : ℤ) ^ j + shiftSum (emb q).1 - shiftSum (emb q).2) ≤
        ∑ p ∈ E.powerset ×ˢ E.powerset,
          sidonCorr M ρ j ((8 : ℤ) ^ j + shiftSum p.1 - shiftSum p.2) := by
    rw [← Finset.sum_image
      (f := fun p ↦ sidonCorr M ρ j ((8 : ℤ) ^ j + shiftSum p.1 - shiftSum p.2)) hemb_inj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
      (fun p _ _ ↦ sidonCorr_nonneg hρ j _)
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact hemb_mem q hq
  have hsig_val :
      ∑ q ∈ sig, sidonCorr M ρ j ((8 : ℤ) ^ j + shiftSum (emb q).1 - shiftSum (emb q).2) =
        ∑ k ∈ F', (2 ^ (E.card - 1) : ℚ) * sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkE : k ∈ E := hF' hk
    have hval_k : ∀ B ∈ (E.erase k).powerset,
        sidonCorr M ρ j ((8 : ℤ) ^ j + shiftSum B - shiftSum (insert k B)) =
          sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j) := by
      intro B hB
      have hkB : k ∉ B := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_powerset.mp hB h)).1 rfl
      have hsh : shiftSum (insert k B) = (8 : ℤ) ^ k + shiftSum B := by
        unfold shiftSum
        exact Finset.sum_insert hkB
      have hdiff : (8 : ℤ) ^ j + shiftSum B - shiftSum (insert k B) =
          (8 : ℤ) ^ j - (8 : ℤ) ^ k := by
        rw [hsh]
        ring
      rw [hdiff]
      have hj_smax : (8 : ℤ) ^ j ≤ smax n := by
        have : shiftSum {j} ≤ smax n :=
          shiftSum_le_smax (Finset.singleton_subset_iff.mpr hj_in)
        simpa [shiftSum] using this
      have hk_smax : (8 : ℤ) ^ k ≤ smax n := by
        have : shiftSum {k} ≤ smax n :=
          shiftSum_le_smax (Finset.singleton_subset_iff.mpr (hE hkE))
        simpa [shiftSum] using this
      exact sidonCorr_sub_comm M n j ρ (by positivity) hj_smax (by positivity) hk_smax
    rw [Finset.sum_congr rfl hval_k, Finset.sum_const, Finset.card_powerset,
      Finset.card_erase_of_mem hkE, nsmul_eq_mul]
    push_cast
    rfl
  by_cases hF'_empty : F' = ∅
  · subst hF'_empty
    simp only [Finset.sum_empty, mul_zero]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun p _ ↦ sidonCorr_nonneg hρ j _)
  · have hE_pos : 1 ≤ E.card := by
      rcases Finset.nonempty_iff_ne_empty.mpr hF'_empty with ⟨k, hk⟩
      exact Finset.card_pos.mpr ⟨k, hF' hk⟩
    have hpow_card : (2 ^ E.card : ℚ) = 2 * (2 ^ (E.card - 1) : ℚ) := by
      have : E.card = (E.card - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    calc (1 / 2 : ℚ) * ∑ k ∈ F', sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j)
        = (1 / (2 ^ E.card : ℚ)) *
            ∑ k ∈ F', (2 ^ (E.card - 1) : ℚ) * sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j) := by
          rw [← Finset.mul_sum, hpow_card]
          have hne : (2 ^ (E.card - 1) : ℚ) ≠ 0 := by positivity
          field_simp
      _ = (1 / (2 ^ E.card : ℚ)) *
            ∑ q ∈ sig, sidonCorr M ρ j ((8 : ℤ) ^ j + shiftSum (emb q).1 - shiftSum (emb q).2) := by
          rw [hsig_val]
      _ ≤ (1 / (2 ^ E.card : ℚ)) *
            ∑ p ∈ E.powerset ×ˢ E.powerset,
              sidonCorr M ρ j ((8 : ℤ) ^ j + shiftSum p.1 - shiftSum p.2) :=
          mul_le_mul_of_nonneg_left hlow_sum (by positivity)

/-- Core Sidon uniqueness + Parseval upper bound on `energy M n ρ n E` in terms of `∑_u L * μ_n(u)^2`. -/
private theorem energy_top_le_sum_sq {M n : ℕ}
    {ρ : ℕ → ℕ → ℚ} (hρ : ∀ m ≤ M, ∀ y < 2 ^ M, 0 ≤ ρ m y)
    {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 n) :
    energy M n ρ n E ≤
      ∑ u ∈ Finset.range (2 ^ (8 ^ n)),
        (2 ^ (M - 8 ^ n) : ℚ) *
          ((∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y) / (2 ^ (M - 8 ^ n) : ℚ)) ^ 2 := by
  rw [energy_eq_pair_sum M n n ρ hE, ← Finset.sum_product']
  set T := Finset.Icc (-smax n) (smax n)
  have hmaps : ∀ p ∈ E.powerset ×ˢ E.powerset, shiftSum p.1 - shiftSum p.2 ∈ T := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have h1_lo := shiftSum_nonneg p.1
    have h1_hi := shiftSum_le_smax (le_trans (Finset.mem_powerset.mp hp1) hE)
    have h2_lo := shiftSum_nonneg p.2
    have h2_hi := shiftSum_le_smax (le_trans (Finset.mem_powerset.mp hp2) hE)
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun p ↦ sidonCorr M ρ n (shiftSum p.1 - shiftSum p.2))]
  have hfiber_le : ∀ d ∈ T,
      ∑ p ∈ (E.powerset ×ˢ E.powerset).filter (fun p ↦ shiftSum p.1 - shiftSum p.2 = d),
          sidonCorr M ρ n (shiftSum p.1 - shiftSum p.2) ≤
        (2 ^ E.card : ℚ) * sidonCorr M ρ n d := by
    intro d _
    have hconst :
        ∑ p ∈ (E.powerset ×ˢ E.powerset).filter (fun p ↦ shiftSum p.1 - shiftSum p.2 = d),
            sidonCorr M ρ n (shiftSum p.1 - shiftSum p.2) =
          (((E.powerset ×ˢ E.powerset).filter (fun p ↦ shiftSum p.1 - shiftSum p.2 = d)).card : ℚ) *
            sidonCorr M ρ n d := by
      have : ∀ p ∈ (E.powerset ×ˢ E.powerset).filter (fun p ↦ shiftSum p.1 - shiftSum p.2 = d),
          sidonCorr M ρ n (shiftSum p.1 - shiftSum p.2) = sidonCorr M ρ n d := by
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcard_le :
        ((E.powerset ×ˢ E.powerset).filter (fun p ↦ shiftSum p.1 - shiftSum p.2 = d)).card ≤
          2 ^ E.card := by
      rw [← Finset.card_powerset E]
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p₁ hp₁ p₂ hp₂ hfst
        rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_prod, hd₁⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨hp₂_prod, hd₂⟩
        have hF₂_sum : shiftSum p₁.2 = shiftSum p₂.2 := by
          rw [hfst] at hd₁
          linarith
        have hF₂_eq := subset_sum_pow_eight_inj
          (Finset.mem_powerset.mp (Finset.mem_product.mp hp₁_prod).2)
          (Finset.mem_powerset.mp (Finset.mem_product.mp hp₂_prod).2)
          hF₂_sum
        exact Prod.ext hfst hF₂_eq
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (sidonCorr_nonneg hρ n d)
  have hstep1 :
      (1 / (2 ^ E.card : ℚ)) *
        ∑ d ∈ T, ∑ p ∈ (E.powerset ×ˢ E.powerset).filter (fun p ↦ shiftSum p.1 - shiftSum p.2 = d),
          sidonCorr M ρ n (shiftSum p.1 - shiftSum p.2) ≤
      ∑ d ∈ T, sidonCorr M ρ n d := by
    calc (1 / (2 ^ E.card : ℚ)) *
          ∑ d ∈ T, ∑ p ∈ (E.powerset ×ˢ E.powerset).filter
            (fun p ↦ shiftSum p.1 - shiftSum p.2 = d),
              sidonCorr M ρ n (shiftSum p.1 - shiftSum p.2)
        ≤ (1 / (2 ^ E.card : ℚ)) * ∑ d ∈ T, (2 ^ E.card : ℚ) * sidonCorr M ρ n d :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfiber_le) (by positivity)
      _ = ∑ d ∈ T, sidonCorr M ρ n d := by
          rw [← Finset.mul_sum]
          have hne : (2 ^ E.card : ℚ) ≠ 0 := by positivity
          field_simp
  have hsum_corr_le : ∑ d ∈ T, sidonCorr M ρ n d ≤
      ∑ u ∈ Finset.range (2 ^ (8 ^ n)),
        (2 ^ (M - 8 ^ n) : ℚ) * (∑ m ∈ Finset.Icc (0 : ℤ) (M : ℤ), sidonMu M ρ n u m) ^ 2 := by
    unfold sidonCorr
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_comm]
    have hm_bound : ∀ m ∈ Finset.Icc (0 : ℤ) (M : ℤ),
        ∑ d ∈ T, sidonMu M ρ n u m * sidonMu M ρ n u (m + d) ≤
          sidonMu M ρ n u m * ∑ m' ∈ Finset.Icc (0 : ℤ) (M : ℤ), sidonMu M ρ n u m' := by
      intro m _
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sidonMu_nonneg hρ n u m)
      have hinj_shift : Set.InjOn (fun d : ℤ ↦ m + d) (T : Set ℤ) := by
        intro d₁ _ d₂ _ h
        dsimp only at h
        omega
      rw [← Finset.sum_image hinj_shift]
      set img := T.image (fun d ↦ m + d)
      have hrest : ∑ m' ∈ img, sidonMu M ρ n u m' =
          ∑ m' ∈ img ∩ Finset.Icc (0 : ℤ) (M : ℤ), sidonMu M ρ n u m' := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun m' _ hm'not ↦ ?_
        have hnot_Icc : m' ∉ Finset.Icc (0 : ℤ) (M : ℤ) :=
          fun hin ↦ hm'not (Finset.mem_inter.mpr ⟨‹m' ∈ img›, hin⟩)
        exact sidonMu_eq_zero_of_not_mem_Icc ρ n u hnot_Icc
      rw [hrest]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun m' _ _ ↦ sidonMu_nonneg hρ n u m'
    calc ∑ m ∈ Finset.Icc (0 : ℤ) (M : ℤ), ∑ d ∈ T,
          sidonMu M ρ n u m * sidonMu M ρ n u (m + d)
        ≤ ∑ m ∈ Finset.Icc (0 : ℤ) (M : ℤ),
            sidonMu M ρ n u m * ∑ m' ∈ Finset.Icc (0 : ℤ) (M : ℤ), sidonMu M ρ n u m' :=
          Finset.sum_le_sum hm_bound
      _ = (∑ m ∈ Finset.Icc (0 : ℤ) (M : ℤ), sidonMu M ρ n u m) ^ 2 := by
          rw [← Finset.sum_mul, sq]
  have hmu_sum_eq : ∀ u : ℕ,
      ∑ m ∈ Finset.Icc (0 : ℤ) (M : ℤ), sidonMu M ρ n u m =
        (∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y) / (2 ^ (M - 8 ^ n) : ℚ) := by
    intro u
    have hbij : Finset.Icc (0 : ℤ) (M : ℤ) = (Finset.range (M + 1)).image (fun k : ℕ ↦ (k : ℤ)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hm0, hmM⟩
        exact ⟨m.toNat, by omega, Int.toNat_of_nonneg hm0⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hbij, Finset.sum_image (fun k₁ _ k₂ _ h ↦ Nat.cast_injective h)]
    have hterm : ∀ k ∈ Finset.range (M + 1),
        sidonMu M ρ n u (k : ℤ) =
          (∑ y ∈ dyadicCube M (8 ^ n) 0 u, ρ k y) / (2 ^ (M - 8 ^ n) : ℚ) := by
      intro k hk
      unfold sidonMu
      have hk_le : k ≤ M := by rw [Finset.mem_range] at hk; omega
      have hcond : 0 ≤ (k : ℤ) ∧ (k : ℤ).toNat ≤ M := ⟨by omega, by simp [hk_le]⟩
      rw [if_pos hcond]
      simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_comm]
    rfl
  calc (1 / (2 ^ E.card : ℚ)) *
        ∑ d ∈ T, ∑ p ∈ (E.powerset ×ˢ E.powerset).filter (fun p ↦ shiftSum p.1 - shiftSum p.2 = d),
          sidonCorr M ρ n (shiftSum p.1 - shiftSum p.2)
      ≤ ∑ d ∈ T, sidonCorr M ρ n d := hstep1
    _ ≤ ∑ u ∈ Finset.range (2 ^ (8 ^ n)),
          (2 ^ (M - 8 ^ n) : ℚ) * (∑ m ∈ Finset.Icc (0 : ℤ) (M : ℤ), sidonMu M ρ n u m) ^ 2 :=
        hsum_corr_le
    _ = ∑ u ∈ Finset.range (2 ^ (8 ^ n)),
          (2 ^ (M - 8 ^ n) : ℚ) *
            ((∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y) / (2 ^ (M - 8 ^ n) : ℚ)) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hmu_sum_eq u]

/-- Step (c'): Top-scale `L²` Cauchy-Schwarz bound on `energy M n ρ n E` (no `L^∞` `hCarl` needed!). -/
private theorem energy_top_le_sq {M n : ℕ} (hM : 8 ^ n ≤ M)
    {ρ : ℕ → ℕ → ℚ} (hρ : ∀ m ≤ M, ∀ y < 2 ^ M, 0 ≤ ρ m y)
    {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 n) :
    energy M n ρ n E ≤ ∑ y ∈ Finset.range (2 ^ M), (sidonR M ρ y) ^ 2 := by
  have h1 := energy_top_le_sum_sq hρ hE
  have hu_cs : ∀ u ∈ Finset.range (2 ^ (8 ^ n)),
      (2 ^ (M - 8 ^ n) : ℚ) *
        ((∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y) / (2 ^ (M - 8 ^ n) : ℚ)) ^ 2 ≤
      ∑ y ∈ dyadicCube M (8 ^ n) 0 u, (sidonR M ρ y) ^ 2 := by
    intro u _
    have hcs := sq_sum_le_card_mul_sum_sq (s := dyadicCube M (8 ^ n) 0 u) (f := sidonR M ρ)
    rw [card_dyadicCube hM 0 u] at hcs
    push_cast at hcs
    have hpos : (0 : ℚ) < (2 ^ (M - 8 ^ n) : ℚ) := by positivity
    have hne : (2 ^ (M - 8 ^ n) : ℚ) ≠ 0 := hpos.ne'
    have hrew :
        (2 ^ (M - 8 ^ n) : ℚ) *
          ((∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y) / (2 ^ (M - 8 ^ n) : ℚ)) ^ 2 =
        (∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y) ^ 2 / (2 ^ (M - 8 ^ n) : ℚ) := by
      field_simp
    rw [hrew, div_le_iff₀ hpos, mul_comm]
    exact hcs
  calc energy M n ρ n E
      ≤ ∑ u ∈ Finset.range (2 ^ (8 ^ n)),
          (2 ^ (M - 8 ^ n) : ℚ) *
            ((∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y) / (2 ^ (M - 8 ^ n) : ℚ)) ^ 2 := h1
    _ ≤ ∑ u ∈ Finset.range (2 ^ (8 ^ n)),
          ∑ y ∈ dyadicCube M (8 ^ n) 0 u, (sidonR M ρ y) ^ 2 := Finset.sum_le_sum hu_cs
    _ = ∑ y ∈ (Finset.range (2 ^ (8 ^ n))).biUnion (dyadicCube M (8 ^ n) 0),
          (sidonR M ρ y) ^ 2 := by
        rw [Finset.sum_biUnion (pairwiseDisjoint_dyadicCube hM 0)]
    _ = ∑ y ∈ Finset.range (2 ^ M), (sidonR M ρ y) ^ 2 := by
        rw [biUnion_dyadicCube hM 0]

/-- Step (c): Top-scale Carleson + Sidon uniqueness bound on `energy M n ρ n E`. -/
private theorem energy_top_le {M n : ℕ} (hn : 1 ≤ n) (hM : 8 ^ n ≤ M)
    {ρ : ℕ → ℕ → ℚ} (hρ : ∀ m ≤ M, ∀ y < 2 ^ M, 0 ≤ ρ m y)
    {C₀ : ℚ} (hC₀ : 0 ≤ C₀)
    (hCarl_n : ∀ u ∈ Finset.range (2 ^ (8 ^ n)),
      ∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y ≤ C₀ * (2 ^ (M - 8 ^ n) : ℚ))
    {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 n) :
    energy M n ρ n E ≤ C₀ * ∑ y ∈ Finset.range (2 ^ M), sidonR M ρ y := by
  have h1 := energy_top_le_sum_sq hρ hE
  have hu_bound : ∀ u ∈ Finset.range (2 ^ (8 ^ n)),
      (2 ^ (M - 8 ^ n) : ℚ) *
        ((∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y) / (2 ^ (M - 8 ^ n) : ℚ)) ^ 2 ≤
        C₀ * ∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y := by
    intro u hu
    have hR_nn : 0 ≤ ∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y :=
      Finset.sum_nonneg fun y hy ↦
        Finset.sum_nonneg fun m hm ↦
          hρ m (by rw [Finset.mem_range] at hm; omega) y (mem_dyadicCube_lt hy)
    have hmu_nn : 0 ≤ (∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y) / (2 ^ (M - 8 ^ n) : ℚ) :=
      div_nonneg hR_nn (by positivity)
    have hmu_le_C₀ :
        (∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y) / (2 ^ (M - 8 ^ n) : ℚ) ≤ C₀ := by
      rw [div_le_iff₀ (by positivity)]
      exact hCarl_n u hu
    calc (2 ^ (M - 8 ^ n) : ℚ) *
          ((∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y) / (2 ^ (M - 8 ^ n) : ℚ)) ^ 2
        = (2 ^ (M - 8 ^ n) : ℚ) *
            (((∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y) / (2 ^ (M - 8 ^ n) : ℚ)) *
              ((∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y) / (2 ^ (M - 8 ^ n) : ℚ))) := by ring
      _ ≤ (2 ^ (M - 8 ^ n) : ℚ) *
            (C₀ * ((∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y) / (2 ^ (M - 8 ^ n) : ℚ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hmu_le_C₀ hmu_nn
      _ = C₀ * ∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y := by
          have hne : (2 ^ (M - 8 ^ n) : ℚ) ≠ 0 := by positivity
          field_simp
  have _ := hn
  have _ := hC₀
  calc energy M n ρ n E
      ≤ ∑ u ∈ Finset.range (2 ^ (8 ^ n)),
          (2 ^ (M - 8 ^ n) : ℚ) *
            ((∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y) / (2 ^ (M - 8 ^ n) : ℚ)) ^ 2 := h1
    _ ≤ ∑ u ∈ Finset.range (2 ^ (8 ^ n)),
          C₀ * ∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y := Finset.sum_le_sum hu_bound
    _ = C₀ * ∑ u ∈ Finset.range (2 ^ (8 ^ n)),
          ∑ y ∈ dyadicCube M (8 ^ n) 0 u, sidonR M ρ y := by rw [← Finset.mul_sum]
    _ = C₀ * ∑ y ∈ (Finset.range (2 ^ (8 ^ n))).biUnion (dyadicCube M (8 ^ n) 0),
          sidonR M ρ y := by
        rw [Finset.sum_biUnion (pairwiseDisjoint_dyadicCube hM 0)]
    _ = C₀ * ∑ y ∈ Finset.range (2 ^ M), sidonR M ρ y := by
        rw [biUnion_dyadicCube hM 0]

/- ## 4. Main Carleson-Sidon Bilinear Inequalities -/

/-- Core telescoping inequality bounding the off-diagonal base-8 lag correlations by
`4` times the sum of the two top-scale (`j = n`) energies. -/
private theorem sidon_bilinear_le_top {M n : ℕ} (hn : 1 ≤ n) (hM : 8 ^ n ≤ M)
    (ρ : ℕ → ℕ → ℚ) (hρ : ∀ m ≤ M, ∀ y < 2 ^ M, 0 ≤ ρ m y) :
    ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc (j + 1) n,
      sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j) ≤
        4 * ∑ F ∈ ({n} : Finset ℕ).powerset,
          energy M n ρ n (Finset.Icc 1 (n - 1) ∪ F) := by
  set Φ : ℕ → ℚ := fun j ↦
    (1 / (2 ^ (n + 1 - j) : ℚ)) *
      ∑ F ∈ (Finset.Icc j n).powerset,
        energy M n ρ j (Finset.Icc 1 (j - 1) ∪ F)
  have hΦ1_nn : 0 ≤ Φ 1 := by
    dsimp only [Φ]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun F _ ↦ ?_)
    unfold energy
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ ?_)
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)
  have hΦn_eq : 8 * Φ n =
      4 * ∑ F ∈ ({n} : Finset ℕ).powerset, energy M n ρ n (Finset.Icc 1 (n - 1) ∪ F) := by
    dsimp only [Φ]
    have hsub : n + 1 - n = 1 := by omega
    rw [hsub, pow_one, Finset.Icc_self]
    ring
  have hstep_Φ : ∀ j ∈ Finset.Ico 1 n,
      ∑ k ∈ Finset.Icc (j + 1) n, sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j) ≤
        8 * (Φ (j + 1) - Φ j) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨hj1, hjlt⟩ := hj
    set U := Finset.Icc (j + 1) n
    have hIcc_ins : Finset.Icc j n = insert j U := by
      ext x
      simp only [U, Finset.mem_Icc, Finset.mem_insert]
      omega
    have hj_not_U : j ∉ U := by
      simp only [U, Finset.mem_Icc]
      omega
    have hinj_insU : Set.InjOn (insert j) (U.powerset : Set (Finset ℕ)) := by
      intro F₁ hF₁ F₂ hF₂ heq
      have h1 : j ∉ F₁ := fun h ↦ hj_not_U (Finset.mem_powerset.mp hF₁ h)
      have h2 : j ∉ F₂ := fun h ↦ hj_not_U (Finset.mem_powerset.mp hF₂ h)
      have herase : (insert j F₁).erase j = (insert j F₂).erase j := by rw [heq]
      rwa [Finset.erase_insert h1, Finset.erase_insert h2] at herase
    have hdisj_U : Disjoint U.powerset (U.powerset.image (insert j)) := by
      rw [Finset.disjoint_left]
      intro A hA hAim
      rcases Finset.mem_image.mp hAim with ⟨B, _, rfl⟩
      exact hj_not_U (Finset.mem_powerset.mp hA (Finset.mem_insert_self j B))
    have hunion_ins : ∀ F' : Finset ℕ,
        Finset.Icc 1 (j - 1) ∪ insert j F' = insert j (Finset.Icc 1 (j - 1) ∪ F') := by
      intro F'
      ext x
      simp
    have hunion_next : ∀ F' : Finset ℕ,
        Finset.Icc 1 ((j + 1) - 1) ∪ F' = insert j (Finset.Icc 1 (j - 1) ∪ F') := by
      intro F'
      ext x
      by_cases hxF : x ∈ F'
      · simp [hxF]
      · simp only [Nat.add_sub_cancel, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
          hxF, or_false]
        omega
    have hΦj_eq : Φ j =
        (1 / (2 ^ (n + 1 - j) : ℚ)) *
          ∑ F' ∈ U.powerset,
            (energy M n ρ j (Finset.Icc 1 (j - 1) ∪ F') +
              energy M n ρ j (insert j (Finset.Icc 1 (j - 1) ∪ F'))) := by
      dsimp only [Φ]
      rw [hIcc_ins, Finset.powerset_insert, Finset.sum_union hdisj_U,
        Finset.sum_image hinj_insU, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun F' _ ↦ ?_
      rw [hunion_ins F']
    have hΦj1_eq : Φ (j + 1) =
        (1 / (2 ^ (n + 1 - j) : ℚ)) *
          ∑ F' ∈ U.powerset,
            2 * energy M n ρ (j + 1) (insert j (Finset.Icc 1 (j - 1) ∪ F')) := by
      dsimp only [Φ]
      have hpow_j : (2 ^ (n + 1 - j) : ℚ) = 2 * (2 ^ (n + 1 - (j + 1)) : ℚ) := by
        have : n + 1 - j = (n + 1 - (j + 1)) + 1 := by omega
        rw [this, pow_succ]
        ring
      have hcongr : ∑ F' ∈ U.powerset, energy M n ρ (j + 1) (Finset.Icc 1 ((j + 1) - 1) ∪ F') =
          ∑ F' ∈ U.powerset, energy M n ρ (j + 1) (insert j (Finset.Icc 1 (j - 1) ∪ F')) := by
        refine Finset.sum_congr rfl fun F' _ ↦ ?_
        rw [hunion_next F']
      rw [hcongr, ← Finset.mul_sum, hpow_j]
      have hne : (2 ^ (n + 1 - (j + 1)) : ℚ) ≠ 0 := by positivity
      field_simp
    have hterm_ge : ∀ F' ∈ U.powerset,
        (1 / 2 : ℚ) * ∑ k ∈ F', sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j) ≤
          2 * energy M n ρ (j + 1) (insert j (Finset.Icc 1 (j - 1) ∪ F')) -
            (energy M n ρ j (Finset.Icc 1 (j - 1) ∪ F') +
              energy M n ρ j (insert j (Finset.Icc 1 (j - 1) ∪ F'))) := by
      intro F' hF'
      set E := Finset.Icc 1 (j - 1) ∪ F'
      have hmono := energy_mono (by omega : j + 1 ≤ n) hM ρ (insert j E)
      have hE_sub : E ⊆ Finset.Icc 1 n := by
        intro x hx
        rw [Finset.mem_Icc]
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rw [Finset.mem_Icc] at hx1
          omega
        · have hxU := Finset.mem_powerset.mp hF' hx2
          rw [Finset.mem_Icc] at hxU
          omega
      have hj_not_E : j ∉ E := by
        intro hjE
        rcases Finset.mem_union.mp hjE with hj1 | hj2
        · rw [Finset.mem_Icc] at hj1
          omega
        · exact hj_not_U (Finset.mem_powerset.mp hF' hj2)
      have hins := energy_insert_sub_ge hρ (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
        hE_sub hj_not_E Finset.subset_union_right
      linarith
    have hsum_F' :
        ∑ F' ∈ U.powerset, ∑ k ∈ F', sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j) =
          (2 ^ (n - j - 1) : ℚ) *
            ∑ k ∈ U, sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j) := by
      have hrewrite_F' : ∀ F' ∈ U.powerset,
          ∑ k ∈ F', sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j) =
            ∑ k ∈ U, if k ∈ F' then sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j) else 0 := by
        intro F' hF'
        rw [← Finset.sum_filter]
        have : U.filter (fun k ↦ k ∈ F') = F' := by
          ext k
          simp only [Finset.mem_filter]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_powerset.mp hF' h, h⟩⟩
        rw [this]
      rw [Finset.sum_congr rfl hrewrite_F', Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hkU ↦ ?_
      rw [← Finset.sum_filter]
      have hcard_k : (U.powerset.filter (fun F' ↦ k ∈ F')).card = 2 ^ (n - j - 1) := by
        have himg : U.powerset.filter (fun F' ↦ k ∈ F') =
            (U.erase k).powerset.image (insert k) := by
          ext F'
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
          constructor
          · rintro ⟨hF'U, hkF'⟩
            refine ⟨F'.erase k, ?_, Finset.insert_erase hkF'⟩
            exact Finset.erase_subset_erase k hF'U
          · rintro ⟨G, hGU, rfl⟩
            refine ⟨Finset.insert_subset_iff.mpr ⟨hkU, le_trans hGU (Finset.erase_subset k U)⟩,
              Finset.mem_insert_self k G⟩
        have hinj_k : Set.InjOn (insert k) ((U.erase k).powerset : Set (Finset ℕ)) := by
          intro G₁ hG₁ G₂ hG₂ heq
          have h1 : k ∉ G₁ := fun h ↦
            (Finset.mem_erase.mp (Finset.mem_powerset.mp hG₁ h)).1 rfl
          have h2 : k ∉ G₂ := fun h ↦
            (Finset.mem_erase.mp (Finset.mem_powerset.mp hG₂ h)).1 rfl
          have herase : (insert k G₁).erase k = (insert k G₂).erase k := by rw [heq]
          rwa [Finset.erase_insert h1, Finset.erase_insert h2] at herase
        have hU_card : U.card = n - j := by
          simp only [U, Nat.card_Icc]
          omega
        rw [himg, Finset.card_image_of_injOn hinj_k, Finset.card_powerset,
          Finset.card_erase_of_mem hkU, hU_card]
      rw [Finset.sum_const, hcard_k, nsmul_eq_mul]
      push_cast
      rfl
    have hdiff_Φ :
        (1 / (2 ^ (n + 1 - j) : ℚ)) *
          ∑ F' ∈ U.powerset,
            (1 / 2 : ℚ) * ∑ k ∈ F', sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j) ≤
          Φ (j + 1) - Φ j := by
      rw [hΦj1_eq, hΦj_eq, ← mul_sub, ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_ge) (by positivity)
    have hpow_rel : (2 ^ (n + 1 - j) : ℚ) = 4 * (2 ^ (n - j - 1) : ℚ) := by
      have : n + 1 - j = (n - j - 1) + 2 := by omega
      rw [this, pow_add]
      ring
    have hlhs_eq :
        (1 / (2 ^ (n + 1 - j) : ℚ)) *
          ∑ F' ∈ U.powerset,
            (1 / 2 : ℚ) * ∑ k ∈ F', sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j) =
        (1 / 8 : ℚ) * ∑ k ∈ U, sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j) := by
      rw [← Finset.mul_sum, hsum_F', hpow_rel]
      have hne : (2 ^ (n - j - 1) : ℚ) ≠ 0 := by positivity
      field_simp
      ring
    rw [hlhs_eq] at hdiff_Φ
    linarith
  have hIcc_split : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hn_not_Ico : n ∉ Finset.Ico 1 n := by simp
  have hn_term : ∑ k ∈ Finset.Icc (n + 1) n, sidonCorr M ρ n ((8 : ℤ) ^ k - (8 : ℤ) ^ n) = 0 := by
    have : Finset.Icc (n + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
  rw [hIcc_split, Finset.sum_insert hn_not_Ico, hn_term, zero_add]
  have htel := Finset.sum_Ico_sub Φ hn
  calc ∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Icc (j + 1) n,
        sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j)
      ≤ ∑ j ∈ Finset.Ico 1 n, 8 * (Φ (j + 1) - Φ j) := Finset.sum_le_sum hstep_Φ
    _ = 8 * ∑ j ∈ Finset.Ico 1 n, (Φ (j + 1) - Φ j) := (Finset.mul_sum _ _ _).symm
    _ = 8 * (Φ n - Φ 1) := by rw [htel]
    _ ≤ 4 * ∑ F ∈ ({n} : Finset ℕ).powerset,
          energy M n ρ n (Finset.Icc 1 (n - 1) ∪ F) := by linarith

/-- **Carleson-Sidon Bilinear Theorem (`sidon_bilinear_bound`):**
Under a scale-`8^j` dyadic Carleson bound `C₀` on `sidonR M ρ`, the sum of off-diagonal
base-8 lag correlations `c(j, 8^k - 8^j)` (`1 ≤ j < k ≤ n`) is at most `8 * C₀ * ∑_{y < 2^M} R(y)`. -/
theorem sidon_bilinear_bound {M n : ℕ} (hn : 1 ≤ n) (hM : 8 ^ n ≤ M)
    (ρ : ℕ → ℕ → ℚ) (hρ : ∀ m ≤ M, ∀ y < 2 ^ M, 0 ≤ ρ m y)
    {C₀ : ℚ} (hC₀ : 0 ≤ C₀)
    (hCarl : ∀ j ∈ Finset.Icc 1 n, ∀ u ∈ Finset.range (2 ^ (8 ^ j)),
      ∑ y ∈ dyadicCube M (8 ^ j) 0 u, sidonR M ρ y ≤ C₀ * (2 ^ (M - 8 ^ j) : ℚ)) :
    ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc (j + 1) n,
      sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j) ≤
        8 * C₀ * ∑ y ∈ Finset.range (2 ^ M), sidonR M ρ y := by
  have htop := sidon_bilinear_le_top hn hM ρ hρ
  have hCarl_n := hCarl n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  have hle_each : ∀ F ∈ ({n} : Finset ℕ).powerset,
      energy M n ρ n (Finset.Icc 1 (n - 1) ∪ F) ≤
        C₀ * ∑ y ∈ Finset.range (2 ^ M), sidonR M ρ y := by
    intro F hF
    refine energy_top_le hn hM hρ hC₀ hCarl_n ?_
    intro x hx
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rw [Finset.mem_Icc] at hx1
      omega
    · have hx_eq : x = n := Finset.mem_singleton.mp (Finset.mem_powerset.mp hF hx2)
      omega
  have hcard_ps : (({n} : Finset ℕ).powerset).card = 2 := by simp
  calc ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc (j + 1) n,
        sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j)
      ≤ 4 * ∑ F ∈ ({n} : Finset ℕ).powerset,
          energy M n ρ n (Finset.Icc 1 (n - 1) ∪ F) := htop
    _ ≤ 4 * ∑ _F ∈ ({n} : Finset ℕ).powerset,
          (C₀ * ∑ y ∈ Finset.range (2 ^ M), sidonR M ρ y) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle_each) (by positivity)
    _ = 8 * C₀ * ∑ y ∈ Finset.range (2 ^ M), sidonR M ρ y := by
        rw [Finset.sum_const, hcard_ps, nsmul_eq_mul]
        ring

/-- **`L²` Sidon Bilinear Theorem (`sidon_bilinear_bound_sq`):**
For ANY nonnegative multiscale density `ρ`, the sum of off-diagonal base-8 lag correlations
`c(j, 8^k - 8^j)` (`1 ≤ j < k ≤ n`) is at most `8 * ∑_{y < 2^M} (sidonR M ρ y)^2`
(requiring NO `L^∞` Carleson bound on `sidonR`). -/
theorem sidon_bilinear_bound_sq {M n : ℕ} (hn : 1 ≤ n) (hM : 8 ^ n ≤ M)
    (ρ : ℕ → ℕ → ℚ) (hρ : ∀ m ≤ M, ∀ y < 2 ^ M, 0 ≤ ρ m y) :
    ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc (j + 1) n,
      sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j) ≤
        8 * ∑ y ∈ Finset.range (2 ^ M), (sidonR M ρ y) ^ 2 := by
  have htop := sidon_bilinear_le_top hn hM ρ hρ
  have hle_each : ∀ F ∈ ({n} : Finset ℕ).powerset,
      energy M n ρ n (Finset.Icc 1 (n - 1) ∪ F) ≤
        ∑ y ∈ Finset.range (2 ^ M), (sidonR M ρ y) ^ 2 := by
    intro F hF
    refine energy_top_le_sq hM hρ ?_
    intro x hx
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rw [Finset.mem_Icc] at hx1
      omega
    · have hx_eq : x = n := Finset.mem_singleton.mp (Finset.mem_powerset.mp hF hx2)
      omega
  have hcard_ps : (({n} : Finset ℕ).powerset).card = 2 := by simp
  calc ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc (j + 1) n,
        sidonCorr M ρ j ((8 : ℤ) ^ k - (8 : ℤ) ^ j)
      ≤ 4 * ∑ F ∈ ({n} : Finset ℕ).powerset,
          energy M n ρ n (Finset.Icc 1 (n - 1) ∪ F) := htop
    _ ≤ 4 * ∑ _F ∈ ({n} : Finset ℕ).powerset,
          (∑ y ∈ Finset.range (2 ^ M), (sidonR M ρ y) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle_each) (by positivity)
    _ = 8 * ∑ y ∈ Finset.range (2 ^ M), (sidonR M ρ y) ^ 2 := by
        rw [Finset.sum_const, hcard_ps, nsmul_eq_mul]
        ring

end Erdos120Disproof
