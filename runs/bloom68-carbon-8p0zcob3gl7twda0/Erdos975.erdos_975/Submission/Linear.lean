import FormalConjecturesUtil

/-!
# Polynomial Normalization and the Linear Case of Erdős Problem 975

This module proves general polynomial normalization lemmas (positivity of the leading coefficient
and primitivity for irreducible polynomials eventually taking positive values) and settles the
degree-1 (Dirichlet hyperbola) case of `Erdos975.erdos_975`, showing that for any irreducible
linear polynomial `f(X) = A * X + b` (`A ≥ 1`, `gcd(A, |b|) = 1`),
`∑_{n ≤ x} τ(f(n)) / (x * log x) → φ(A) / A > 0` as `x → ∞`.
-/

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Finset Topology

namespace Erdos975

/- Section 1: General polynomial normalization -/

/-- Any nonconstant integer polynomial taking values `≥ 1` for all sufficiently large integers
must have leading coefficient `≥ 1`. -/
theorem leadingCoeff_pos_of_eventually_ge_one {f : ℤ[X]} (hf_deg : f.natDegree ≠ 0)
    (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) : 1 ≤ f.leadingCoeff := by
  let g := f.natDegree
  have hg : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr hf_deg
  have hf_ne : f ≠ 0 := by rintro rfl; simp at hf_deg
  have hlead_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hf_pos
  let B : ℤ := 1 + ∑ i ∈ Finset.range g, |f.coeff i|
  have hB_pos : 1 ≤ B := by
    have hnonneg : (0 : ℤ) ≤ ∑ i ∈ Finset.range g, |f.coeff i| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    omega
  let n : ℤ := max M B
  have hnM : M ≤ n := le_max_left M B
  have hnB : B ≤ n := le_max_right M B
  have hn1 : 1 ≤ n := le_trans hB_pos hnB
  have heval_pos : 1 ≤ f.eval n := hM n hnM
  have heval_eq :
      f.eval n = (∑ i ∈ Finset.range g, f.coeff i * n ^ i) + f.leadingCoeff * n ^ g := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
  have hlow_sum : ∑ i ∈ Finset.range g, f.coeff i * n ^ i < n ^ g := by
    have hstep1 :
        ∑ i ∈ Finset.range g, f.coeff i * n ^ i ≤
          ∑ i ∈ Finset.range g, |f.coeff i| * n ^ (g - 1) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_lt : i < g := Finset.mem_range.mp hi
      have hpow_nonneg : 0 ≤ n ^ i := pow_nonneg (by omega) i
      have hpow_le : n ^ i ≤ n ^ (g - 1) := pow_le_pow_right₀ hn1 (by omega)
      calc
        f.coeff i * n ^ i ≤ |f.coeff i| * n ^ i :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hpow_nonneg
        _ ≤ |f.coeff i| * n ^ (g - 1) :=
          mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
    rw [← Finset.sum_mul] at hstep1
    have hpow_pos : 0 < n ^ (g - 1) := pow_pos (by omega) (g - 1)
    have hsub : (∑ i ∈ Finset.range g, |f.coeff i|) = B - 1 := by simp [B]
    have hng : n * n ^ (g - 1) = n ^ g := by
      conv_rhs => rw [← Nat.sub_add_cancel hg, pow_succ']
    calc
      ∑ i ∈ Finset.range g, f.coeff i * n ^ i ≤ (B - 1) * n ^ (g - 1) := by
        simpa [hsub] using hstep1
      _ < B * n ^ (g - 1) := by nlinarith
      _ ≤ n * n ^ (g - 1) := mul_le_mul_of_nonneg_right hnB hpow_pos.le
      _ = n ^ g := hng
  by_contra hnot
  have hlead_le : f.leadingCoeff ≤ -1 := by omega
  have hpow_pos : 0 < n ^ g := pow_pos (by omega) g
  have htop_le : f.leadingCoeff * n ^ g ≤ -(n ^ g) := by nlinarith
  linarith

/-- Decomposition of an irreducible degree-1 integer polynomial eventually `≥ 1` as `A * X + b`
with `A ≥ 1` and `Nat.Coprime A b.natAbs`. -/
theorem linear_decomp {f : ℤ[X]} (hf1 : f.natDegree = 1) (hf_irr : Irreducible f)
    (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ (A : ℕ) (b : ℤ), 1 ≤ A ∧ Nat.Coprime A b.natAbs ∧
      ∀ z : ℤ, f.eval z = (A : ℤ) * z + b := by
  have hlead : 1 ≤ f.leadingCoeff :=
    leadingCoeff_pos_of_eventually_ge_one (by omega) hf_pos
  have hf_eq : f = C (f.coeff 1) * X + C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hf1.le
  have hcoeff1 : f.coeff 1 = f.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hf1]
  let A : ℕ := (f.coeff 1).toNat
  let b : ℤ := f.coeff 0
  have hA_cast : (A : ℤ) = f.coeff 1 := Int.toNat_of_nonneg (by omega)
  have hA_pos : 1 ≤ A := by omega
  have hprim : f.IsPrimitive := hf_irr.isPrimitive (by omega)
  have hcop : Nat.Coprime A b.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let d : ℕ := Nat.gcd A b.natAbs
    have hdA : (d : ℤ) ∣ f.coeff 1 := by
      rw [← hA_cast]
      exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left A b.natAbs)
    have hdb : (d : ℤ) ∣ f.coeff 0 := by
      rw [← Int.dvd_natAbs]
      exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right A b.natAbs)
    have hdC : C (d : ℤ) ∣ f := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      rcases i with _ | _ | i
      · exact hdb
      · exact hdA
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        exact dvd_zero _
    have hunit : IsUnit (d : ℤ) := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim (d : ℤ) hdC
    rcases Int.isUnit_iff.mp hunit with h1 | hm1 <;> omega
  refine ⟨A, b, hA_pos, hcop, fun z ↦ ?_⟩
  conv_lhs => rw [hf_eq]
  simp [hA_cast, b]

/- Section 2: Divisor hyperbola sandwich -/

/-- Divisors `d` of `m` satisfying `d * d ≤ m`. -/
def smallDivs (m : ℕ) : Finset ℕ :=
  m.divisors.filter fun d ↦ d * d ≤ m

theorem sigma_zero_le_two_mul_smallDivs (m : ℕ) : σ 0 m ≤ 2 * #(smallDivs m) := by
  rw [ArithmeticFunction.sigma_zero_apply]
  let large := m.divisors.filter fun d ↦ ¬d * d ≤ m
  have hpart : #m.divisors = #(smallDivs m) + #large :=
    (Finset.card_filter_add_card_filter_not (fun d ↦ d * d ≤ m)).symm
  suffices hle : #large ≤ #(smallDivs m) by omega
  refine Finset.card_le_card_of_injOn (fun d ↦ m / d) (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_)
  · rw [Finset.mem_coe] at hd
    simp only [large, Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdm, hm0⟩, hgt⟩
    have hdq : d * (m / d) = m := Nat.mul_div_cancel' hdm
    have hqm : m / d ∣ m := ⟨d, by rw [mul_comm, hdq]⟩
    have hq_sq : (m / d) * (m / d) ≤ m := by
      by_contra hnot
      nlinarith
    exact Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hqm, hm0⟩, hq_sq⟩)
  · rw [Finset.mem_coe] at hd₁ hd₂
    simp only [large, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
    dsimp only at heq
    have h1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' hd₁.1.1
    have h2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' hd₂.1.1
    have hq_pos : 0 < m / d₁ := by
      rcases Nat.eq_zero_or_pos (m / d₁) with h0 | hpos
      · rw [h0, mul_zero] at h1
        exact absurd h1.symm hd₁.1.2
      · exact hpos
    rw [← heq] at h2
    exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)

theorem two_mul_smallDivs_le_sigma_zero_add_one {m : ℕ} (hm : 1 ≤ m) :
    2 * #(smallDivs m) ≤ σ 0 m + 1 := by
  rw [ArithmeticFunction.sigma_zero_apply]
  let large := m.divisors.filter fun d ↦ ¬d * d ≤ m
  let strictSmall := m.divisors.filter fun d ↦ d * d < m
  let eqSq := m.divisors.filter fun d ↦ d * d = m
  have hpart : #m.divisors = #(smallDivs m) + #large :=
    (Finset.card_filter_add_card_filter_not (fun d ↦ d * d ≤ m)).symm
  have hsmall_union : smallDivs m = strictSmall ∪ eqSq := by
    ext d
    simp only [smallDivs, strictSmall, eqSq, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hmem, hle⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hmem, hlt⟩
      · exact Or.inr ⟨hmem, heq⟩
    · rintro (⟨hmem, hlt⟩ | ⟨hmem, heq⟩)
      · exact ⟨hmem, hlt.le⟩
      · exact ⟨hmem, heq.le⟩
  have hdisj : Disjoint strictSmall eqSq := by
    rw [Finset.disjoint_filter]
    intro d _ hlt heq
    exact hlt.ne heq
  have hsmall_card : #(smallDivs m) = #strictSmall + #eqSq := by
    rw [hsmall_union, Finset.card_union_of_disjoint hdisj]
  have heqSq_le : #eqSq ≤ 1 := by
    rw [Finset.card_le_one]
    intro d₁ hd₁ d₂ hd₂
    simp only [eqSq, Finset.mem_filter] at hd₁ hd₂
    nlinarith
  have hstrict_le : #strictSmall ≤ #large := by
    refine Finset.card_le_card_of_injOn (fun d ↦ m / d) (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_)
    · rw [Finset.mem_coe] at hd
      simp only [strictSmall, Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hdm, hm0⟩, hlt⟩
      have hdq : d * (m / d) = m := Nat.mul_div_cancel' hdm
      have hqm : m / d ∣ m := ⟨d, by rw [mul_comm, hdq]⟩
      have hq_pos : 0 < m / d := by
        rcases Nat.eq_zero_or_pos (m / d) with h0 | hpos
        · rw [h0, mul_zero] at hdq
          omega
        · exact hpos
      have hq_gt : ¬(m / d) * (m / d) ≤ m := by
        intro hle
        nlinarith
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hqm, hm0⟩, hq_gt⟩)
    · rw [Finset.mem_coe] at hd₁ hd₂
      simp only [strictSmall, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      dsimp only at heq
      have h1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' hd₁.1.1
      have h2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' hd₂.1.1
      have hq_pos : 0 < m / d₁ := by
        rcases Nat.eq_zero_or_pos (m / d₁) with h0 | hpos
        · rw [h0, mul_zero] at h1
          omega
        · exact hpos
      rw [← heq] at h2
      exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)
  omega

/- Section 3: Linear congruence counting on intervals -/

theorem coprime_of_dvd_linear {A d : ℕ} {b z : ℤ} (hcop : Nat.Coprime A b.natAbs)
    (hdvd : (d : ℤ) ∣ (A : ℤ) * z + b) : Nat.Coprime d A := by
  rw [Nat.coprime_iff_gcd_eq_one]
  let g : ℕ := Nat.gcd d A
  have hgd : (g : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left d A)
  have hgA : (g : ℤ) ∣ (A : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d A)
  have hgAz : (g : ℤ) ∣ (A : ℤ) * z := dvd_mul_of_dvd_left hgA z
  have hgb : (g : ℤ) ∣ b := by
    have hsum : (g : ℤ) ∣ (A : ℤ) * z + b := dvd_trans hgd hdvd
    simpa using dvd_sub hsum hgAz
  have hgb_nat : g ∣ b.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hgb)
  have hg_one : g ∣ 1 := by
    rw [← Nat.coprime_iff_gcd_eq_one.mp hcop]
    exact Nat.dvd_gcd (Nat.gcd_dvd_right d A) hgb_nat
  exact Nat.eq_one_of_dvd_one hg_one

/-- On any block `[B, B + d)` of length `d ≥ 1` with `gcd(d, A) = 1`, `A * n + b` is divisible by
`d` for a unique integer `n`. -/
theorem card_Ico_add_dvd_linear_eq_one {A d B : ℕ} {b : ℤ} (hd : 1 ≤ d)
    (hdA : Nat.Coprime d A) :
    #((Finset.Ico B (B + d)).filter fun n : ℕ ↦ (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b) = 1 := by
  let rem : ℕ → ℤ := fun n ↦ ((A : ℤ) * (n : ℤ) + b) % (d : ℤ)
  have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
  have hinj : Set.InjOn rem (Finset.Ico B (B + d) : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hrem
    simp only [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂
    have hsub_dvd : (d : ℤ) ∣ ((A : ℤ) * (n₁ : ℤ) + b) - ((A : ℤ) * (n₂ : ℤ) + b) := by
      have hmod :
          (((A : ℤ) * (n₁ : ℤ) + b) - ((A : ℤ) * (n₂ : ℤ) + b)) % (d : ℤ) = 0 := by
        rw [Int.sub_emod]
        change (rem n₁ - rem n₂) % (d : ℤ) = 0
        rw [hrem, sub_self, Int.zero_emod]
      exact Int.dvd_of_emod_eq_zero hmod
    have hmul_dvd : (d : ℤ) ∣ (A : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) := by
      have hring : ((A : ℤ) * (n₁ : ℤ) + b) - ((A : ℤ) * (n₂ : ℤ) + b) =
          (A : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) := by ring
      rwa [← hring]
    have hgcd_one : Int.gcd (d : ℤ) (A : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact Nat.coprime_iff_gcd_eq_one.mp hdA
    have hdiff_dvd : (d : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) :=
      Int.dvd_of_dvd_mul_right_of_gcd_one hmul_dvd hgcd_one
    have hnat_dvd : d ∣ ((n₁ : ℤ) - (n₂ : ℤ)).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiff_dvd)
    by_contra hne
    have hpos : 0 < ((n₁ : ℤ) - (n₂ : ℤ)).natAbs := by omega
    have hlt : ((n₁ : ℤ) - (n₂ : ℤ)).natAbs < d := by omega
    exact absurd (Nat.le_of_dvd hpos hnat_dvd) (by omega)
  have himg_sub : (Finset.Ico B (B + d)).image rem ⊆ Finset.Ico (0 : ℤ) (d : ℤ) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨n, _, rfl⟩
    simp only [Finset.mem_Ico, rem]
    exact ⟨Int.emod_nonneg _ hd_pos.ne', Int.emod_lt_of_pos _ hd_pos⟩
  have himg_card : #((Finset.Ico B (B + d)).image rem) = #(Finset.Ico (0 : ℤ) (d : ℤ)) := by
    rw [Finset.card_image_of_injOn hinj]
    simp
  have himg_eq : (Finset.Ico B (B + d)).image rem = Finset.Ico (0 : ℤ) (d : ℤ) :=
    Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
  have hzero_mem : (0 : ℤ) ∈ (Finset.Ico B (B + d)).image rem := by
    rw [himg_eq]
    exact Finset.mem_Ico.mpr ⟨le_rfl, hd_pos⟩
  rcases Finset.mem_image.mp hzero_mem with ⟨n₀, hn₀, hrem₀⟩
  have hfilter_eq :
      ((Finset.Ico B (B + d)).filter fun n : ℕ ↦ (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b) = {n₀} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hdvd⟩
      have hrem_n : rem n = 0 := Int.emod_eq_zero_of_dvd hdvd
      exact hinj hn hn₀ (hrem_n.trans hrem₀.symm)
    · rintro rfl
      exact ⟨hn₀, Int.dvd_of_emod_eq_zero hrem₀⟩
  rw [hfilter_eq, Finset.card_singleton]

theorem card_Ico_mul_dvd_linear_eq {A d L : ℕ} {b : ℤ} (hd : 1 ≤ d) (hdA : Nat.Coprime d A)
    (Q : ℕ) :
    #((Finset.Ico L (L + Q * d)).filter fun n : ℕ ↦ (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b) = Q := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hsplit : Finset.Ico L (L + (Q + 1) * d) =
        Finset.Ico L (L + Q * d) ∪ Finset.Ico (L + Q * d) (L + Q * d + d) := by
      have heq : L + (Q + 1) * d = L + Q * d + d := by ring
      rw [heq, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    have hdisj : Disjoint (Finset.Ico L (L + Q * d)) (Finset.Ico (L + Q * d) (L + Q * d + d)) := by
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      simp only [Finset.mem_Ico] at hn₁ hn₂
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ih, card_Ico_add_dvd_linear_eq_one hd hdA]

theorem card_Icc_dvd_linear_bounds {A d L N : ℕ} {b : ℤ} (hd : 1 ≤ d) (hdA : Nat.Coprime d A)
    (hLN : L ≤ N) :
    ((N + 1 - L : ℕ) : ℝ) / (d : ℝ) - 1 ≤
      (#((Finset.Icc L N).filter fun n : ℕ ↦ (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b) : ℝ) ∧
    (#((Finset.Icc L N).filter fun n : ℕ ↦ (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b) : ℝ) ≤
      ((N + 1 - L : ℕ) : ℝ) / (d : ℝ) + 1 := by
  let P : ℕ → Prop := fun n ↦ (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b
  let Q : ℕ := (N + 1 - L) / d
  have hQd_le : Q * d ≤ N + 1 - L := Nat.div_mul_le_self (N + 1 - L) d
  have hQd_gt : N + 1 - L < (Q + 1) * d := by
    simpa [Q, mul_comm] using Nat.lt_mul_div_succ (N + 1 - L) (by omega : 0 < d)
  have hIcc_eq : Finset.Icc L N = Finset.Ico L (N + 1) := rfl
  have hsub_lo : (Finset.Ico L (L + Q * d)).filter P ⊆ (Finset.Icc L N).filter P := by
    refine Finset.filter_subset_filter P (Finset.Ico_subset_Ico_right ?_)
    omega
  have hsub_hi : (Finset.Icc L N).filter P ⊆ (Finset.Ico L (L + (Q + 1) * d)).filter P := by
    rw [hIcc_eq]
    refine Finset.filter_subset_filter P (Finset.Ico_subset_Ico_right ?_)
    omega
  have hcard_lo : Q ≤ #((Finset.Icc L N).filter P) := by
    calc
      Q = #((Finset.Ico L (L + Q * d)).filter P) :=
        (card_Ico_mul_dvd_linear_eq hd hdA Q).symm
      _ ≤ #((Finset.Icc L N).filter P) := Finset.card_le_card hsub_lo
  have hcard_hi : #((Finset.Icc L N).filter P) ≤ Q + 1 := by
    calc
      #((Finset.Icc L N).filter P) ≤ #((Finset.Ico L (L + (Q + 1) * d)).filter P) :=
        Finset.card_le_card hsub_hi
      _ = Q + 1 := card_Ico_mul_dvd_linear_eq hd hdA (Q + 1)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hreal_lo : ((N + 1 - L : ℕ) : ℝ) / (d : ℝ) - 1 ≤ (Q : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    have hcast : ((N + 1 - L : ℕ) : ℝ) ≤ (((Q + 1) * d : ℕ) : ℝ) := by exact_mod_cast hQd_gt.le
    push_cast at hcast
    linarith
  have hreal_hi : ((Q + 1 : ℕ) : ℝ) ≤ ((N + 1 - L : ℕ) : ℝ) / (d : ℝ) + 1 := by
    have hdiv : (Q : ℝ) ≤ ((N + 1 - L : ℕ) : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast hQd_le
    push_cast
    linarith
  have hlo_cast : (Q : ℝ) ≤ (#((Finset.Icc L N).filter P) : ℝ) := by exact_mod_cast hcard_lo
  have hhi_cast : (#((Finset.Icc L N).filter P) : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard_hi
  exact ⟨hreal_lo.trans hlo_cast, hhi_cast.trans hreal_hi⟩

/- Section 4: Coprime harmonic sum estimates -/

/-- Sum of `1 / d` over `1 ≤ d ≤ Y` with `Nat.Coprime d A`. -/
noncomputable def coprimeInvSum (A Y : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 Y).filter (fun d ↦ Nat.Coprime d A), (d : ℝ)⁻¹

theorem block_coprime_inv_bounds {A k : ℕ} (hA : 1 ≤ A) (hk : 1 ≤ k) :
    ((A.totient : ℝ) / (A : ℝ)) * ((k + 1 : ℕ) : ℝ)⁻¹ ≤
      ∑ d ∈ (Finset.Ico (k * A) ((k + 1) * A)).filter (fun d ↦ Nat.Coprime d A), (d : ℝ)⁻¹ ∧
    ∑ d ∈ (Finset.Ico (k * A) ((k + 1) * A)).filter (fun d ↦ Nat.Coprime d A), (d : ℝ)⁻¹ ≤
      ((A.totient : ℝ) / (A : ℝ)) * (k : ℝ)⁻¹ := by
  have hshift :
      ∑ d ∈ (Finset.Ico (k * A) ((k + 1) * A)).filter (fun d ↦ Nat.Coprime d A), (d : ℝ)⁻¹ =
        ∑ r ∈ (Finset.range A).filter (fun r ↦ A.Coprime r), ((k * A + r : ℕ) : ℝ)⁻¹ := by
    have hlen : Finset.Ico (k * A) ((k + 1) * A) = Finset.Ico (0 + k * A) (A + k * A) := by
      congr 1 <;> ring
    rw [hlen, Finset.sum_filter,
      ← Finset.sum_Ico_add (fun d ↦ if Nat.Coprime d A then (d : ℝ)⁻¹ else 0) 0 A (k * A),
      Nat.Ico_zero_eq_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcop_iff : Nat.Coprime (k * A + r) A ↔ A.Coprime r := by
      rw [add_comm, Nat.coprime_add_mul_right_left, Nat.coprime_comm]
    simp [hcop_iff]
  rw [hshift]
  have hcard : #((Finset.range A).filter fun r ↦ A.Coprime r) = A.totient :=
    (Nat.totient_eq_card_coprime A).symm
  constructor
  · calc
      ((A.totient : ℝ) / (A : ℝ)) * ((k + 1 : ℕ) : ℝ)⁻¹
          = ∑ _r ∈ (Finset.range A).filter (fun r ↦ A.Coprime r),
              (((k + 1) * A : ℕ) : ℝ)⁻¹ := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
            push_cast
            field_simp
      _ ≤ ∑ r ∈ (Finset.range A).filter (fun r ↦ A.Coprime r), ((k * A + r : ℕ) : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr_lt : r < A := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hpos : (0 : ℝ) < ((k * A + r : ℕ) : ℝ) := by positivity
        have hle : ((k * A + r : ℕ) : ℝ) ≤ (((k + 1) * A : ℕ) : ℝ) := by
          exact_mod_cast (by nlinarith : k * A + r ≤ (k + 1) * A)
        exact inv_anti₀ hpos hle
  · calc
      ∑ r ∈ (Finset.range A).filter (fun r ↦ A.Coprime r), ((k * A + r : ℕ) : ℝ)⁻¹
          ≤ ∑ _r ∈ (Finset.range A).filter (fun r ↦ A.Coprime r),
              ((k * A : ℕ) : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hpos : (0 : ℝ) < ((k * A : ℕ) : ℝ) := by positivity
            have hle : ((k * A : ℕ) : ℝ) ≤ ((k * A + r : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_add_right (k * A) r
            exact inv_anti₀ hpos hle
      _ = ((A.totient : ℝ) / (A : ℝ)) * (k : ℝ)⁻¹ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        field_simp

theorem sum_Ico_blocks_coprime_inv {A : ℕ} (hA : 1 ≤ A) (q : ℕ) :
    ((A.totient : ℝ) / (A : ℝ)) * ∑ k ∈ Finset.Icc 1 q, ((k + 1 : ℕ) : ℝ)⁻¹ ≤
      ∑ d ∈ (Finset.Ico A ((q + 1) * A)).filter (fun d ↦ Nat.Coprime d A), (d : ℝ)⁻¹ ∧
    ∑ d ∈ (Finset.Ico A ((q + 1) * A)).filter (fun d ↦ Nat.Coprime d A), (d : ℝ)⁻¹ ≤
      ((A.totient : ℝ) / (A : ℝ)) * ∑ k ∈ Finset.Icc 1 q, (k : ℝ)⁻¹ := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hle1 : A ≤ (q + 1) * A := by nlinarith
    have hle2 : (q + 1) * A ≤ (q + 1 + 1) * A := by nlinarith
    have hsplit : Finset.Ico A ((q + 1 + 1) * A) =
        Finset.Ico A ((q + 1) * A) ∪ Finset.Ico ((q + 1) * A) ((q + 1 + 1) * A) :=
      (Finset.Ico_union_Ico_eq_Ico hle1 hle2).symm
    have hdisj :
        Disjoint (Finset.Ico A ((q + 1) * A)) (Finset.Ico ((q + 1) * A) ((q + 1 + 1) * A)) := by
      rw [Finset.disjoint_left]
      intro d hd₁ hd₂
      simp only [Finset.mem_Ico] at hd₁ hd₂
      omega
    have hsum_split :
        ∑ d ∈ (Finset.Ico A ((q + 1 + 1) * A)).filter (fun d ↦ Nat.Coprime d A), (d : ℝ)⁻¹ =
          (∑ d ∈ (Finset.Ico A ((q + 1) * A)).filter (fun d ↦ Nat.Coprime d A), (d : ℝ)⁻¹) +
          (∑ d ∈ (Finset.Ico ((q + 1) * A) ((q + 1 + 1) * A)).filter (fun d ↦ Nat.Coprime d A),
            (d : ℝ)⁻¹) := by
      rw [hsplit, Finset.filter_union,
        Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
    have hIcc_succ : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_mem : (q + 1 : ℕ) ∉ Finset.Icc 1 q := by simp
    have hblk := block_coprime_inv_bounds hA (by omega : 1 ≤ q + 1)
    rw [hsum_split, hIcc_succ, Finset.sum_insert hnot_mem, Finset.sum_insert hnot_mem]
    constructor <;> linarith [ih.1, ih.2, hblk.1, hblk.2]

theorem coprimeInvSum_upper {A Y : ℕ} (hA : 1 ≤ A) :
    coprimeInvSum A Y ≤
      (A : ℝ) + ((A.totient : ℝ) / (A : ℝ)) * (1 + Real.log ((Y / A : ℕ) : ℝ)) := by
  let q : ℕ := Y / A
  have hY_lt : Y < (q + 1) * A := by
    simpa [q, mul_comm] using Nat.lt_mul_div_succ Y (by omega : 0 < A)
  have hsub : Finset.Icc 1 Y ⊆ Finset.Ico 1 A ∪ Finset.Ico A ((q + 1) * A) := by
    intro d hd
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hd ⊢
    omega
  have hle1 :
      coprimeInvSum A Y ≤
        (∑ d ∈ (Finset.Ico 1 A).filter (fun d ↦ Nat.Coprime d A), (d : ℝ)⁻¹) +
        (∑ d ∈ (Finset.Ico A ((q + 1) * A)).filter (fun d ↦ Nat.Coprime d A), (d : ℝ)⁻¹) := by
    calc
      coprimeInvSum A Y ≤
          ∑ d ∈ (Finset.Ico 1 A ∪ Finset.Ico A ((q + 1) * A)).filter
            (fun d ↦ Nat.Coprime d A), (d : ℝ)⁻¹ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ hsub) fun d _ _ ↦ by positivity
      _ = _ := by
        have hdisj : Disjoint (Finset.Ico 1 A) (Finset.Ico A ((q + 1) * A)) := by
          rw [Finset.disjoint_left]
          intro d hd₁ hd₂
          simp only [Finset.mem_Ico] at hd₁ hd₂
          omega
        rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
  have hhead : ∑ d ∈ (Finset.Ico 1 A).filter (fun d ↦ Nat.Coprime d A), (d : ℝ)⁻¹ ≤ (A : ℝ) := by
    calc
      ∑ d ∈ (Finset.Ico 1 A).filter (fun d ↦ Nat.Coprime d A), (d : ℝ)⁻¹
          ≤ ∑ d ∈ Finset.Ico 1 A, (1 : ℝ) := by
            refine le_trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ by positivity) ?_
            refine Finset.sum_le_sum fun d hd ↦ ?_
            have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
            exact inv_le_one_of_one_le₀ (by exact_mod_cast hd1)
      _ ≤ (A : ℝ) := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        exact_mod_cast Nat.sub_le A 1
  have htail := (sum_Ico_blocks_coprime_inv hA q).2
  have hharm : ∑ k ∈ Finset.Icc 1 q, (k : ℝ)⁻¹ ≤ 1 + Real.log (q : ℝ) := by
    have heq : ∑ k ∈ Finset.Icc 1 q, (k : ℝ)⁻¹ = (harmonic q : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    rw [heq]
    exact harmonic_le_one_add_log q
  have hcoeff_nonneg : 0 ≤ (A.totient : ℝ) / (A : ℝ) := by positivity
  have htail2 :
      ((A.totient : ℝ) / (A : ℝ)) * ∑ k ∈ Finset.Icc 1 q, (k : ℝ)⁻¹ ≤
        ((A.totient : ℝ) / (A : ℝ)) * (1 + Real.log (q : ℝ)) :=
    mul_le_mul_of_nonneg_left hharm hcoeff_nonneg
  linarith

theorem coprimeInvSum_lower {A Y : ℕ} (hA : 1 ≤ A) (hY : 2 * A ≤ Y) :
    ((A.totient : ℝ) / (A : ℝ)) * (Real.log ((Y / A : ℕ) : ℝ) - 1) ≤ coprimeInvSum A Y := by
  let q : ℕ := Y / A
  have hq_ge : 2 ≤ q := by
    have hdiv : (2 * A) / A ≤ Y / A := Nat.div_le_div_right hY
    rwa [Nat.mul_div_cancel _ (by omega : 0 < A)] at hdiv
  have hqA_le : q * A ≤ Y := Nat.div_mul_le_self Y A
  have hsub : Finset.Ico A (q * A) ⊆ Finset.Icc 1 Y := by
    intro d hd
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hd ⊢
    omega
  have hq_eq : (q - 1 + 1) * A = q * A := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
  have hle1 :
      ∑ d ∈ (Finset.Ico A ((q - 1 + 1) * A)).filter (fun d ↦ Nat.Coprime d A), (d : ℝ)⁻¹ ≤
        coprimeInvSum A Y := by
    rw [hq_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ hsub) fun _ _ _ ↦ by positivity
  have hblk := (sum_Ico_blocks_coprime_inv hA (q - 1)).1
  have hharm_shift : ∑ k ∈ Finset.Icc 1 (q - 1), ((k + 1 : ℕ) : ℝ)⁻¹ = (harmonic q : ℝ) - 1 := by
    have heq : (harmonic q : ℝ) = ∑ j ∈ Finset.Icc 1 q, (j : ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    have hIcc_one : Finset.Icc 1 q = insert 1 (Finset.Icc 2 q) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 q := by simp
    have hshift :
        ∑ k ∈ Finset.Icc 1 (q - 1), ((k + 1 : ℕ) : ℝ)⁻¹ = ∑ j ∈ Finset.Icc 2 q, (j : ℝ)⁻¹ := by
      have h1 : Finset.Icc 1 (q - 1) = Finset.Ico 1 (q - 1 + 1) := rfl
      have h2 : Finset.Icc 2 q = Finset.Ico (1 + 1) (q - 1 + 1 + 1) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [h1, h2, ← Finset.sum_Ico_add (fun j : ℕ ↦ (j : ℝ)⁻¹) 1 (q - 1 + 1) 1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_comm k 1]
    rw [heq, hIcc_one, Finset.sum_insert hnot1, Nat.cast_one, inv_one, hshift]
    ring
  have hlog_le : Real.log (q : ℝ) - 1 ≤ ∑ k ∈ Finset.Icc 1 (q - 1), ((k + 1 : ℕ) : ℝ)⁻¹ := by
    rw [hharm_shift]
    have h1 : Real.log (q : ℝ) ≤ Real.log ((q + 1 : ℕ) : ℝ) := by
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast Nat.le_succ q
    have h2 : Real.log ((q + 1 : ℕ) : ℝ) ≤ (harmonic q : ℝ) := log_add_one_le_harmonic q
    linarith
  have hcoeff_nonneg : 0 ≤ (A.totient : ℝ) / (A : ℝ) := by positivity
  have hmul :
      ((A.totient : ℝ) / (A : ℝ)) * (Real.log (q : ℝ) - 1) ≤
        ((A.totient : ℝ) / (A : ℝ)) * ∑ k ∈ Finset.Icc 1 (q - 1), ((k + 1 : ℕ) : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_left hlog_le hcoeff_nonneg
  linarith

/- Section 5: Integer floor helper and double-sum interchange -/

theorem natFloor_int_eq_toNat (z : ℤ) : ⌊z⌋₊ = z.toNat := by
  by_cases hz : 0 ≤ z
  · rw [Nat.floor_eq_iff hz]
    exact ⟨by omega, by omega⟩
  · rw [Nat.floor_of_nonpos (by omega), Int.toNat_of_nonpos (by omega)]

theorem cast_natFloor_int_of_nonneg {z : ℤ} (hz : 0 ≤ z) : ((⌊z⌋₊ : ℕ) : ℤ) = z := by
  rw [natFloor_int_eq_toNat, Int.toNat_of_nonneg hz]

theorem sum_smallDivs_upper {A L N : ℕ} {b : ℤ} (hcop : Nat.Coprime A b.natAbs)
    (hLN : L ≤ N) (hposL : 1 ≤ (A : ℤ) * (L : ℤ) + b) :
    (∑ n ∈ Finset.Icc L N, (#(smallDivs ⌊(A : ℤ) * (n : ℤ) + b⌋₊) : ℝ)) ≤
      ((N + 1 - L : ℕ) : ℝ) * coprimeInvSum A (Nat.sqrt ⌊(A : ℤ) * (N : ℤ) + b⌋₊) +
        (Nat.sqrt ⌊(A : ℤ) * (N : ℤ) + b⌋₊ : ℝ) := by
  let m : ℕ → ℕ := fun n ↦ ⌊(A : ℤ) * (n : ℤ) + b⌋₊
  let D : ℕ := Nat.sqrt (m N)
  let Dset : Finset ℕ := (Finset.Icc 1 D).filter fun d ↦ Nat.Coprime d A
  have hm_cast : ∀ n ∈ Finset.Icc L N, ((m n : ℕ) : ℤ) = (A : ℤ) * (n : ℤ) + b ∧ 1 ≤ m n := by
    intro n hn
    have hnL : L ≤ n := (Finset.mem_Icc.mp hn).1
    have hnL_z : (L : ℤ) ≤ (n : ℤ) := by exact_mod_cast hnL
    have hA_nonneg : (0 : ℤ) ≤ (A : ℤ) := by positivity
    have hval_ge : 1 ≤ (A : ℤ) * (n : ℤ) + b := by nlinarith
    refine ⟨cast_natFloor_int_of_nonneg (by omega), ?_⟩
    show 1 ≤ ⌊(A : ℤ) * (n : ℤ) + b⌋₊
    rw [natFloor_int_eq_toNat]
    omega
  have hmem_Dset : ∀ n ∈ Finset.Icc L N, ∀ d ∈ smallDivs (m n),
      d ∈ Dset ∧ (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b := by
    intro n hn d hd
    rcases Finset.mem_Icc.mp hn with ⟨_, hnN⟩
    obtain ⟨hm_eq, hm1⟩ := hm_cast n hn
    obtain ⟨hmN_eq, _⟩ := hm_cast N (Finset.mem_Icc.mpr ⟨hLN, le_rfl⟩)
    simp only [smallDivs, Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdm, _⟩, hdsq⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm hm1
    have hmn_le : m n ≤ m N := by
      have hnN_z : (n : ℤ) ≤ (N : ℤ) := by exact_mod_cast hnN
      have hA_nonneg : (0 : ℤ) ≤ (A : ℤ) := by positivity
      have hle_z : ((m n : ℕ) : ℤ) ≤ ((m N : ℕ) : ℤ) := by
        rw [hm_eq, hmN_eq]
        nlinarith
      exact_mod_cast hle_z
    have hd_le_D : d ≤ D := Nat.le_sqrt.mpr (hdsq.trans hmn_le)
    have hdvd_z : (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b := by
      rw [← hm_eq]
      exact Int.natCast_dvd_natCast.mpr hdm
    have hdA : Nat.Coprime d A := coprime_of_dvd_linear hcop hdvd_z
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_le_D⟩, hdA⟩, hdvd_z⟩
  have hswap :
      (∑ n ∈ Finset.Icc L N, (#(smallDivs (m n)) : ℝ)) ≤
        ∑ d ∈ Dset,
          (#((Finset.Icc L N).filter fun n : ℕ ↦ (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b) : ℝ) := by
    norm_cast
    calc
      ∑ n ∈ Finset.Icc L N, #(smallDivs (m n))
          ≤ ∑ n ∈ Finset.Icc L N,
              #(Dset.filter fun d : ℕ ↦ (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b) := by
            refine Finset.sum_le_sum fun n hn ↦ Finset.card_le_card fun d hd ↦ ?_
            obtain ⟨h1, h2⟩ := hmem_Dset n hn d hd
            exact Finset.mem_filter.mpr ⟨h1, h2⟩
      _ = ∑ d ∈ Dset,
            #((Finset.Icc L N).filter fun n : ℕ ↦ (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b) := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
  have hbound :
      ∑ d ∈ Dset,
          (#((Finset.Icc L N).filter fun n : ℕ ↦ (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b) : ℝ) ≤
        ∑ d ∈ Dset, (((N + 1 - L : ℕ) : ℝ) / (d : ℝ) + 1) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    simp only [Dset, Finset.mem_filter, Finset.mem_Icc] at hd
    exact (card_Icc_dvd_linear_bounds hd.1.1 hd.2 hLN).2
  have hDset_card : (#Dset : ℝ) ≤ (D : ℝ) := by
    have hle : #Dset ≤ #(Finset.Icc 1 D) := Finset.card_le_card (Finset.filter_subset _ _)
    have hIcc : #(Finset.Icc 1 D) = D := by simp
    rw [hIcc] at hle
    exact_mod_cast hle
  have hsum_eval :
      ∑ d ∈ Dset, (((N + 1 - L : ℕ) : ℝ) / (d : ℝ) + 1) =
        ((N + 1 - L : ℕ) : ℝ) * coprimeInvSum A D + (#Dset : ℝ) := by
    rw [Finset.sum_add_distrib]
    simp only [div_eq_mul_inv, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  linarith

theorem sum_smallDivs_lower {A L N : ℕ} {b : ℤ}
    (hLN : L ≤ N) (hposL : 1 ≤ (A : ℤ) * (L : ℤ) + b) :
    ((N + 1 - L : ℕ) : ℝ) * coprimeInvSum A (Nat.sqrt ⌊(A : ℤ) * (L : ℤ) + b⌋₊) -
      (Nat.sqrt ⌊(A : ℤ) * (L : ℤ) + b⌋₊ : ℝ) ≤
      (∑ n ∈ Finset.Icc L N, (#(smallDivs ⌊(A : ℤ) * (n : ℤ) + b⌋₊) : ℝ)) := by
  let m : ℕ → ℕ := fun n ↦ ⌊(A : ℤ) * (n : ℤ) + b⌋₊
  let D : ℕ := Nat.sqrt (m L)
  let Dset : Finset ℕ := (Finset.Icc 1 D).filter fun d ↦ Nat.Coprime d A
  have hm_cast : ∀ n ∈ Finset.Icc L N, ((m n : ℕ) : ℤ) = (A : ℤ) * (n : ℤ) + b ∧ 1 ≤ m n := by
    intro n hn
    have hnL : L ≤ n := (Finset.mem_Icc.mp hn).1
    have hnL_z : (L : ℤ) ≤ (n : ℤ) := by exact_mod_cast hnL
    have hA_nonneg : (0 : ℤ) ≤ (A : ℤ) := by positivity
    have hval_ge : 1 ≤ (A : ℤ) * (n : ℤ) + b := by nlinarith
    refine ⟨cast_natFloor_int_of_nonneg (by omega), ?_⟩
    show 1 ≤ ⌊(A : ℤ) * (n : ℤ) + b⌋₊
    rw [natFloor_int_eq_toNat]
    omega
  have hmem_small : ∀ n ∈ Finset.Icc L N, ∀ d ∈ Dset,
      (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b → d ∈ smallDivs (m n) := by
    intro n hn d hd hdvd_z
    rcases Finset.mem_Icc.mp hn with ⟨hnL, _⟩
    obtain ⟨hm_eq, hm1⟩ := hm_cast n hn
    obtain ⟨hmL_eq, _⟩ := hm_cast L (Finset.mem_Icc.mpr ⟨le_rfl, hLN⟩)
    simp only [Dset, Finset.mem_filter, Finset.mem_Icc] at hd
    have hdm : d ∣ m n := by
      rw [← hm_eq] at hdvd_z
      exact Int.natCast_dvd_natCast.mp hdvd_z
    have hmL_le : m L ≤ m n := by
      have hnL_z : (L : ℤ) ≤ (n : ℤ) := by exact_mod_cast hnL
      have hA_nonneg : (0 : ℤ) ≤ (A : ℤ) := by positivity
      have hle_z : ((m L : ℕ) : ℤ) ≤ ((m n : ℕ) : ℤ) := by
        rw [hmL_eq, hm_eq]
        nlinarith
      exact_mod_cast hle_z
    have hdsq : d * d ≤ m n := (Nat.le_sqrt.mp hd.1.2).trans hmL_le
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdm, by omega⟩, hdsq⟩
  have hswap :
      ∑ d ∈ Dset,
          (#((Finset.Icc L N).filter fun n : ℕ ↦ (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b) : ℝ) ≤
        (∑ n ∈ Finset.Icc L N, (#(smallDivs (m n)) : ℝ)) := by
    norm_cast
    calc
      ∑ d ∈ Dset,
          #((Finset.Icc L N).filter fun n : ℕ ↦ (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b)
          = ∑ n ∈ Finset.Icc L N,
              #(Dset.filter fun d : ℕ ↦ (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b) := by
            simp_rw [Finset.card_filter]
            exact Finset.sum_comm
      _ ≤ ∑ n ∈ Finset.Icc L N, #(smallDivs (m n)) := by
        refine Finset.sum_le_sum fun n hn ↦ Finset.card_le_card fun d hd ↦ ?_
        simp only [Finset.mem_filter] at hd
        exact hmem_small n hn d hd.1 hd.2
  have hbound :
      ∑ d ∈ Dset, (((N + 1 - L : ℕ) : ℝ) / (d : ℝ) - 1) ≤
        ∑ d ∈ Dset,
          (#((Finset.Icc L N).filter fun n : ℕ ↦ (d : ℤ) ∣ (A : ℤ) * (n : ℤ) + b) : ℝ) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    simp only [Dset, Finset.mem_filter, Finset.mem_Icc] at hd
    exact (card_Icc_dvd_linear_bounds hd.1.1 hd.2 hLN).1
  have hDset_card : (#Dset : ℝ) ≤ (D : ℝ) := by
    have hle : #Dset ≤ #(Finset.Icc 1 D) := Finset.card_le_card (Finset.filter_subset _ _)
    have hIcc : #(Finset.Icc 1 D) = D := by simp
    rw [hIcc] at hle
    exact_mod_cast hle
  have hsum_eval :
      ∑ d ∈ Dset, (((N + 1 - L : ℕ) : ℝ) / (d : ℝ) - 1) =
        ((N + 1 - L : ℕ) : ℝ) * coprimeInvSum A D - (#Dset : ℝ) := by
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring_nf
    rfl
  linarith

/- Section 6: Real asymptotic helper limits and pointwise envelopes -/

theorem tendsto_inv_log_atTop : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop

theorem tendsto_log_log_div_log_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop

theorem tendsto_div_log_atTop : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
  have hzero : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hgt : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hzero, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    exact Set.mem_Ioi.mpr (div_pos (Real.log_pos hx) (by linarith))
  have hinv : Tendsto (fun x : ℝ ↦ (Real.log x / x)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hgt
  simpa [inv_div] using hinv

/-- Pointwise upper envelope for the degree-1 divisor sum. -/
theorem linear_pointwise_upper {f : ℤ[X]} {A : ℕ} {b : ℤ} (hA_pos : 1 ≤ A)
    (hcop : Nat.Coprime A b.natAbs) (heval : ∀ z : ℤ, f.eval z = (A : ℤ) * z + b) {x : ℝ}
    (hx_ge : ((b.natAbs + 2 + 16 * A ^ 2 + 4 : ℕ) : ℝ) ≤ x) (hx_exp : Real.exp 2 ≤ x) :
    (∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)) / (x * Real.log x) ≤
      ((A.totient : ℝ) / (A : ℝ)) +
        ((∑ n ∈ Finset.Ico 0 (b.natAbs + 2), (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)) +
          2 * (A : ℝ) * x +
          (2 + Real.log ((A + b.natAbs + 1 : ℕ) : ℝ)) * ((A.totient : ℝ) / (A : ℝ)) * x +
          2 * Real.sqrt ((A + b.natAbs + 1 : ℕ) : ℝ) * Real.sqrt x) / (x * Real.log x) := by
  let c : ℝ := (A.totient : ℝ) / (A : ℝ)
  let N₀ : ℕ := b.natAbs + 2
  let C₀ : ℝ := ∑ n ∈ Finset.Ico 0 N₀, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)
  let K : ℝ := ((A + b.natAbs + 1 : ℕ) : ℝ)
  have hc_nonneg : 0 ≤ c := by positivity
  have hx_ge1 : 1 ≤ x := by
    have h1 : (1 : ℝ) ≤ ((b.natAbs + 2 + 16 * A ^ 2 + 4 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ b.natAbs + 2 + 16 * A ^ 2 + 4)
    linarith
  have hx_pos : 0 < x := by linarith
  have hlog_ge2 : 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 2) hx_exp
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log x := by linarith
  have hxlog_pos : 0 < x * Real.log x := mul_pos hx_pos hlog_pos
  let N : ℕ := ⌊x⌋₊
  have hN_ge_N0 : N₀ + 16 * A ^ 2 + 4 ≤ N := Nat.le_floor hx_ge
  have hN0_le_N : N₀ ≤ N := by omega
  have hb_abs : -|b| ≤ b := neg_abs_le b
  have hb_le : b ≤ |b| := le_abs_self b
  have hA_z : (1 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA_pos
  have hposN0 : 1 ≤ (A : ℤ) * (N₀ : ℤ) + b := by
    have hN0_z : (N₀ : ℤ) = |b| + 2 := by dsimp [N₀]; push_cast; rfl
    nlinarith
  have hIic_split : Finset.Iic N = Finset.Ico 0 N₀ ∪ Finset.Icc N₀ N := by
    ext n
    simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hIic_disj : Disjoint (Finset.Ico 0 N₀) (Finset.Icc N₀ N) := by
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hn₁ hn₂
    omega
  have hsum_split :
      ∑ n ≤ N, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ) =
        C₀ + ∑ n ∈ Finset.Icc N₀ N, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ) := by
    rw [hIic_split, Finset.sum_union hIic_disj]
  have hsigma_le :
      ∑ n ∈ Finset.Icc N₀ N, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ) ≤
        2 * ∑ n ∈ Finset.Icc N₀ N, (#(smallDivs ⌊(A : ℤ) * (n : ℤ) + b⌋₊) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [heval]
    exact_mod_cast sigma_zero_le_two_mul_smallDivs ⌊(A : ℤ) * (n : ℤ) + b⌋₊
  let mN : ℕ := ⌊(A : ℤ) * (N : ℤ) + b⌋₊
  let D_hi : ℕ := Nat.sqrt mN
  have hdbl_hi := sum_smallDivs_upper (A := A) (b := b) hcop hN0_le_N hposN0
  have hcop_hi := coprimeInvSum_upper (Y := D_hi) hA_pos
  have hN_ge_z : |b| + 2 + 16 * (A : ℤ) ^ 2 + 4 ≤ (N : ℤ) := by
    have h1 : ((N₀ + 16 * A ^ 2 + 4 : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN_ge_N0
    dsimp [N₀] at h1
    push_cast at h1
    linarith
  have hmN_int : ((mN : ℕ) : ℤ) = (A : ℤ) * (N : ℤ) + b :=
    cast_natFloor_int_of_nonneg (by nlinarith)
  have hmN_ge_4A2 : 4 * A ^ 2 ≤ mN := by
    have hz : ((4 * A ^ 2 : ℕ) : ℤ) ≤ ((mN : ℕ) : ℤ) := by
      rw [hmN_int]
      push_cast
      nlinarith
    exact_mod_cast hz
  have hD_hi_ge_2A : 2 * A ≤ D_hi := Nat.le_sqrt.mpr (by nlinarith)
  have hq_hi_pos : 1 ≤ D_hi / A := by
    have hdiv : (2 * A) / A ≤ D_hi / A := Nat.div_le_div_right hD_hi_ge_2A
    rw [Nat.mul_div_cancel _ (by omega : 0 < A)] at hdiv
    omega
  have hD_hi_le : (D_hi : ℝ) ≤ Real.sqrt (K * x) := by
    have hN1_z : (1 : ℤ) ≤ (N : ℤ) := by omega
    have hmN_le_KN : mN ≤ (A + b.natAbs + 1) * N := by
      have hz : ((mN : ℕ) : ℤ) ≤ (((A + b.natAbs + 1) * N : ℕ) : ℤ) := by
        rw [hmN_int]
        push_cast
        nlinarith
      exact_mod_cast hz
    have hmN_real : (mN : ℝ) ≤ K * x := by
      have hcast : (mN : ℝ) ≤ K * (N : ℝ) := by
        have h1 : (mN : ℝ) ≤ (((A + b.natAbs + 1) * N : ℕ) : ℝ) := by exact_mod_cast hmN_le_KN
        dsimp [K]
        push_cast at h1 ⊢
        exact h1
      have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
      have hK0 : 0 ≤ K := by positivity
      nlinarith
    have hD_sq : (D_hi : ℝ) ^ 2 ≤ K * x := by
      have hnat : D_hi * D_hi ≤ mN := Nat.sqrt_le mN
      have hcast : ((D_hi * D_hi : ℕ) : ℝ) ≤ (mN : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      nlinarith
    have hnonneg : 0 ≤ (D_hi : ℝ) := by positivity
    simpa [Real.sqrt_sq hnonneg] using Real.sqrt_le_sqrt hD_sq
  have hq_hi_le_D : ((D_hi / A : ℕ) : ℝ) ≤ Real.sqrt (K * x) := by
    have h1 : D_hi / A ≤ D_hi := Nat.div_le_self D_hi A
    exact (by exact_mod_cast h1 : ((D_hi / A : ℕ) : ℝ) ≤ (D_hi : ℝ)).trans hD_hi_le
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hlog_q_hi :
      Real.log ((D_hi / A : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * Real.log K + (1 / 2 : ℝ) * Real.log x := by
    have hq_rpos : (0 : ℝ) < ((D_hi / A : ℕ) : ℝ) := by exact_mod_cast hq_hi_pos
    have h1 : Real.log ((D_hi / A : ℕ) : ℝ) ≤ Real.log (Real.sqrt (K * x)) :=
      Real.log_le_log hq_rpos hq_hi_le_D
    have hKx_pos : 0 < K * x := mul_pos hK_pos hx_pos
    rw [Real.log_sqrt hKx_pos.le, Real.log_mul hK_pos.ne' hx_pos.ne'] at h1
    linarith
  have hNN0_le_x : ((N + 1 - N₀ : ℕ) : ℝ) ≤ x := by
    have h1 : N + 1 - N₀ ≤ N := by omega
    exact (by exact_mod_cast h1 : ((N + 1 - N₀ : ℕ) : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le hx_pos.le)
  have hcop_hi_nonneg : 0 ≤ coprimeInvSum A D_hi :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hcop_hi' :
      coprimeInvSum A D_hi ≤
        (A : ℝ) + c * (1 + (1 / 2 : ℝ) * Real.log K + (1 / 2 : ℝ) * Real.log x) := by
    have hmul :
        c * (1 + Real.log ((D_hi / A : ℕ) : ℝ)) ≤
          c * (1 + (1 / 2 : ℝ) * Real.log K + (1 / 2 : ℝ) * Real.log x) :=
      mul_le_mul_of_nonneg_left (by linarith) hc_nonneg
    linarith
  have hprod_hi :
      ((N + 1 - N₀ : ℕ) : ℝ) * coprimeInvSum A D_hi ≤
        x * ((A : ℝ) + c * (1 + (1 / 2 : ℝ) * Real.log K + (1 / 2 : ℝ) * Real.log x)) := by
    calc
      ((N + 1 - N₀ : ℕ) : ℝ) * coprimeInvSum A D_hi
          ≤ x * coprimeInvSum A D_hi :=
            mul_le_mul_of_nonneg_right hNN0_le_x hcop_hi_nonneg
      _ ≤ x * ((A : ℝ) + c * (1 + (1 / 2 : ℝ) * Real.log K + (1 / 2 : ℝ) * Real.log x)) :=
        mul_le_mul_of_nonneg_left hcop_hi' hx_pos.le
  have hD_hi_split : (D_hi : ℝ) ≤ Real.sqrt K * Real.sqrt x := by
    rwa [Real.sqrt_mul hK_pos.le] at hD_hi_le
  have htotal_hi :
      ∑ n ≤ N, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ) ≤
        c * (x * Real.log x) +
          (C₀ + 2 * (A : ℝ) * x + (2 + Real.log K) * c * x + 2 * Real.sqrt K * Real.sqrt x) := by
    linarith
  rw [div_le_iff₀ hxlog_pos]
  have hrhs_eq :
      (c + (C₀ + 2 * (A : ℝ) * x + (2 + Real.log K) * c * x +
        2 * Real.sqrt K * Real.sqrt x) / (x * Real.log x)) * (x * Real.log x) =
      c * (x * Real.log x) +
        (C₀ + 2 * (A : ℝ) * x + (2 + Real.log K) * c * x + 2 * Real.sqrt K * Real.sqrt x) := by
    have hne : x * Real.log x ≠ 0 := hxlog_pos.ne'
    field_simp [hne]
  change (∑ n ≤ N, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)) ≤
    (c + (C₀ + 2 * (A : ℝ) * x + (2 + Real.log K) * c * x +
      2 * Real.sqrt K * Real.sqrt x) / (x * Real.log x)) * (x * Real.log x)
  linarith

/-- Auxiliary bounds on `D_lo = Nat.sqrt ⌊A * ⌊x / log x⌋₊ + b⌋₊` for `linear_pointwise_lower`. -/
theorem linear_D_lo_estimates {A : ℕ} {b : ℤ} (hA_pos : 1 ≤ A) {x : ℝ}
    (hx_div : ((2 * b.natAbs + 32 * A ^ 3 + 16 : ℕ) : ℝ) ≤ x / Real.log x)
    (hx_ge1 : 1 ≤ x) (hlog_ge2 : 2 ≤ Real.log x) :
    let L : ℕ := ⌊x / Real.log x⌋₊
    let D_lo : ℕ := Nat.sqrt ⌊(A : ℤ) * (L : ℤ) + b⌋₊
    let Llog : ℝ := Real.log (Real.sqrt (x / (2 * Real.log x)) / (2 * (A : ℝ)))
    2 * A ≤ D_lo ∧
      0 ≤ Llog ∧
      Llog ≤ Real.log ((D_lo / A : ℕ) : ℝ) ∧
      (D_lo : ℝ) ≤ Real.sqrt ((A + b.natAbs + 1 : ℕ) : ℝ) * x := by
  intro L D_lo Llog
  let K : ℝ := ((A + b.natAbs + 1 : ℕ) : ℝ)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := by linarith
  have hdiv_le_x : x / Real.log x ≤ x := div_le_self hx_pos.le (by linarith)
  have hL_big : 2 * b.natAbs + 32 * A ^ 3 + 16 ≤ L := Nat.le_floor hx_div
  have hb_abs : -|b| ≤ b := neg_abs_le b
  have hb_le : b ≤ |b| := le_abs_self b
  have hA_z : (1 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA_pos
  have hA3_ge1 : (1 : ℤ) ≤ (A : ℤ) ^ 3 := one_le_pow₀ hA_z
  have hL_big_z : 2 * |b| + 32 * (A : ℤ) ^ 3 + 16 ≤ (L : ℤ) := by
    have h1 : ((2 * b.natAbs + 32 * A ^ 3 + 16 : ℕ) : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL_big
    push_cast at h1
    linarith
  have hposL : 1 ≤ (A : ℤ) * (L : ℤ) + b := by
    have h0 : 0 ≤ |b| := abs_nonneg b
    nlinarith
  let mL : ℕ := ⌊(A : ℤ) * (L : ℤ) + b⌋₊
  have hmL_int : ((mL : ℕ) : ℤ) = (A : ℤ) * (L : ℤ) + b :=
    cast_natFloor_int_of_nonneg (by omega)
  have hmL_real : x / (2 * Real.log x) ≤ (mL : ℝ) := by
    have hb_le_L : b.natAbs ≤ L := by omega
    have hmL_ge_L : L - b.natAbs ≤ mL := by
      have hz : ((L - b.natAbs : ℕ) : ℤ) ≤ ((mL : ℕ) : ℤ) := by
        rw [Nat.cast_sub hb_le_L, hmL_int, Int.natCast_natAbs]
        nlinarith
      exact_mod_cast hz
    have hL_gt : x / Real.log x - 1 < (L : ℝ) := Nat.sub_one_lt_floor (x / Real.log x)
    have hmL_cast : (L : ℝ) - (b.natAbs : ℝ) ≤ (mL : ℝ) := by
      have h1 : ((L - b.natAbs : ℕ) : ℝ) ≤ (mL : ℝ) := by exact_mod_cast hmL_ge_L
      rwa [Nat.cast_sub hb_le_L] at h1
    have hdiv_ge : 2 * ((b.natAbs : ℝ) + 1) ≤ x / Real.log x := by
      have hnat : 2 * (b.natAbs + 1) ≤ 2 * b.natAbs + 32 * A ^ 3 + 16 := by omega
      have hcast : ((2 * (b.natAbs + 1) : ℕ) : ℝ) ≤
          ((2 * b.natAbs + 32 * A ^ 3 + 16 : ℕ) : ℝ) := by exact_mod_cast hnat
      have h1 := hcast.trans hx_div
      push_cast at h1
      exact h1
    have hhalf : x / (2 * Real.log x) = (x / Real.log x) / 2 := by ring
    linarith
  have hmL_ge_16A3 : 16 * A ^ 3 ≤ mL := by
    have h0 : 0 ≤ |b| := abs_nonneg b
    have hz : ((16 * A ^ 3 : ℕ) : ℤ) ≤ ((mL : ℕ) : ℤ) := by
      rw [hmL_int]
      push_cast
      nlinarith
    exact_mod_cast hz
  have hA2_le_A3 : A ^ 2 ≤ A ^ 3 := Nat.pow_le_pow_right hA_pos (by omega)
  have hD_lo_ge_4A : 4 * A ≤ D_lo := Nat.le_sqrt.mpr (by nlinarith)
  have hq_lo_real :
      Real.sqrt (x / (2 * Real.log x)) / (2 * (A : ℝ)) ≤ ((D_lo / A : ℕ) : ℝ) := by
    let q_lo : ℕ := D_lo / A
    have hq_ge4 : 4 ≤ q_lo := by
      have hdiv : (4 * A) / A ≤ D_lo / A := Nat.div_le_div_right hD_lo_ge_4A
      rwa [Nat.mul_div_cancel _ (by omega : 0 < A)] at hdiv
    have hD_lt : D_lo < (q_lo + 1) * A := by
      simpa [q_lo, mul_comm] using Nat.lt_mul_div_succ D_lo (by omega : 0 < A)
    have hmL_lt_sq : mL < (D_lo + 1) * (D_lo + 1) := Nat.lt_succ_sqrt mL
    have hmL_le_4qA : (mL : ℝ) ≤ (2 * (q_lo : ℝ) * (A : ℝ)) ^ 2 := by
      have hnat : mL ≤ (2 * q_lo * A) * (2 * q_lo * A) := by nlinarith
      have hcast : (mL : ℝ) ≤ (((2 * q_lo * A) * (2 * q_lo * A) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      nlinarith
    have hsqrt_le : Real.sqrt (x / (2 * Real.log x)) ≤ 2 * (q_lo : ℝ) * (A : ℝ) := by
      have h1 : x / (2 * Real.log x) ≤ (2 * (q_lo : ℝ) * (A : ℝ)) ^ 2 :=
        hmL_real.trans hmL_le_4qA
      have hnonneg : 0 ≤ 2 * (q_lo : ℝ) * (A : ℝ) := by positivity
      have hs := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq hnonneg] at hs
    have h2A_pos : 0 < 2 * (A : ℝ) := by positivity
    rw [div_le_iff₀ h2A_pos]
    have hmul_eq : 2 * (q_lo : ℝ) * (A : ℝ) = ((D_lo / A : ℕ) : ℝ) * (2 * (A : ℝ)) := by
      dsimp [q_lo]
      ring
    rwa [hmul_eq] at hsqrt_le
  have harg_ge1 : 1 ≤ Real.sqrt (x / (2 * Real.log x)) / (2 * (A : ℝ)) := by
    have h8A2 : 8 * (A : ℝ) ^ 2 ≤ x / Real.log x := by
      have hnat : 8 * A ^ 2 ≤ 2 * b.natAbs + 32 * A ^ 3 + 16 := by omega
      have hcast : ((8 * A ^ 2 : ℕ) : ℝ) ≤ ((2 * b.natAbs + 32 * A ^ 3 + 16 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have h1 := hcast.trans hx_div
      push_cast at h1
      exact h1
    have hhalf : x / (2 * Real.log x) = (x / Real.log x) / 2 := by ring
    have hsq2A : (2 * (A : ℝ)) ^ 2 = 4 * (A : ℝ) ^ 2 := by ring
    have h4A2 : (2 * (A : ℝ)) ^ 2 ≤ x / (2 * Real.log x) := by
      linarith [hhalf, hsq2A, h8A2]
    have hnonneg : 0 ≤ 2 * (A : ℝ) := by positivity
    have hsqrt : 2 * (A : ℝ) ≤ Real.sqrt (x / (2 * Real.log x)) := by
      have hs := Real.sqrt_le_sqrt h4A2
      rwa [Real.sqrt_sq hnonneg] at hs
    have h2A_pos : 0 < 2 * (A : ℝ) := by positivity
    exact (one_le_div h2A_pos).mpr hsqrt
  have hD_lo_le_x : (D_lo : ℝ) ≤ Real.sqrt K * x := by
    have hL1_z : (1 : ℤ) ≤ (L : ℤ) := by omega
    have hmL_le_KL : mL ≤ (A + b.natAbs + 1) * L := by
      have hz : ((mL : ℕ) : ℤ) ≤ (((A + b.natAbs + 1) * L : ℕ) : ℤ) := by
        rw [hmL_int]
        push_cast
        nlinarith
      exact_mod_cast hz
    have hmL_le_Kx2 : (mL : ℝ) ≤ K * x ^ 2 := by
      have h1 : (mL : ℝ) ≤ (((A + b.natAbs + 1) * L : ℕ) : ℝ) := by exact_mod_cast hmL_le_KL
      rw [Nat.cast_mul] at h1
      have hL_le_x : (L : ℝ) ≤ x := (Nat.floor_le (by positivity)).trans hdiv_le_x
      have hKx_le : K * (L : ℝ) ≤ K * x ^ 2 := by
        have hx_le_sq : (L : ℝ) ≤ x ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left hx_le_sq hK_pos.le
      exact h1.trans hKx_le
    have hD_sq : (D_lo : ℝ) ^ 2 ≤ (Real.sqrt K * x) ^ 2 := by
      have hnat : D_lo * D_lo ≤ mL := Nat.sqrt_le mL
      have hcast : ((D_lo * D_lo : ℕ) : ℝ) ≤ (mL : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      have hK_sq : (Real.sqrt K * x) ^ 2 = K * x ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hK_pos.le]
      linarith
    have hnonneg_lhs : 0 ≤ (D_lo : ℝ) := by positivity
    have hnonneg_rhs : 0 ≤ Real.sqrt K * x := by positivity
    have hsq := Real.sqrt_le_sqrt hD_sq
    rwa [Real.sqrt_sq hnonneg_lhs, Real.sqrt_sq hnonneg_rhs] at hsq
  exact ⟨by omega, Real.log_nonneg harg_ge1, Real.log_le_log (by linarith) hq_lo_real, hD_lo_le_x⟩

/-- Pointwise lower envelope for the degree-1 divisor sum. -/
theorem linear_pointwise_lower {f : ℤ[X]} {A : ℕ} {b : ℤ} (hA_pos : 1 ≤ A)
    (heval : ∀ z : ℤ, f.eval z = (A : ℤ) * z + b) {x : ℝ}
    (hx_div : ((2 * b.natAbs + 32 * A ^ 3 + 16 : ℕ) : ℝ) ≤ x / Real.log x)
    (hx_ge : ((b.natAbs + 2 + 16 : ℕ) : ℝ) ≤ x) (hx_exp : Real.exp 2 ≤ x) :
    (1 - 2 * (Real.log x)⁻¹) * ((A.totient : ℝ) / (A : ℝ)) *
        (1 - Real.log (Real.log x) / Real.log x -
          (3 * Real.log 2 + 2 * Real.log (A : ℝ)) * (Real.log x)⁻¹) -
      (4 * ((A.totient : ℝ) / (A : ℝ)) +
        2 * Real.sqrt ((A + b.natAbs + 1 : ℕ) : ℝ) + 3) * (Real.log x)⁻¹ ≤
      (∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)) / (x * Real.log x) := by
  let c : ℝ := (A.totient : ℝ) / (A : ℝ)
  let K : ℝ := ((A + b.natAbs + 1 : ℕ) : ℝ)
  have hc_nonneg : 0 ≤ c := by positivity
  have hx_ge1 : 1 ≤ x := by
    have h1 : (1 : ℝ) ≤ ((b.natAbs + 2 + 16 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ b.natAbs + 2 + 16)
    linarith
  have hx_pos : 0 < x := by linarith
  have hlog_ge2 : 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 2) hx_exp
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log x := by linarith
  have hxlog_pos : 0 < x * Real.log x := mul_pos hx_pos hlog_pos
  let N : ℕ := ⌊x⌋₊
  let L : ℕ := ⌊x / Real.log x⌋₊
  have hL_big : 2 * b.natAbs + 32 * A ^ 3 + 16 ≤ L := Nat.le_floor hx_div
  have hdiv_le_x : x / Real.log x ≤ x := div_le_self hx_pos.le (by linarith)
  have hLN : L ≤ N := Nat.floor_mono hdiv_le_x
  have hb_abs : -|b| ≤ b := neg_abs_le b
  have hA_z : (1 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA_pos
  have hA3_ge1 : (1 : ℤ) ≤ (A : ℤ) ^ 3 := one_le_pow₀ hA_z
  have hL_big_z : 2 * |b| + 32 * (A : ℤ) ^ 3 + 16 ≤ (L : ℤ) := by
    have h1 : ((2 * b.natAbs + 32 * A ^ 3 + 16 : ℕ) : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL_big
    push_cast at h1
    linarith
  have hposL : 1 ≤ (A : ℤ) * (L : ℤ) + b := by
    have h0 : 0 ≤ |b| := abs_nonneg b
    nlinarith
  have hsub_Icc : Finset.Icc L N ⊆ Finset.Iic N := fun n hn ↦
    Finset.mem_Iic.mpr (Finset.mem_Icc.mp hn).2
  have hsum_ge_Icc :
      ∑ n ∈ Finset.Icc L N, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ) ≤
        ∑ n ≤ N, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity
  have hsigma_ge :
      2 * (∑ n ∈ Finset.Icc L N, (#(smallDivs ⌊(A : ℤ) * (n : ℤ) + b⌋₊) : ℝ)) -
        ((N + 1 : ℕ) : ℝ) ≤
      ∑ n ∈ Finset.Icc L N, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ) := by
    have hterm : ∀ n ∈ Finset.Icc L N,
        2 * (#(smallDivs ⌊(A : ℤ) * (n : ℤ) + b⌋₊) : ℝ) - 1 ≤
          (σ 0 ⌊f.eval ↑n⌋₊ : ℝ) := by
      intro n hn
      rw [heval]
      have hnL_z : (L : ℤ) ≤ (n : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hval_ge : 1 ≤ (A : ℤ) * (n : ℤ) + b := by nlinarith
      have hm1 : 1 ≤ ⌊(A : ℤ) * (n : ℤ) + b⌋₊ := by
        rw [natFloor_int_eq_toNat]
        omega
      have hnat := two_mul_smallDivs_le_sigma_zero_add_one hm1
      have hreal : (2 * #(smallDivs ⌊(A : ℤ) * (n : ℤ) + b⌋₊) : ℝ) ≤
          (σ 0 ⌊(A : ℤ) * (n : ℤ) + b⌋₊ + 1 : ℕ) := by exact_mod_cast hnat
      push_cast at hreal
      linarith
    have hsum_term := Finset.sum_le_sum hterm
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Icc, nsmul_eq_mul, mul_one] at hsum_term
    have hcard_le : ((N + 1 - L : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (N + 1) L
    linarith
  let D_lo : ℕ := Nat.sqrt ⌊(A : ℤ) * (L : ℤ) + b⌋₊
  let Llog : ℝ := Real.log (Real.sqrt (x / (2 * Real.log x)) / (2 * (A : ℝ)))
  obtain ⟨h2A_le_D, hlog_arg_nonneg, hlog_q_lo, hD_lo_le_x⟩ :=
    linear_D_lo_estimates hA_pos hx_div hx_ge1 hlog_ge2
  have hdbl_lo := sum_smallDivs_lower (A := A) (b := b) hLN hposL
  have hcop_lo := coprimeInvSum_lower hA_pos h2A_le_D
  have hexpand :
      Llog = (1 / 2 : ℝ) * Real.log x - (1 / 2 : ℝ) * Real.log (Real.log x) -
        ((3 / 2 : ℝ) * Real.log 2 + Real.log (A : ℝ)) := by
    dsimp [Llog]
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hA_rpos : (0 : ℝ) < (A : ℝ) := by positivity
    have hdiv_pos : 0 < x / (2 * Real.log x) := by positivity
    rw [Real.log_div (Real.sqrt_pos.mpr hdiv_pos).ne' (by positivity),
      Real.log_sqrt hdiv_pos.le,
      Real.log_div hx_pos.ne' (by positivity),
      Real.log_mul h2pos.ne' hlog_pos.ne',
      Real.log_mul h2pos.ne' hA_rpos.ne']
    ring
  have hNL_lo : x * (1 - 2 * (Real.log x)⁻¹) ≤ ((N + 1 - L : ℕ) : ℝ) := by
    have hcast : ((N + 1 - L : ℕ) : ℝ) = (N : ℝ) + 1 - (L : ℝ) := by
      rw [Nat.cast_sub (by omega : L ≤ N + 1)]
      push_cast
      ring
    have hN_gt : x - 1 < (N : ℝ) := Nat.sub_one_lt_floor x
    have hL_le : (L : ℝ) ≤ x / Real.log x := Nat.floor_le (by positivity)
    have h1 : x * (1 - 2 * (Real.log x)⁻¹) = x - 2 * (x / Real.log x) := by
      rw [div_eq_mul_inv]
      ring
    have hdiv_pos2 : 0 ≤ x / Real.log x := by positivity
    linarith
  have hNL_hi : ((N + 1 - L : ℕ) : ℝ) ≤ 2 * x := by
    have h1 : ((N + 1 - L : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (N + 1) L
    push_cast at h1
    have hN_le : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
    linarith
  have hprod_lo :
      2 * (x * (1 - 2 * (Real.log x)⁻¹)) * (c * Llog) -
        (4 * c + 2 * Real.sqrt K + 3) * x ≤
      ∑ n ≤ N, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ) := by
    have hcop_lo' : c * Llog - c ≤ coprimeInvSum A D_lo := by
      have : c * (Llog - 1) ≤ c * (Real.log ((D_lo / A : ℕ) : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hc_nonneg
      linarith
    have hNL_nonneg : 0 ≤ ((N + 1 - L : ℕ) : ℝ) := by positivity
    have hmul1 :
        ((N + 1 - L : ℕ) : ℝ) * (c * Llog - c) ≤
          ((N + 1 - L : ℕ) : ℝ) * coprimeInvSum A D_lo :=
      mul_le_mul_of_nonneg_left hcop_lo' hNL_nonneg
    have hmul2 :
        (x * (1 - 2 * (Real.log x)⁻¹)) * (c * Llog) ≤
          ((N + 1 - L : ℕ) : ℝ) * (c * Llog) :=
      mul_le_mul_of_nonneg_right hNL_lo (mul_nonneg hc_nonneg hlog_arg_nonneg)
    have hcNL : ((N + 1 - L : ℕ) : ℝ) * c ≤ 2 * c * x := by nlinarith
    have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * x := by
      have hN_le : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
      push_cast
      linarith
    linarith
  rw [le_div_iff₀ hxlog_pos]
  have hlhs_eq :
      ((1 - 2 * (Real.log x)⁻¹) * c *
        (1 - Real.log (Real.log x) / Real.log x -
          (3 * Real.log 2 + 2 * Real.log (A : ℝ)) * (Real.log x)⁻¹) -
        (4 * c + 2 * Real.sqrt K + 3) * (Real.log x)⁻¹) * (x * Real.log x) =
      2 * (x * (1 - 2 * (Real.log x)⁻¹)) * (c * Llog) -
        (4 * c + 2 * Real.sqrt K + 3) * x := by
    have hlog_ne : Real.log x ≠ 0 := hlog_pos.ne'
    have hLlog_eq : 2 * Llog = Real.log x - Real.log (Real.log x) -
        (3 * Real.log 2 + 2 * Real.log (A : ℝ)) := by linarith [hexpand]
    calc
      ((1 - 2 * (Real.log x)⁻¹) * c *
          (1 - Real.log (Real.log x) / Real.log x -
            (3 * Real.log 2 + 2 * Real.log (A : ℝ)) * (Real.log x)⁻¹) -
          (4 * c + 2 * Real.sqrt K + 3) * (Real.log x)⁻¹) * (x * Real.log x)
          = (x * (1 - 2 * (Real.log x)⁻¹)) * c *
              (Real.log x - Real.log (Real.log x) -
                (3 * Real.log 2 + 2 * Real.log (A : ℝ))) -
            (4 * c + 2 * Real.sqrt K + 3) * x := by
            field_simp [hlog_ne]
      _ = 2 * (x * (1 - 2 * (Real.log x)⁻¹)) * (c * Llog) -
            (4 * c + 2 * Real.sqrt K + 3) * x := by
            rw [← hLlog_eq]
            ring
  change ((1 - 2 * (Real.log x)⁻¹) * c *
      (1 - Real.log (Real.log x) / Real.log x -
        (3 * Real.log 2 + 2 * Real.log (A : ℝ)) * (Real.log x)⁻¹) -
      (4 * c + 2 * Real.sqrt K + 3) * (Real.log x)⁻¹) * (x * Real.log x) ≤
    ∑ n ≤ N, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)
  linarith

/-- Complete proof of `Erdos975.erdos_975` for all degree-1 polynomials `f : ℤ[X]`. -/
theorem erdos_975_of_natDegree_eq_one (f : ℤ[X]) (hf1 : f.natDegree = 1)
    (hf_irr : Irreducible f) (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ),
      Tendsto (fun x : ℝ ↦ (∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)) / (x * Real.log x))
        atTop (𝓝 c) := by
  obtain ⟨A, b, hA_pos, hcop, heval⟩ := linear_decomp hf1 hf_irr hf_pos
  let c : ℝ := (A.totient : ℝ) / (A : ℝ)
  have htot_pos : 0 < A.totient := Nat.totient_pos.mpr (by omega)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, ?_⟩
  let C₀ : ℝ := ∑ n ∈ Finset.Ico 0 (b.natAbs + 2), (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)
  let K : ℝ := ((A + b.natAbs + 1 : ℕ) : ℝ)
  have hlim_U : Tendsto (fun x : ℝ ↦
      c + (C₀ + 2 * (A : ℝ) * x + (2 + Real.log K) * c * x + 2 * Real.sqrt K * Real.sqrt x) /
        (x * Real.log x)) atTop (𝓝 c) := by
    suffices herr : Tendsto (fun x : ℝ ↦
        (C₀ + 2 * (A : ℝ) * x + (2 + Real.log K) * c * x + 2 * Real.sqrt K * Real.sqrt x) /
          (x * Real.log x)) atTop (𝓝 0) by
      simpa using tendsto_const_nhds.add herr
    have hrewrite : ∀ᶠ x : ℝ in atTop,
        C₀ * x⁻¹ * (Real.log x)⁻¹ + (2 * (A : ℝ) + (2 + Real.log K) * c) * (Real.log x)⁻¹ +
          2 * Real.sqrt K * (Real.sqrt x / x) * (Real.log x)⁻¹ =
        (C₀ + 2 * (A : ℝ) * x + (2 + Real.log K) * c * x + 2 * Real.sqrt K * Real.sqrt x) /
          (x * Real.log x) := by
      filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with x hx
      have hx0 : x ≠ 0 := by linarith
      have hlog0 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
      field_simp
      ring
    refine Tendsto.congr' hrewrite ?_
    have hsqrt_div : Tendsto (fun x : ℝ ↦ Real.sqrt x / x) atTop (𝓝 0) := by
      have heq : ∀ᶠ x : ℝ in atTop, (Real.sqrt x)⁻¹ = Real.sqrt x / x := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
        rw [inv_eq_one_div, div_eq_div_iff hs hx.ne', one_mul, Real.mul_self_sqrt hx.le]
      exact Tendsto.congr' heq (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
    have ht1 : Tendsto (fun x : ℝ ↦ C₀ * x⁻¹ * (Real.log x)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul tendsto_inv_atTop_zero).mul tendsto_inv_log_atTop
    have ht2 :
        Tendsto (fun x : ℝ ↦ (2 * (A : ℝ) + (2 + Real.log K) * c) * (Real.log x)⁻¹)
          atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul tendsto_inv_log_atTop
    have ht3 :
        Tendsto (fun x : ℝ ↦ 2 * Real.sqrt K * (Real.sqrt x / x) * (Real.log x)⁻¹)
          atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hsqrt_div).mul tendsto_inv_log_atTop
    simpa using (ht1.add ht2).add ht3
  have hlim_L : Tendsto (fun x : ℝ ↦
      (1 - 2 * (Real.log x)⁻¹) * c *
        (1 - (Real.log (Real.log x) / Real.log x) -
          (3 * Real.log 2 + 2 * Real.log (A : ℝ)) * (Real.log x)⁻¹) -
      (4 * c + 2 * Real.sqrt K + 3) * (Real.log x)⁻¹) atTop (𝓝 c) := by
    have hf1 : Tendsto (fun x : ℝ ↦ 1 - 2 * (Real.log x)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_log_atTop)
    have hf3 : Tendsto (fun x : ℝ ↦
        1 - (Real.log (Real.log x) / Real.log x) -
          (3 * Real.log 2 + 2 * Real.log (A : ℝ)) * (Real.log x)⁻¹) atTop (𝓝 1) := by
      have ha : Tendsto (fun x : ℝ ↦ 1 - Real.log (Real.log x) / Real.log x) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub tendsto_log_log_div_log_atTop
      have hb : Tendsto (fun x : ℝ ↦
          (3 * Real.log 2 + 2 * Real.log (A : ℝ)) * (Real.log x)⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul tendsto_inv_log_atTop
      simpa using ha.sub hb
    have hprod : Tendsto (fun x : ℝ ↦
        (1 - 2 * (Real.log x)⁻¹) * c *
          (1 - (Real.log (Real.log x) / Real.log x) -
            (3 * Real.log 2 + 2 * Real.log (A : ℝ)) * (Real.log x)⁻¹)) atTop (𝓝 c) := by
      simpa using (hf1.mul tendsto_const_nhds).mul hf3
    have herr :
        Tendsto (fun x : ℝ ↦ (4 * c + 2 * Real.sqrt K + 3) * (Real.log x)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul tendsto_inv_log_atTop
    simpa using hprod.sub herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_L hlim_U ?_ ?_
  · filter_upwards [tendsto_div_log_atTop.eventually_ge_atTop
        ((2 * b.natAbs + 32 * A ^ 3 + 16 : ℕ) : ℝ),
      Filter.eventually_ge_atTop ((b.natAbs + 2 + 16 : ℕ) : ℝ),
      Filter.eventually_ge_atTop (Real.exp 2)] with x hx_div hx_ge hx_exp
    exact linear_pointwise_lower hA_pos heval hx_div hx_ge hx_exp
  · filter_upwards [Filter.eventually_ge_atTop ((b.natAbs + 2 + 16 * A ^ 2 + 4 : ℕ) : ℝ),
      Filter.eventually_ge_atTop (Real.exp 2)] with x hx_ge hx_exp
    exact linear_pointwise_upper hA_pos hcop heval hx_ge hx_exp

end Erdos975
