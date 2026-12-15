import Submission.IdealCountMul

/-!
# Erdős Problem 975 — Small-Divisor Asymptotics and Degree 2 Case
-/

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975

/-
## 1. Uniform Interval Sieve Bounds
-/

theorem card_range_filter_mod_eq_real_bounds (K d r : ℕ) (hr : r < d) :
    |((((Finset.range K).filter (fun n : ℕ ↦ n % d = r)).card : ℕ) : ℝ) -
      (K : ℝ) / (d : ℝ)| ≤ 1 := by
  have hd : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hbounds := card_range_filter_mod_eq_bounds K d r hr
  let C := ((Finset.range K).filter (fun n : ℕ ↦ n % d = r)).card
  let Q := K / d
  have hC_low : (Q : ℝ) ≤ (C : ℝ) := by exact_mod_cast hbounds.1
  have hC_high : (C : ℝ) ≤ (Q : ℝ) + 1 := by exact_mod_cast hbounds.2
  have hQd_le : (Q : ℝ) * (d : ℝ) ≤ (K : ℝ) := by
    have : Q * d ≤ K := Nat.div_mul_le_self K d
    exact_mod_cast this
  have hQd_gt : (K : ℝ) - (d : ℝ) ≤ (Q : ℝ) * (d : ℝ) := by
    have hdiv := Nat.div_add_mod K d
    have hmod_lt : K % d < d := Nat.mod_lt K hd
    have : K ≤ Q * d + d := by
      dsimp [Q]
      nlinarith
    have hcast : (K : ℝ) ≤ (Q : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast this
    linarith
  have hQ_le : (Q : ℝ) ≤ (K : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    exact hQd_le
  have hQ_ge : (K : ℝ) / (d : ℝ) - 1 ≤ (Q : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    linarith
  rw [abs_le]
  constructor <;> linarith

theorem card_Ico_filter_mod_eq_bounds_uniform (A B d r : ℕ) (hAB : A ≤ B) (hr : r < d) :
    |((((Finset.Ico A B).filter (fun n : ℕ ↦ n % d = r)).card : ℕ) : ℝ) -
      ((B : ℝ) - (A : ℝ)) / (d : ℝ)| ≤ 2 := by
  have hsplit : ((Finset.range B).filter (fun n : ℕ ↦ n % d = r)).card =
      ((Finset.range A).filter (fun n : ℕ ↦ n % d = r)).card +
      ((Finset.Ico A B).filter (fun n : ℕ ↦ n % d = r)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    · rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hn₁ hn₂
      omega
  have hB := card_range_filter_mod_eq_real_bounds B d r hr
  have hA := card_range_filter_mod_eq_real_bounds A d r hr
  have hsplit_real :
      ((((Finset.Ico A B).filter (fun n : ℕ ↦ n % d = r)).card : ℕ) : ℝ) =
      ((((Finset.range B).filter (fun n : ℕ ↦ n % d = r)).card : ℕ) : ℝ) -
      ((((Finset.range A).filter (fun n : ℕ ↦ n % d = r)).card : ℕ) : ℝ) := by
    have : (((Finset.range B).filter (fun n : ℕ ↦ n % d = r)).card : ℝ) =
        (((Finset.range A).filter (fun n : ℕ ↦ n % d = r)).card : ℝ) +
        (((Finset.Ico A B).filter (fun n : ℕ ↦ n % d = r)).card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  rw [hsplit_real, sub_div]
  rcases abs_le.mp hB with ⟨hB1, hB2⟩
  rcases abs_le.mp hA with ⟨hA1, hA2⟩
  rw [abs_le]
  constructor <;> linarith

theorem card_Ico_filter_dvd_eval_eq_sum_uniform (f : ℤ[X]) (A B d : ℕ) (hd : 0 < d) :
    ((Finset.Ico A B).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card =
      ∑ r ∈ (Finset.range d).filter (fun r : ℕ ↦ (d : ℤ) ∣ f.eval (r : ℤ)),
        ((Finset.Ico A B).filter (fun n : ℕ ↦ n % d = r)).card := by
  let S := (Finset.Ico A B).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))
  let R := (Finset.range d).filter (fun r : ℕ ↦ (d : ℤ) ∣ f.eval (r : ℤ))
  change S.card = ∑ r ∈ R, ((Finset.Ico A B).filter (fun n : ℕ ↦ n % d = r)).card
  have hmaps : ∀ n ∈ S, n % d ∈ R := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico, S] at hn
    simp only [Finset.mem_filter, Finset.mem_range, R]
    exact ⟨Nat.mod_lt n hd, (dvd_eval_iff_dvd_eval_mod f d n).mp hn.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl (fun r hr ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_range, R] at hr
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico, S]
  constructor
  · rintro ⟨⟨hn, _⟩, hmod⟩
    exact ⟨hn, hmod⟩
  · rintro ⟨hn, hmod⟩
    refine ⟨⟨hn, ?_⟩, hmod⟩
    exact (dvd_eval_iff_dvd_eval_mod f d n).mpr (hmod.symm ▸ hr.2)

theorem card_Ico_filter_dvd_eval_bounds_uniform (f : ℤ[X]) (A B d : ℕ) (hAB : A ≤ B) (hd : 0 < d) :
    |((((Finset.Ico A B).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) -
      ((B : ℝ) - (A : ℝ)) * (polyRootCount f d : ℝ) / (d : ℝ)| ≤
        2 * (polyRootCount f d : ℝ) := by
  rw [card_Ico_filter_dvd_eval_eq_sum_uniform f A B d hd]
  let R := (Finset.range d).filter (fun r : ℕ ↦ (d : ℤ) ∣ f.eval (r : ℤ))
  have hR_card : (R.card : ℝ) = (polyRootCount f d : ℝ) := rfl
  have hsub :
      (((∑ r ∈ R, ((Finset.Ico A B).filter (fun n : ℕ ↦ n % d = r)).card : ℕ) : ℝ) -
        ((B : ℝ) - (A : ℝ)) * (polyRootCount f d : ℝ) / (d : ℝ)) =
      ∑ r ∈ R, (((((Finset.Ico A B).filter (fun n : ℕ ↦ n % d = r)).card : ℕ) : ℝ) -
        ((B : ℝ) - (A : ℝ)) / (d : ℝ)) := by
    push_cast
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hR_card]
    ring
  rw [hsub]
  calc |∑ r ∈ R, (((((Finset.Ico A B).filter (fun n : ℕ ↦ n % d = r)).card : ℕ) : ℝ) -
        ((B : ℝ) - (A : ℝ)) / (d : ℝ))|
    _ ≤ ∑ r ∈ R, |((((Finset.Ico A B).filter (fun n : ℕ ↦ n % d = r)).card : ℕ) : ℝ) -
        ((B : ℝ) - (A : ℝ)) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (2 : ℝ) := by
        refine Finset.sum_le_sum (fun r hr ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_range, R] at hr
        exact card_Ico_filter_mod_eq_bounds_uniform A B d r hAB hr.1
    _ = 2 * (polyRootCount f d : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hR_card, mul_comm]

theorem sum_Icc_card_Ico_filter_dvd_eval_bounds_uniform (f : ℤ[X]) (A B X₁ : ℕ) (hAB : A ≤ B) :
    |(∑ d ∈ Finset.Icc 1 X₁,
        ((((Finset.Ico A B).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ)) -
      ((B : ℝ) - (A : ℝ)) * (∑ d ∈ Finset.Icc 1 X₁, (polyRootCount f d : ℝ) / (d : ℝ))| ≤
        2 * (∑ d ∈ Finset.Icc 1 X₁, (polyRootCount f d : ℝ)) := by
  have hsub :
      (∑ d ∈ Finset.Icc 1 X₁,
        ((((Finset.Ico A B).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ)) -
      ((B : ℝ) - (A : ℝ)) * (∑ d ∈ Finset.Icc 1 X₁, (polyRootCount f d : ℝ) / (d : ℝ)) =
      ∑ d ∈ Finset.Icc 1 X₁,
        (((((Finset.Ico A B).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) -
          ((B : ℝ) - (A : ℝ)) * (polyRootCount f d : ℝ) / (d : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ ↦ ?_)
    ring
  rw [hsub, Finset.mul_sum]
  calc |∑ d ∈ Finset.Icc 1 X₁,
        (((((Finset.Ico A B).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) -
          ((B : ℝ) - (A : ℝ)) * (polyRootCount f d : ℝ) / (d : ℝ))|
    _ ≤ ∑ d ∈ Finset.Icc 1 X₁,
        |((((Finset.Ico A B).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) -
          ((B : ℝ) - (A : ℝ)) * (polyRootCount f d : ℝ) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 X₁, 2 * (polyRootCount f d : ℝ) := by
        refine Finset.sum_le_sum (fun d hd ↦ ?_)
        simp only [Finset.mem_Icc] at hd
        exact card_Ico_filter_dvd_eval_bounds_uniform f A B d hAB (by omega)

/-
## 2. Elementary Divisor Pairing Bounds
-/

theorem card_divisors_le_two_mul_card_filter_le {m B : ℕ} (hm : 1 ≤ m) (hB : m ≤ B ^ 2) :
    m.divisors.card ≤ 2 * (m.divisors.filter (· ≤ B)).card := by
  let S₁ := m.divisors.filter (· ≤ B)
  let S₂ := m.divisors.filter (fun d ↦ ¬ d ≤ B)
  have hpart : S₁.card + S₂.card = m.divisors.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext d
      simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]
      tauto
    · rw [Finset.disjoint_left]
      intro d hd₁ hd₂
      simp only [Finset.mem_filter, S₁, S₂] at hd₁ hd₂
      exact hd₂.2 hd₁.2
  have hle : S₂.card ≤ S₁.card := by
    refine Finset.card_le_card_of_injOn (fun d ↦ m / d) (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, S₂] at hd
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, S₁]
      rcases hd with ⟨⟨hd_dvd, hm_ne⟩, hd_gt⟩
      refine ⟨⟨Nat.div_dvd_of_dvd hd_dvd, hm_ne⟩, ?_⟩
      have hmul : (m / d) * d = m := Nat.div_mul_cancel hd_dvd
      have hB2 : m ≤ B * B := by simpa [sq] using hB
      by_contra! hgt
      have : (B + 1) * (B + 1) ≤ (m / d) * d := Nat.mul_le_mul hgt (by omega)
      nlinarith
    · simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, S₂] at hd₁ hd₂
      dsimp at h
      have hmul₁ : (m / d₁) * d₁ = m := Nat.div_mul_cancel hd₁.1.1
      have hmul₂ : (m / d₂) * d₂ = m := Nat.div_mul_cancel hd₂.1.1
      rcases Nat.eq_zero_or_pos (m / d₁) with hzero | hq_pos
      · rw [hzero, zero_mul] at hmul₁
        omega
      · nlinarith
  change m.divisors.card ≤ 2 * S₁.card
  omega

theorem two_mul_card_filter_le_card_divisors {m A : ℕ} (hA : A ^ 2 < m) :
    2 * (m.divisors.filter (· ≤ A)).card ≤ m.divisors.card := by
  have hm : 1 ≤ m := by nlinarith
  let S₁ := m.divisors.filter (· ≤ A)
  let S₂ := m.divisors.filter (fun d ↦ ¬ d ≤ A)
  have hpart : S₁.card + S₂.card = m.divisors.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext d
      simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]
      tauto
    · rw [Finset.disjoint_left]
      intro d hd₁ hd₂
      simp only [Finset.mem_filter, S₁, S₂] at hd₁ hd₂
      exact hd₂.2 hd₁.2
  have hle : S₁.card ≤ S₂.card := by
    refine Finset.card_le_card_of_injOn (fun d ↦ m / d) (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, S₁] at hd
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, S₂]
      rcases hd with ⟨⟨hd_dvd, hm_ne⟩, hd_le⟩
      refine ⟨⟨Nat.div_dvd_of_dvd hd_dvd, hm_ne⟩, ?_⟩
      have hmul : (m / d) * d = m := Nat.div_mul_cancel hd_dvd
      have hA2 : A * A < m := by simpa [sq] using hA
      intro hle_A
      have : (m / d) * d ≤ A * A := Nat.mul_le_mul hle_A hd_le
      nlinarith
    · simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, S₁] at hd₁ hd₂
      dsimp at h
      have hmul₁ : (m / d₁) * d₁ = m := Nat.div_mul_cancel hd₁.1.1
      have hmul₂ : (m / d₂) * d₂ = m := Nat.div_mul_cancel hd₂.1.1
      rcases Nat.eq_zero_or_pos (m / d₁) with hzero | hq_pos
      · rw [hzero, zero_mul] at hmul₁
        omega
      · nlinarith
  change 2 * S₁.card ≤ m.divisors.card
  omega

/-
## 3. Divisor Sum Swap
-/

theorem natFloor_intCast_real_eq_toNat (z : ℤ) (hz : 0 ≤ z) : ⌊(z : ℝ)⌋₊ = z.toNat := by
  have hz_real : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  rw [Nat.floor_eq_iff hz_real]
  have hcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
    have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
    exact_mod_cast this
  rw [hcast]
  exact ⟨le_rfl, by linarith⟩

theorem natFloor_intCast_real_eq (z : ℤ) : ⌊(z : ℝ)⌋₊ = ⌊z⌋₊ := by
  rcases le_or_gt 0 z with hz | hz
  · rw [natFloor_intCast_real_eq_toNat z hz, natFloor_int_eq_toNat z hz]
  · have hz_real : (z : ℝ) < 0 := by exact_mod_cast hz
    rw [Nat.floor_of_nonpos (le_of_lt hz_real), Nat.floor_of_nonpos (le_of_lt hz)]

theorem sum_Ico_card_divisors_filter_le_eq (f : ℤ[X]) (A B X₁ : ℕ)
    (hpos : ∀ n ∈ Finset.Ico A B, 1 ≤ f.eval (n : ℤ)) :
    ∑ n ∈ Finset.Ico A B, (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ X₁)).card : ℝ) =
      ∑ d ∈ Finset.Icc 1 X₁,
        ((((Finset.Ico A B).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) := by
  classical
  have hterm : ∀ n ∈ Finset.Ico A B,
      (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ X₁)).card : ℝ) =
        ∑ d ∈ Finset.Icc 1 X₁, if (d : ℤ) ∣ f.eval (n : ℤ) then (1 : ℝ) else 0 := by
    intro n hn
    have hzn : 1 ≤ f.eval (n : ℤ) := hpos n hn
    let m : ℕ := ⌊f.eval (n : ℤ)⌋₊
    have hm_eq : m = (f.eval (n : ℤ)).toNat :=
      natFloor_int_eq_toNat _ (by omega)
    have hm_cast : (m : ℤ) = f.eval (n : ℤ) := by omega
    have hm_pos : 0 < m := by omega
    have hdiv_eq : m.divisors.filter (· ≤ X₁) =
        (Finset.Icc 1 X₁).filter (fun d : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hd_dvd, _⟩, hd_le⟩
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hm_pos
        have hd_dvd_int : (d : ℤ) ∣ f.eval (n : ℤ) := by
          rw [← hm_cast]
          exact Int.natCast_dvd_natCast.mpr hd_dvd
        exact ⟨⟨hd_pos, hd_le⟩, hd_dvd_int⟩
      · rintro ⟨⟨_, hd_le⟩, hd_dvd_int⟩
        rw [← hm_cast] at hd_dvd_int
        exact ⟨⟨Int.natCast_dvd_natCast.mp hd_dvd_int, by omega⟩, hd_le⟩
    change ((m.divisors.filter (· ≤ X₁)).card : ℝ) = _
    rw [hdiv_eq, Finset.card_filter]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ ↦ ?_)
  rw [Finset.card_filter]
  push_cast
  rfl

theorem sum_Ico_card_divisors_filter_le_eq_real (f : ℤ[X]) (A B X₁ : ℕ)
    (hpos : ∀ n ∈ Finset.Ico A B, 1 ≤ f.eval (n : ℤ)) :
    ∑ n ∈ Finset.Ico A B, (((⌊((f.eval (n : ℤ) : ℤ) : ℝ)⌋₊).divisors.filter (· ≤ X₁)).card : ℝ) =
      ∑ d ∈ Finset.Icc 1 X₁,
        ((((Finset.Ico A B).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) := by
  simp_rw [natFloor_intCast_real_eq]
  exact sum_Ico_card_divisors_filter_le_eq f A B X₁ hpos

/-
## 4. Quadratic Polynomial Growth Bounds
-/

theorem eval_eq_of_natDegree_eq_two {f : ℤ[X]} (hf_deg : f.natDegree = 2) (z : ℤ) :
    f.eval z = f.coeff 2 * z ^ 2 + f.coeff 1 * z + f.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, hf_deg, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem quad_eval_upper_bound_aux {c₂ c₁ c₀ A B n M C₁ : ℤ}
    (hc₂ : 1 ≤ c₂) (hc₁ : c₁ ≤ A) (hc₀ : c₀ ≤ B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hn0 : 0 ≤ n) (hnM : n ≤ M) (hM1 : 1 ≤ M)
    (hC₁ : c₂ + A + B ≤ C₁) :
    c₂ * n ^ 2 + c₁ * n + c₀ ≤ (C₁ * M) ^ 2 := by
  have hn2 : n ^ 2 ≤ M ^ 2 := by nlinarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have h1M2 : 1 ≤ M ^ 2 := by nlinarith
  have h1 : c₂ * n ^ 2 ≤ c₂ * M ^ 2 := by nlinarith
  have h2a : c₁ * n ≤ A * M := by nlinarith
  have h2 : c₁ * n ≤ A * M ^ 2 := by nlinarith
  have h3 : c₀ ≤ B * M ^ 2 := by nlinarith
  have h4 : (c₂ + A + B) * M ^ 2 ≤ C₁ ^ 2 * M ^ 2 := by
    have : c₂ + A + B ≤ C₁ ^ 2 := by nlinarith
    have : 0 ≤ M ^ 2 := sq_nonneg M
    nlinarith
  linarith

theorem quad_eval_lower_bound_aux {c₂ c₁ c₀ A B n : ℤ}
    (hc₂ : 1 ≤ c₂) (hc₁ : -A ≤ c₁) (hc₀ : -B ≤ c₀)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : 2 * A + 2 * B + 2 ≤ n) :
    n ^ 2 < 2 * (c₂ * n ^ 2 + c₁ * n + c₀) := by
  have hn0 : 0 ≤ n := by linarith
  have h1 : n ^ 2 ≤ c₂ * n ^ 2 := by
    have : 0 ≤ n ^ 2 := sq_nonneg n
    nlinarith
  have h2 : -A * n ≤ c₁ * n := by nlinarith
  nlinarith

theorem exists_quadratic_growth_bounds (f : ℤ[X]) (hf_deg : f.natDegree = 2)
    (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ N₀ C₁ : ℕ, 1 ≤ N₀ ∧ 1 ≤ C₁ ∧
      (∀ n ≥ N₀, 1 ≤ f.eval (n : ℤ)) ∧
      (∀ M ≥ N₀, ∀ n ∈ Finset.Ico N₀ (M + 1), ⌊f.eval (n : ℤ)⌋₊ ≤ (C₁ * M) ^ 2) ∧
      (∀ n ≥ N₀, (n : ℤ) ^ 2 < 2 * f.eval (n : ℤ)) ∧
      (∀ n ≥ N₀, (n / 2) ^ 2 < ⌊f.eval (n : ℤ)⌋₊) := by
  have hlc_pos : 0 < f.leadingCoeff :=
    leadingCoeff_pos_of_eventually_ge_one f (by omega) hf_pos
  have hlc_eq : f.leadingCoeff = f.coeff 2 := by
    rw [Polynomial.leadingCoeff, hf_deg]
  have hc₂_pos : 1 ≤ f.coeff 2 := by omega
  rcases Filter.eventually_atTop.mp hf_pos with ⟨Z₀, hZ₀⟩
  let c₂ := f.coeff 2
  let c₁ := f.coeff 1
  let c₀ := f.coeff 0
  let N₀ : ℕ := Z₀.toNat + 2 * c₁.natAbs + 2 * c₀.natAbs + 2
  let C₁ : ℕ := c₂.toNat + c₁.natAbs + c₀.natAbs + 1
  have hc₁_high : c₁ ≤ (c₁.natAbs : ℤ) := Int.le_natAbs
  have hc₁_low : -(c₁.natAbs : ℤ) ≤ c₁ := by
    have := @Int.le_natAbs (-c₁)
    simp only [Int.natAbs_neg] at this
    omega
  have hc₀_high : c₀ ≤ (c₀.natAbs : ℤ) := Int.le_natAbs
  have hc₀_low : -(c₀.natAbs : ℤ) ≤ c₀ := by
    have := @Int.le_natAbs (-c₀)
    simp only [Int.natAbs_neg] at this
    omega
  have hN₀_pos : ∀ n ≥ N₀, 1 ≤ f.eval (n : ℤ) := by
    intro n hn
    exact hZ₀ (n : ℤ) (by dsimp [N₀] at hn; omega)
  have hN₀_lower : ∀ n ≥ N₀, (n : ℤ) ^ 2 < 2 * f.eval (n : ℤ) := by
    intro n hn
    rw [eval_eq_of_natDegree_eq_two hf_deg (n : ℤ)]
    exact quad_eval_lower_bound_aux hc₂_pos hc₁_low hc₀_low (by positivity) (by positivity)
      (by dsimp [N₀] at hn; omega)
  refine ⟨N₀, C₁, by dsimp [N₀]; omega, by dsimp [C₁]; omega, hN₀_pos, ?_, hN₀_lower, ?_⟩
  · intro M hM n hn
    simp only [Finset.mem_Ico] at hn
    have heval_pos : 1 ≤ f.eval (n : ℤ) := hN₀_pos n hn.1
    have hfloor : (⌊f.eval (n : ℤ)⌋₊ : ℤ) = f.eval (n : ℤ) := by
      rw [natFloor_int_eq_toNat _ (by omega), Int.toNat_of_nonneg (by omega)]
    have hbound_int : f.eval (n : ℤ) ≤ ((C₁ * M : ℕ) : ℤ) ^ 2 := by
      rw [eval_eq_of_natDegree_eq_two hf_deg (n : ℤ)]
      push_cast
      exact quad_eval_upper_bound_aux hc₂_pos hc₁_high hc₀_high (by positivity) (by positivity)
        (by positivity) (by omega) (by dsimp [N₀] at hM; omega) (by dsimp [C₁]; omega)
    rw [← hfloor] at hbound_int
    exact_mod_cast hbound_int
  · intro n hn
    have heval_pos : 1 ≤ f.eval (n : ℤ) := hN₀_pos n hn
    have hfloor : (⌊f.eval (n : ℤ)⌋₊ : ℤ) = f.eval (n : ℤ) := by
      rw [natFloor_int_eq_toNat _ (by omega), Int.toNat_of_nonneg (by omega)]
    have hlow := hN₀_lower n hn
    have hdiv : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have hdiv_int : 2 * ((n / 2 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hdiv
    have hdiv_nonneg : (0 : ℤ) ≤ ((n / 2 : ℕ) : ℤ) := by positivity
    have h_ineq : (((n / 2) ^ 2 : ℕ) : ℤ) < (⌊f.eval (n : ℤ)⌋₊ : ℤ) := by
      rw [Int.natCast_pow, hfloor]
      nlinarith
    exact_mod_cast h_ineq

/-
## 5. Small-Divisor Asymptotics and Degree 2 Main Theorem
-/

theorem tendsto_mul_atTop_nat (c₀ : ℕ) (hc₀ : 1 ≤ c₀) :
    Tendsto (fun M : ℕ ↦ c₀ * M) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨B, fun M hM ↦ ?_⟩
  nlinarith

theorem tendsto_div_atTop_nat (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun M : ℕ ↦ M / k) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨B * k, fun M hM ↦ ?_⟩
  have h := Nat.div_le_div_right (c := k) hM
  rwa [Nat.mul_div_cancel _ (by omega)] at h

theorem tendsto_log_mul_div_log (c₀ : ℕ) (hc₀ : 1 ≤ c₀) :
    Tendsto (fun M : ℕ ↦ Real.log ((c₀ * M : ℕ) : ℝ) / Real.log (M : ℝ)) atTop (𝓝 1) := by
  have heq : (fun M : ℕ ↦ Real.log ((c₀ * M : ℕ) : ℝ) / Real.log (M : ℝ)) =ᶠ[atTop]
      (fun M : ℕ ↦ Real.log (c₀ : ℝ) / Real.log (M : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := by positivity
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hlog_pos : (0 : ℝ) < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    push_cast
    rw [Real.log_mul (ne_of_gt hc₀_pos) (ne_of_gt hM_pos), add_div,
      div_self (ne_of_gt hlog_pos)]
  rw [tendsto_congr' heq]
  have hzero : Tendsto (fun M : ℕ ↦ Real.log (c₀ : ℝ) / Real.log (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa using hzero.add (tendsto_const_nhds (x := (1 : ℝ)))

theorem tendsto_H_mul_div_log {H : ℕ → ℝ} {A : ℝ}
    (hH : Tendsto (fun K : ℕ ↦ H K / Real.log (K : ℝ)) atTop (𝓝 A))
    (c₀ : ℕ) (hc₀ : 1 ≤ c₀) :
    Tendsto (fun M : ℕ ↦ H (c₀ * M) / Real.log (M : ℝ)) atTop (𝓝 A) := by
  have heq : (fun M : ℕ ↦ H (c₀ * M) / Real.log (M : ℝ)) =ᶠ[atTop]
      (fun M : ℕ ↦ (H (c₀ * M) / Real.log ((c₀ * M : ℕ) : ℝ)) *
        (Real.log ((c₀ * M : ℕ) : ℝ) / Real.log (M : ℝ))) := by
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hcM : 1 < c₀ * M := by nlinarith
    have hlog_pos : (0 : ℝ) < Real.log ((c₀ * M : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast hcM)
    rw [div_mul_div_cancel₀ (ne_of_gt hlog_pos)]
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun M : ℕ ↦ H (c₀ * M) / Real.log ((c₀ * M : ℕ) : ℝ)) atTop (𝓝 A) :=
    hH.comp (tendsto_mul_atTop_nat c₀ hc₀)
  have h2 := tendsto_log_mul_div_log c₀ hc₀
  simpa using h1.mul h2

theorem tendsto_log_div_div_log (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun M : ℕ ↦ Real.log ((M / k : ℕ) : ℝ) / Real.log (M : ℝ)) atTop (𝓝 1) := by
  have hbound : ∀ᶠ M : ℕ in atTop,
      ‖Real.log ((M / k : ℕ) : ℝ) / Real.log (M : ℝ) - 1‖ ≤
        Real.log (2 * (k : ℝ)) / Real.log (M : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 * k + 3)] with M hM
    let q := M / k
    have hdiv := Nat.div_add_mod M k
    have hmod : M % k < k := Nat.mod_lt M (by omega)
    have hq_ge : 2 ≤ q := by dsimp [q] at *; nlinarith
    have hq_le_M : q ≤ M := Nat.div_le_self M k
    have hM_le_2kq : M ≤ (2 * k) * q := by dsimp [q] at *; nlinarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hM_pos_nat : 0 < M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hlogM_pos : (0 : ℝ) < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hlog_low : Real.log (q : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log hq_pos (by exact_mod_cast hq_le_M)
    have hlog_high : Real.log (M : ℝ) ≤ Real.log (2 * (k : ℝ)) + Real.log (q : ℝ) := by
      rw [← Real.log_mul (ne_of_gt h2k_pos) (ne_of_gt hq_pos)]
      refine Real.log_le_log hM_pos ?_
      exact_mod_cast hM_le_2kq
    rw [Real.norm_eq_abs]
    have hdiv_eq : Real.log (q : ℝ) / Real.log (M : ℝ) - 1 =
        (Real.log (q : ℝ) - Real.log (M : ℝ)) / Real.log (M : ℝ) := by
      rw [sub_div, div_self (ne_of_gt hlogM_pos)]
    change |Real.log (q : ℝ) / Real.log (M : ℝ) - 1| ≤ _
    rw [hdiv_eq, abs_div, abs_of_pos hlogM_pos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hlogM_pos)
    rw [abs_le]
    constructor <;> linarith
  have hzero : Tendsto (fun M : ℕ ↦ Real.log (2 * (k : ℝ)) / Real.log (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) hbound hzero

theorem tendsto_H_div_div_log {H : ℕ → ℝ} {A : ℝ}
    (hH : Tendsto (fun K : ℕ ↦ H K / Real.log (K : ℝ)) atTop (𝓝 A))
    (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun M : ℕ ↦ H (M / k) / Real.log (M : ℝ)) atTop (𝓝 A) := by
  have heq : (fun M : ℕ ↦ H (M / k) / Real.log (M : ℝ)) =ᶠ[atTop]
      (fun M : ℕ ↦ (H (M / k) / Real.log ((M / k : ℕ) : ℝ)) *
        (Real.log ((M / k : ℕ) : ℝ) / Real.log (M : ℝ))) := by
    filter_upwards [eventually_ge_atTop (2 * k)] with M hM
    have hdiv := Nat.div_add_mod M k
    have hmod : M % k < k := Nat.mod_lt M (by omega)
    have hq : 1 < M / k := by nlinarith
    have hlog_pos : (0 : ℝ) < Real.log ((M / k : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast hq)
    rw [div_mul_div_cancel₀ (ne_of_gt hlog_pos)]
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun M : ℕ ↦ H (M / k) / Real.log ((M / k : ℕ) : ℝ)) atTop (𝓝 A) :=
    hH.comp (tendsto_div_atTop_nat k hk)
  have h2 := tendsto_log_div_div_log k hk
  simpa using h1.mul h2

theorem tendsto_G_mul_div_mul_log {G : ℕ → ℝ} {A : ℝ}
    (hG : Tendsto (fun K : ℕ ↦ G K / (K : ℝ)) atTop (𝓝 A))
    (c₀ : ℕ) (hc₀ : 1 ≤ c₀) :
    Tendsto (fun M : ℕ ↦ (2 * G (c₀ * M)) / ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 0) := by
  have heq : (fun M : ℕ ↦ (2 * G (c₀ * M)) / ((M : ℝ) * Real.log (M : ℝ))) =ᶠ[atTop]
      (fun M : ℕ ↦ (2 * (c₀ : ℝ)) * (G (c₀ * M) / ((c₀ * M : ℕ) : ℝ)) * (1 / Real.log (M : ℝ))) := by
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := by positivity
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hlog_pos : (0 : ℝ) < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    push_cast
    field_simp
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun M : ℕ ↦ G (c₀ * M) / ((c₀ * M : ℕ) : ℝ)) atTop (𝓝 A) :=
    hG.comp (tendsto_mul_atTop_nat c₀ hc₀)
  have h2 : Tendsto (fun M : ℕ ↦ 1 / Real.log (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa using (tendsto_const_nhds.mul h1).mul h2

theorem tendsto_G_div_div_mul_log (f : ℤ[X]) {A : ℝ}
    (h_root : Tendsto (fun K : ℕ ↦ (∑ d ∈ Finset.Icc 1 K, (polyRootCount f d : ℝ)) / (K : ℝ))
      atTop (𝓝 A))
    (k : ℕ) :
    Tendsto (fun M : ℕ ↦ (2 * (∑ d ∈ Finset.Icc 1 (M / k), (polyRootCount f d : ℝ))) /
      ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 0) := by
  let G : ℕ → ℝ := fun K ↦ ∑ d ∈ Finset.Icc 1 K, (polyRootCount f d : ℝ)
  have hnonneg : ∀ᶠ M : ℕ in atTop,
      0 ≤ (2 * G (M / k)) / ((M : ℝ) * Real.log (M : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hG_nonneg : 0 ≤ G (M / k) :=
      Finset.sum_nonneg (fun d _ ↦ by positivity)
    have hlog_pos : (0 : ℝ) < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    positivity
  have hle : ∀ᶠ M : ℕ in atTop,
      (2 * G (M / k)) / ((M : ℝ) * Real.log (M : ℝ)) ≤
        (2 * G (1 * M)) / ((M : ℝ) * Real.log (M : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hlog_pos : (0 : ℝ) < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsub : Finset.Icc 1 (M / k) ⊆ Finset.Icc 1 (1 * M) := by
      refine Finset.Icc_subset_Icc le_rfl ?_
      rw [one_mul]
      exact Nat.div_le_self M k
    have hG_le : G (M / k) ≤ G (1 * M) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ ↦ by positivity)
    linarith
  exact squeeze_zero' hnonneg hle (tendsto_G_mul_div_mul_log h_root 1 le_rfl)

theorem tendsto_sum_Ico_divisors_filter_div_mul_log (f : ℤ[X])
    (A_seq X_seq : ℕ → ℕ) {α A : ℝ}
    (hAB : ∀ᶠ M : ℕ in atTop, A_seq M ≤ M + 1)
    (hpos : ∀ᶠ M : ℕ in atTop, ∀ n ∈ Finset.Ico (A_seq M) (M + 1), 1 ≤ f.eval (n : ℤ))
    (hα : Tendsto (fun M : ℕ ↦ (((M + 1 : ℕ) : ℝ) - (A_seq M : ℝ)) / (M : ℝ)) atTop (𝓝 α))
    (hH : Tendsto (fun M : ℕ ↦
      (∑ d ∈ Finset.Icc 1 (X_seq M), (polyRootCount f d : ℝ) / (d : ℝ)) / Real.log (M : ℝ))
      atTop (𝓝 A))
    (hG : Tendsto (fun M : ℕ ↦
      (2 * (∑ d ∈ Finset.Icc 1 (X_seq M), (polyRootCount f d : ℝ))) /
        ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦
      (∑ n ∈ Finset.Ico (A_seq M) (M + 1),
        (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ X_seq M)).card : ℝ)) /
        ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 (α * A)) := by
  let S : ℕ → ℝ := fun M ↦
    ∑ n ∈ Finset.Ico (A_seq M) (M + 1),
      (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ X_seq M)).card : ℝ)
  let main : ℕ → ℝ := fun M ↦
    ((((M + 1 : ℕ) : ℝ) - (A_seq M : ℝ)) / (M : ℝ)) *
      ((∑ d ∈ Finset.Icc 1 (X_seq M), (polyRootCount f d : ℝ) / (d : ℝ)) / Real.log (M : ℝ))
  have hmain : Tendsto main atTop (𝓝 (α * A)) := hα.mul hH
  have hdiff : Tendsto (fun M : ℕ ↦ S M / ((M : ℝ) * Real.log (M : ℝ)) - main M) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hbound : ∀ᶠ M : ℕ in atTop,
        ‖S M / ((M : ℝ) * Real.log (M : ℝ)) - main M‖ ≤
          (2 * (∑ d ∈ Finset.Icc 1 (X_seq M), (polyRootCount f d : ℝ))) /
            ((M : ℝ) * Real.log (M : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2, hAB, hpos] with M hM hAB_M hpos_M
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hlog_pos : (0 : ℝ) < Real.log (M : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < M))
      have hMlog_pos : (0 : ℝ) < (M : ℝ) * Real.log (M : ℝ) := mul_pos hM_pos hlog_pos
      have hswap := sum_Ico_card_divisors_filter_le_eq f (A_seq M) (M + 1) (X_seq M) hpos_M
      have hsieve := sum_Icc_card_Ico_filter_dvd_eval_bounds_uniform f (A_seq M) (M + 1) (X_seq M) hAB_M
      rw [← hswap] at hsieve
      have h_alg : S M / ((M : ℝ) * Real.log (M : ℝ)) - main M =
          (S M - (((M + 1 : ℕ) : ℝ) - (A_seq M : ℝ)) *
            (∑ d ∈ Finset.Icc 1 (X_seq M), (polyRootCount f d : ℝ) / (d : ℝ))) /
            ((M : ℝ) * Real.log (M : ℝ)) := by
        dsimp [main]
        rw [div_mul_div_comm, sub_div]
      rw [Real.norm_eq_abs, h_alg, abs_div, abs_of_pos hMlog_pos]
      exact div_le_div_of_nonneg_right hsieve (le_of_lt hMlog_pos)
    exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) hbound hG
  have heq : (fun M : ℕ ↦ S M / ((M : ℝ) * Real.log (M : ℝ))) =
      (fun M : ℕ ↦ main M + (S M / ((M : ℝ) * Real.log (M : ℝ)) - main M)) := by
    ext M
    ring
  rw [heq]
  simpa using hmain.add hdiff

/-- **Small-divisor asymptotic** for any polynomial `f : ℤ[X]` whose root counts modulo `d`
have Cesàro mean `A`. -/
theorem tendsto_sum_small_divisors_Ico_div_mul_log (f : ℤ[X]) (N₀ c₀ : ℕ) (hc₀ : 1 ≤ c₀)
    (hpos : ∀ n ≥ N₀, 1 ≤ f.eval (n : ℤ)) {A : ℝ}
    (h_root : Tendsto (fun K : ℕ ↦ (∑ d ∈ Finset.Icc 1 K, (polyRootCount f d : ℝ)) / (K : ℝ))
      atTop (𝓝 A)) :
    Tendsto (fun M : ℕ ↦
      (∑ n ∈ Finset.Ico N₀ (M + 1),
        (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ c₀ * M)).card : ℝ)) /
        ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 A) := by
  have hAB : ∀ᶠ M : ℕ in atTop, N₀ ≤ M + 1 := by
    filter_upwards [eventually_ge_atTop N₀] with M hM
    omega
  have hpos' : ∀ᶠ M : ℕ in atTop, ∀ n ∈ Finset.Ico N₀ (M + 1), 1 ≤ f.eval (n : ℤ) := by
    refine Eventually.of_forall (fun M n hn ↦ ?_)
    simp only [Finset.mem_Ico] at hn
    exact hpos n hn.1
  have hα : Tendsto (fun M : ℕ ↦ (((M + 1 : ℕ) : ℝ) - (N₀ : ℝ)) / (M : ℝ)) atTop (𝓝 1) := by
    have heq : (fun M : ℕ ↦ (((M + 1 : ℕ) : ℝ) - (N₀ : ℝ)) / (M : ℝ)) =ᶠ[atTop]
        (fun M : ℕ ↦ 1 + (1 - (N₀ : ℝ)) / (M : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with M hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      push_cast
      field_simp
      ring
    rw [tendsto_congr' heq]
    have hzero : Tendsto (fun M : ℕ ↦ (1 - (N₀ : ℝ)) / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hzero
  have hH_base := tendsto_sum_div_log_of_tendsto_sum_div (fun d ↦ (polyRootCount f d : ℝ)) A h_root
  have hH := tendsto_H_mul_div_log hH_base c₀ hc₀
  have hG := tendsto_G_mul_div_mul_log h_root c₀ hc₀
  simpa using tendsto_sum_Ico_divisors_filter_div_mul_log f (fun _ ↦ N₀) (fun M ↦ c₀ * M)
    hAB hpos' hα hH hG

/-- **Small-divisor asymptotic over `0 ≤ n ≤ M`** for any polynomial `f : ℤ[X]` with
`1 ≤ f.eval n` eventually and root-count Cesàro mean `A`. -/
theorem tendsto_sum_small_divisors_Iic_div_mul_log (f : ℤ[X]) (c₀ : ℕ) (hc₀ : 1 ≤ c₀)
    (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) {A : ℝ}
    (h_root : Tendsto (fun K : ℕ ↦ (∑ d ∈ Finset.Icc 1 K, (polyRootCount f d : ℝ)) / (K : ℝ))
      atTop (𝓝 A)) :
    Tendsto (fun M : ℕ ↦
      (∑ n ∈ Finset.Iic M,
        (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ c₀ * M)).card : ℝ)) /
        ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 A) := by
  rcases Filter.eventually_atTop.mp hf_pos with ⟨Z₀, hZ₀⟩
  let N₀ : ℕ := Z₀.toNat + 1
  have hN₀_pos : ∀ n ≥ N₀, 1 ≤ f.eval (n : ℤ) := by
    intro n hn
    exact hZ₀ (n : ℤ) (by dsimp [N₀] at hn; omega)
  have htail := tendsto_sum_small_divisors_Ico_div_mul_log f N₀ c₀ hc₀ hN₀_pos h_root
  let C_pre : ℝ := ∑ n ∈ Finset.range N₀, ((⌊f.eval (n : ℤ)⌋₊).divisors.card : ℝ)
  have hpre : Tendsto (fun M : ℕ ↦
      (∑ n ∈ Finset.range N₀,
        (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ c₀ * M)).card : ℝ)) /
        ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 0) := by
    have hnonneg : ∀ᶠ M : ℕ in atTop,
        0 ≤ (∑ n ∈ Finset.range N₀,
          (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ c₀ * M)).card : ℝ)) /
          ((M : ℝ) * Real.log (M : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with M hM
      have hlog_pos : (0 : ℝ) < Real.log (M : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < M))
      exact div_nonneg (Finset.sum_nonneg (fun n _ ↦ Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hlog_pos))
    have hle : ∀ᶠ M : ℕ in atTop,
        (∑ n ∈ Finset.range N₀,
          (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ c₀ * M)).card : ℝ)) /
          ((M : ℝ) * Real.log (M : ℝ)) ≤
        C_pre / ((M : ℝ) * Real.log (M : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with M hM
      have hlog_pos : (0 : ℝ) < Real.log (M : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < M))
      refine div_le_div_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hlog_pos))
      refine Finset.sum_le_sum (fun n _ ↦ ?_)
      exact_mod_cast Finset.card_filter_le _ _
    have hzero : Tendsto (fun M : ℕ ↦ C_pre / ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 0) :=
      (tendsto_const_div_mul_log C_pre).comp tendsto_natCast_atTop_atTop
    exact squeeze_zero' hnonneg hle hzero
  have heq : (fun M : ℕ ↦
      (∑ n ∈ Finset.Iic M,
        (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ c₀ * M)).card : ℝ)) /
        ((M : ℝ) * Real.log (M : ℝ))) =ᶠ[atTop]
      (fun M : ℕ ↦
        (∑ n ∈ Finset.range N₀,
          (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ c₀ * M)).card : ℝ)) /
          ((M : ℝ) * Real.log (M : ℝ)) +
        (∑ n ∈ Finset.Ico N₀ (M + 1),
          (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ c₀ * M)).card : ℝ)) /
          ((M : ℝ) * Real.log (M : ℝ))) := by
    filter_upwards [eventually_ge_atTop N₀] with M hM
    have hIic : Finset.Iic M = Finset.range (M + 1) := by ext k; simp
    rw [hIic, ← Finset.sum_range_add_sum_Ico _ (by omega : N₀ ≤ M + 1), add_div]
  rw [tendsto_congr' heq]
  simpa using hpre.add htail

theorem tendsto_sub_div_k_div_M (N₀ k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun M : ℕ ↦ (((M + 1 : ℕ) : ℝ) - ((2 * (M / k) + N₀ + 2 : ℕ) : ℝ)) / (M : ℝ))
      atTop (𝓝 (1 - 2 / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hbound : ∀ᶠ M : ℕ in atTop,
      ‖(((M + 1 : ℕ) : ℝ) - ((2 * (M / k) + N₀ + 2 : ℕ) : ℝ)) / (M : ℝ) - (1 - 2 / (k : ℝ))‖ ≤
        ((N₀ : ℝ) + 3) / (M : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    let q := M / k
    have hqd_le : (q : ℝ) * (k : ℝ) ≤ (M : ℝ) := by
      have : q * k ≤ M := Nat.div_mul_le_self M k
      exact_mod_cast this
    have hqd_gt : (M : ℝ) - (k : ℝ) ≤ (q : ℝ) * (k : ℝ) := by
      have hdiv := Nat.div_add_mod M k
      have hmod : M % k < k := Nat.mod_lt M (by omega)
      have : M ≤ q * k + k := by dsimp [q] at *; nlinarith
      have hcast : (M : ℝ) ≤ (q : ℝ) * (k : ℝ) + (k : ℝ) := by exact_mod_cast this
      linarith
    have hq_le : (q : ℝ) ≤ (M : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr hqd_le
    have hq_ge : (M : ℝ) / (k : ℝ) - 1 ≤ (q : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]
      linarith
    have h_alg : (((M + 1 : ℕ) : ℝ) - ((2 * q + N₀ + 2 : ℕ) : ℝ)) / (M : ℝ) - (1 - 2 / (k : ℝ)) =
        (2 * ((M : ℝ) / (k : ℝ) - (q : ℝ)) - ((N₀ : ℝ) + 1)) / (M : ℝ) := by
      push_cast
      field_simp
      ring
    change |(((M + 1 : ℕ) : ℝ) - ((2 * q + N₀ + 2 : ℕ) : ℝ)) / (M : ℝ) - (1 - 2 / (k : ℝ))| ≤ _
    rw [h_alg, abs_div, abs_of_pos hM_pos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hM_pos)
    have hN₀_nonneg : (0 : ℝ) ≤ (N₀ : ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith
  have hzero : Tendsto (fun M : ℕ ↦ ((N₀ : ℝ) + 3) / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) hbound hzero

theorem tendsto_sum_small_divisors_Ico_div_k_div_mul_log (f : ℤ[X]) (N₀ k : ℕ) (hk : 3 ≤ k)
    (hpos : ∀ n ≥ N₀, 1 ≤ f.eval (n : ℤ)) {A : ℝ}
    (h_root : Tendsto (fun K : ℕ ↦ (∑ d ∈ Finset.Icc 1 K, (polyRootCount f d : ℝ)) / (K : ℝ))
      atTop (𝓝 A)) :
    Tendsto (fun M : ℕ ↦
      (∑ n ∈ Finset.Ico (2 * (M / k) + N₀ + 2) (M + 1),
        (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ M / k)).card : ℝ)) /
        ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 ((1 - 2 / (k : ℝ)) * A)) := by
  have hk1 : 1 ≤ k := by omega
  have hAB : ∀ᶠ M : ℕ in atTop, 2 * (M / k) + N₀ + 2 ≤ M + 1 := by
    filter_upwards [eventually_ge_atTop (3 * (N₀ + 2))] with M hM
    have h1 : M / k ≤ M / 3 := Nat.div_le_div_left hk (by omega)
    omega
  have hpos' : ∀ᶠ M : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 * (M / k) + N₀ + 2) (M + 1), 1 ≤ f.eval (n : ℤ) := by
    refine Eventually.of_forall (fun M n hn ↦ ?_)
    simp only [Finset.mem_Ico] at hn
    exact hpos n (by omega)
  have hα := tendsto_sub_div_k_div_M N₀ k hk1
  have hH_base := tendsto_sum_div_log_of_tendsto_sum_div (fun d ↦ (polyRootCount f d : ℝ)) A h_root
  have hH := tendsto_H_div_div_log hH_base k hk1
  have hG := tendsto_G_div_div_mul_log f h_root k
  exact tendsto_sum_Ico_divisors_filter_div_mul_log f
    (fun M ↦ 2 * (M / k) + N₀ + 2) (fun M ↦ M / k) hAB hpos' hα hH hG

theorem tendsto_floor_div_self :
    Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := by
  have hbound : ∀ᶠ x : ℝ in atTop, ‖(⌊x⌋₊ : ℝ) / x - 1‖ ≤ 1 / x := by
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx_pos : (0 : ℝ) < x := by linarith
    have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by positivity)
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    rw [Real.norm_eq_abs]
    have hdiv : (⌊x⌋₊ : ℝ) / x - 1 = ((⌊x⌋₊ : ℝ) - x) / x := by
      rw [sub_div, div_self (ne_of_gt hx_pos)]
    rw [hdiv, abs_div, abs_of_pos hx_pos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hx_pos)
    rw [abs_le]
    constructor <;> linarith
  have hzero : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) hbound hzero

theorem tendsto_log_floor_div_log :
    Tendsto (fun x : ℝ ↦ Real.log (⌊x⌋₊ : ℝ) / Real.log x) atTop (𝓝 1) := by
  have hbound : ∀ᶠ x : ℝ in atTop,
      ‖Real.log (⌊x⌋₊ : ℝ) / Real.log x - 1‖ ≤ Real.log 2 / Real.log x := by
    filter_upwards [eventually_ge_atTop 3] with x hx
    have hx_pos : (0 : ℝ) < x := by linarith
    have hlogx_pos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
    have hfloor_ge : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hfloor_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by positivity
    have hfloor_ge_real : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hfloor_ge
    have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by positivity)
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hx_le_2floor : x ≤ 2 * (⌊x⌋₊ : ℝ) := by linarith
    have hlog_low : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hfloor_pos hle
    have hlog_high : Real.log x ≤ Real.log 2 + Real.log (⌊x⌋₊ : ℝ) := by
      rw [← Real.log_mul (by positivity) (ne_of_gt hfloor_pos)]
      exact Real.log_le_log hx_pos hx_le_2floor
    rw [Real.norm_eq_abs]
    have hdiv : Real.log (⌊x⌋₊ : ℝ) / Real.log x - 1 =
        (Real.log (⌊x⌋₊ : ℝ) - Real.log x) / Real.log x := by
      rw [sub_div, div_self (ne_of_gt hlogx_pos)]
    rw [hdiv, abs_div, abs_of_pos hlogx_pos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hlogx_pos)
    rw [abs_le]
    constructor <;> linarith
  have hzero : Tendsto (fun x : ℝ ↦ Real.log 2 / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) hbound hzero

theorem tendsto_div_mul_log_of_tendsto_nat (F : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun M : ℕ ↦ F M / ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ ↦ F ⌊x⌋₊ / (x * Real.log x)) atTop (𝓝 c) := by
  have heq : (fun x : ℝ ↦ F ⌊x⌋₊ / (x * Real.log x)) =ᶠ[atTop]
      (fun x : ℝ ↦ (F ⌊x⌋₊ / ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ))) *
        ((⌊x⌋₊ : ℝ) / x) * (Real.log (⌊x⌋₊ : ℝ) / Real.log x)) := by
    filter_upwards [eventually_ge_atTop 3] with x hx
    have hfloor_ge : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hfloor_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by positivity
    have hlog_pos : (0 : ℝ) < Real.log (⌊x⌋₊ : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊x⌋₊))
    have hx_pos : (0 : ℝ) < x := by linarith
    have hlogx_pos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
    field_simp
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun x : ℝ ↦ F ⌊x⌋₊ / ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ))) atTop (𝓝 c) :=
    h.comp tendsto_nat_floor_atTop
  simpa using (h1.mul tendsto_floor_div_self).mul tendsto_log_floor_div_log

theorem erdos_975_deg_two_tendsto_two_mul (f : ℤ[X])
    (hf_deg : f.natDegree = 2) (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    {A : ℝ}
    (h_root : Tendsto (fun K : ℕ ↦ (∑ d ∈ Finset.Icc 1 K, (polyRootCount f d : ℝ)) / (K : ℝ))
      atTop (𝓝 A)) :
    Tendsto (fun x : ℝ ↦ erdos975SumAux f x / (x * Real.log x)) atTop (𝓝 (2 * A)) := by
  rcases exists_quadratic_growth_bounds f hf_deg hf_pos with
    ⟨N₀, C₁, _, hC₁_one, hN₀_pos, h_upper_sq, _, h_lower_sq⟩
  let g : ℕ → ℝ := fun n ↦ (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)
  change Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Iic ⌊x⌋₊, g n) / (x * Real.log x)) atTop (𝓝 (2 * A))
  rw [tendsto_sum_Iic_div_mul_log_iff N₀ g (2 * A)]
  refine tendsto_div_mul_log_of_tendsto_nat (fun M ↦ ∑ n ∈ Finset.Ico N₀ (M + 1), g n) (2 * A) ?_
  let Q : ℕ → ℝ := fun M ↦ (∑ n ∈ Finset.Ico N₀ (M + 1), g n) / ((M : ℝ) * Real.log (M : ℝ))
  let U : ℕ → ℝ := fun M ↦
    2 * ((∑ n ∈ Finset.Ico N₀ (M + 1),
      (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ C₁ * M)).card : ℝ)) /
      ((M : ℝ) * Real.log (M : ℝ)))
  have hU_tendsto : Tendsto U atTop (𝓝 (2 * A)) :=
    (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_sum_small_divisors_Ico_div_mul_log f N₀ C₁ hC₁_one hN₀_pos h_root)
  have hQ_le_U : ∀ᶠ M : ℕ in atTop, Q M ≤ U M := by
    filter_upwards [eventually_ge_atTop (max N₀ 2)] with M hM
    have hM_N₀ : N₀ ≤ M := le_trans (le_max_left _ _) hM
    have hM_two : 2 ≤ M := le_trans (le_max_right _ _) hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hlog_pos : (0 : ℝ) < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hMlog_pos : (0 : ℝ) < (M : ℝ) * Real.log (M : ℝ) := mul_pos hM_pos hlog_pos
    dsimp [Q, U]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hMlog_pos)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun n hn ↦ ?_)
    simp only [Finset.mem_Ico] at hn
    have heval_pos : 1 ≤ f.eval (n : ℤ) := hN₀_pos n hn.1
    have hm_pos : 1 ≤ ⌊f.eval (n : ℤ)⌋₊ := by
      rw [natFloor_int_eq_toNat _ (by omega)]
      omega
    have hm_le : ⌊f.eval (n : ℤ)⌋₊ ≤ (C₁ * M) ^ 2 :=
      h_upper_sq M hM_N₀ n (Finset.mem_Ico.mpr hn)
    have hdiv_le := card_divisors_le_two_mul_card_filter_le hm_pos hm_le
    have hsigma : σ 0 ⌊f.eval (n : ℤ)⌋₊ = (⌊f.eval (n : ℤ)⌋₊).divisors.card := by
      simp [ArithmeticFunction.sigma_apply]
    change (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) ≤ _
    rw [hsigma]
    exact_mod_cast hdiv_le
  rw [Metric.tendsto_nhds]
  intro ε hε
  let k : ℕ := max 3 (⌈(8 * A) / ε⌉₊ + 1)
  have hk_ge_3 : 3 ≤ k := le_max_left _ _
  have hk_gt : (8 * A) / ε < (k : ℝ) := by
    have h1 : (8 * A) / ε ≤ (⌈(8 * A) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈(8 * A) / ε⌉₊ < k := by dsimp [k]; omega
    have h2' : (⌈(8 * A) / ε⌉₊ : ℝ) < (k : ℝ) := by exact_mod_cast h2
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h4A_lt : (4 * A) / (k : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hk_pos]
    have h1 := (div_lt_iff₀ hε).mp hk_gt
    linarith
  let L : ℕ → ℝ := fun M ↦
    2 * ((∑ n ∈ Finset.Ico (2 * (M / k) + N₀ + 2) (M + 1),
      (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ M / k)).card : ℝ)) /
      ((M : ℝ) * Real.log (M : ℝ)))
  have hL_tendsto : Tendsto L atTop (𝓝 (2 * ((1 - 2 / (k : ℝ)) * A))) :=
    (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_sum_small_divisors_Ico_div_k_div_mul_log f N₀ k hk_ge_3 hN₀_pos h_root)
  have hL_le_Q : ∀ᶠ M : ℕ in atTop, L M ≤ Q M := by
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hlog_pos : (0 : ℝ) < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hMlog_pos : (0 : ℝ) < (M : ℝ) * Real.log (M : ℝ) := mul_pos hM_pos hlog_pos
    dsimp [L, Q]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hMlog_pos)
    rw [Finset.mul_sum]
    have hsub : Finset.Ico (2 * (M / k) + N₀ + 2) (M + 1) ⊆ Finset.Ico N₀ (M + 1) :=
      Finset.Ico_subset_Ico (by omega) le_rfl
    calc ∑ n ∈ Finset.Ico (2 * (M / k) + N₀ + 2) (M + 1),
          2 * (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ M / k)).card : ℝ)
      _ ≤ ∑ n ∈ Finset.Ico (2 * (M / k) + N₀ + 2) (M + 1), g n := by
          refine Finset.sum_le_sum (fun n hn ↦ ?_)
          simp only [Finset.mem_Ico] at hn
          have hn_N₀ : N₀ ≤ n := by omega
          have hqk_le : M / k ≤ n / 2 := by omega
          have hsq_le : (M / k) ^ 2 ≤ (n / 2) ^ 2 := Nat.pow_le_pow_left hqk_le 2
          have hsq_lt : (M / k) ^ 2 < ⌊f.eval (n : ℤ)⌋₊ :=
            lt_of_le_of_lt hsq_le (h_lower_sq n hn_N₀)
          have hdiv_ge := two_mul_card_filter_le_card_divisors hsq_lt
          have hsigma : σ 0 ⌊f.eval (n : ℤ)⌋₊ = (⌊f.eval (n : ℤ)⌋₊).divisors.card := by
            simp [ArithmeticFunction.sigma_apply]
          change _ ≤ (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)
          rw [hsigma]
          exact_mod_cast hdiv_ge
      _ ≤ ∑ n ∈ Finset.Ico N₀ (M + 1), g n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ ↦ by dsimp [g]; positivity)
  have hU_ev := (Metric.tendsto_nhds.mp hU_tendsto) ε hε
  have hL_ev := (Metric.tendsto_nhds.mp hL_tendsto) (ε / 2) (half_pos hε)
  filter_upwards [hQ_le_U, hL_le_Q, hU_ev, hL_ev] with M hQU hLQ hU_dist hL_dist
  rw [Real.dist_eq] at hU_dist hL_dist ⊢
  have hU_high := (abs_lt.mp hU_dist).2
  have hL_low := (abs_lt.mp hL_dist).1
  have h_alg : 2 * ((1 - 2 / (k : ℝ)) * A) = 2 * A - (4 * A) / (k : ℝ) := by ring
  rw [abs_lt]
  constructor <;> linarith

theorem erdos_975_deg_two_of_tendsto_polyRootCount (f : ℤ[X])
    (hf_deg : f.natDegree = 2) (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    {A : ℝ} (hA_pos : 0 < A)
    (h_root : Tendsto (fun K : ℕ ↦ (∑ d ∈ Finset.Icc 1 K, (polyRootCount f d : ℝ)) / (K : ℝ))
      atTop (𝓝 A)) :
    ∃ c > (0 : ℝ),
      Tendsto (fun x : ℝ ↦ erdos975SumAux f x / (x * Real.log x)) atTop (𝓝 c) :=
  ⟨2 * A, by linarith, erdos_975_deg_two_tendsto_two_mul f hf_deg hf_pos h_root⟩

end Erdos975
