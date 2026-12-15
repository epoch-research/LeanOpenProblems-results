import FormalConjecturesUtil

/-!
# Erdős Problem 975 — Foundational Lemmas and Degree 1 Case
-/

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975

/-- Sum of $\tau(f(n))$ from `0` to `⌊x⌋` for a polynomial $f \in \mathbb{Z}[X]$. -/
noncomputable abbrev erdos975SumAux (f : ℤ[X]) (x : ℝ) : ℝ :=
  ∑ n ≤ ⌊x⌋₊, σ 0 ⌊f.eval ↑n⌋₊

/-- If a non-constant integer polynomial `f` satisfies `1 ≤ f.eval n` for all sufficiently large
integers `n`, then its leading coefficient is strictly positive. -/
theorem leadingCoeff_pos_of_eventually_ge_one (f : ℤ[X]) (hdeg : f.natDegree ≠ 0)
    (hev : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) : 0 < f.leadingCoeff := by
  by_contra! hle
  let P : ℝ[X] := f.map (Int.castRingHom ℝ)
  have hP_deg : 0 < P.degree := by
    rw [Polynomial.degree_map_eq_of_injective (Int.cast_injective)]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
  have hP_lc : P.leadingCoeff ≤ 0 := by
    rw [Polynomial.leadingCoeff_map_of_injective (Int.cast_injective)]
    exact Int.cast_nonpos.mpr hle
  have hbot : Tendsto (fun x : ℝ ↦ P.eval x) atTop atBot :=
    Polynomial.tendsto_atBot_of_leadingCoeff_nonpos P hP_deg hP_lc
  have hbot_int : Tendsto (fun n : ℤ ↦ P.eval (n : ℝ)) atTop atBot :=
    hbot.comp tendsto_intCast_atTop_atTop
  have hev_neg : ∀ᶠ n : ℤ in atTop, P.eval (n : ℝ) ≤ 0 :=
    hbot_int.eventually (eventually_le_atBot 0)
  have hev_pos : ∀ᶠ n : ℤ in atTop, (1 : ℝ) ≤ P.eval (n : ℝ) := by
    filter_upwards [hev] with n hn
    have heval : P.eval (n : ℝ) = ((f.eval n : ℤ) : ℝ) := by
      simp [P, Polynomial.eval_map, Polynomial.eval₂_at_intCast]
    have hn' : (1 : ℝ) ≤ ((f.eval n : ℤ) : ℝ) := by exact_mod_cast hn
    linarith
  rcases (hev_neg.and hev_pos).exists with ⟨n, hn1, hn2⟩
  linarith

theorem tendsto_mul_log_atTop : Tendsto (fun x : ℝ ↦ x * Real.log x) atTop atTop :=
   Filter.Tendsto.atTop_mul_atTop₀ tendsto_id Real.tendsto_log_atTop

theorem tendsto_const_div_mul_log (C : ℝ) :
    Tendsto (fun x : ℝ ↦ C / (x * Real.log x)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_mul_log_atTop

/-- Finite-prefix invariance of the `x * log x` asymptotic. -/
theorem tendsto_sum_Iic_div_mul_log_iff (N₀ : ℕ) (g : ℕ → ℝ) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Iic ⌊x⌋₊, g n) / (x * Real.log x)) atTop (𝓝 c) ↔
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico N₀ (⌊x⌋₊ + 1), g n) / (x * Real.log x)) atTop (𝓝 c) := by
  have heq : (fun x : ℝ ↦ (∑ n ∈ Finset.Iic ⌊x⌋₊, g n) / (x * Real.log x)) =ᶠ[atTop]
      (fun x : ℝ ↦ (∑ n ∈ Finset.range N₀, g n) / (x * Real.log x) +
        (∑ n ∈ Finset.Ico N₀ (⌊x⌋₊ + 1), g n) / (x * Real.log x)) := by
    filter_upwards [eventually_ge_atTop (N₀ : ℝ)] with x hx
    have hN₀ : N₀ ≤ ⌊x⌋₊ + 1 := by
      have : N₀ ≤ ⌊x⌋₊ := Nat.le_floor hx
      omega
    have hIic : Finset.Iic ⌊x⌋₊ = Finset.range (⌊x⌋₊ + 1) := by
      ext k
      simp
    have hsum : ∑ n ∈ Finset.Iic ⌊x⌋₊, g n =
        (∑ n ∈ Finset.range N₀, g n) + ∑ n ∈ Finset.Ico N₀ (⌊x⌋₊ + 1), g n := by
      rw [hIic, ← Finset.sum_range_add_sum_Ico g hN₀]
    rw [hsum, add_div]
  rw [tendsto_congr' heq]
  have hzero := tendsto_const_div_mul_log (∑ n ∈ Finset.range N₀, g n)
  constructor
  · intro h
    simpa using h.sub hzero
  · intro h
    simpa using hzero.add h

theorem coprime_of_dvd_deg_one (f : ℤ[X]) (hdeg1 : f.natDegree = 1) (hirr : Irreducible f)
    (a d n : ℕ) (ha : (a : ℤ) = f.coeff 1) (hdvd : (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + f.coeff 0) :
    a.Coprime d := by
  have hprim : f.IsPrimitive := hirr.isPrimitive (by omega)
  have hf_eq : f = C (f.coeff 1) * X + C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
  let g : ℕ := a.gcd d
  have hga : (g : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a d)
  have hgd : (g : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a d)
  have hg_sum : (g : ℤ) ∣ (a : ℤ) * (n : ℤ) + f.coeff 0 := dvd_trans hgd hdvd
  have hg_an : (g : ℤ) ∣ (a : ℤ) * (n : ℤ) := dvd_mul_of_dvd_left hga (n : ℤ)
  have hgb : (g : ℤ) ∣ f.coeff 0 := (Int.dvd_iff_dvd_of_dvd_add hg_sum).mp hg_an
  have hg_c1 : C (g : ℤ) ∣ C (f.coeff 1) * X := by
    have : C (g : ℤ) ∣ C (f.coeff 1) := map_dvd C (ha ▸ hga)
    exact dvd_mul_of_dvd_left this X
  have hg_c0 : C (g : ℤ) ∣ C (f.coeff 0) := map_dvd C hgb
  have hg_f : C (g : ℤ) ∣ f := by
    rw [hf_eq]
    exact dvd_add hg_c1 hg_c0
  have hunit : IsUnit (g : ℤ) := hprim (g : ℤ) hg_f
  exact Int.isUnit_iff_natAbs_eq.mp hunit

theorem dvd_linear_iff_mod_eq (a d : ℕ) (b : ℤ) (hd : 0 < d) (hcop : a.Coprime d) :
    ∃ r < d, ∀ n : ℕ, (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + b ↔ n % d = r := by
  let x₀ : ℤ := - (a : ℤ).gcdA (d : ℤ) * b
  let r_int : ℤ := x₀ % (d : ℤ)
  have hr_nonneg : 0 ≤ r_int := Int.emod_nonneg _ (by positivity)
  have hr_lt : r_int < (d : ℤ) := Int.emod_lt_of_pos _ (by positivity)
  let r : ℕ := r_int.toNat
  have hr_cast : (r : ℤ) = r_int := Int.toNat_of_nonneg hr_nonneg
  have hr_lt_d : r < d := by omega
  refine ⟨r, hr_lt_d, fun n ↦ ?_⟩
  have hbezout : (1 : ℤ) = (a : ℤ) * (a : ℤ).gcdA (d : ℤ) + (d : ℤ) * (a : ℤ).gcdB (d : ℤ) := by
    have h := Int.gcd_eq_gcd_ab (a : ℤ) (d : ℤ)
    have hgcd : (a : ℤ).gcd (d : ℤ) = 1 := hcop
    simpa [hgcd] using h
  have hr_sol : (d : ℤ) ∣ (a : ℤ) * (r : ℤ) + b := by
    rw [hr_cast]
    have hmod : (d : ℤ) ∣ r_int - x₀ := by
      refine ⟨- (x₀ / (d : ℤ)), ?_⟩
      have hdiv := Int.emod_def x₀ (d : ℤ)
      dsimp [r_int]
      linarith
    have hmul : (d : ℤ) ∣ (a : ℤ) * (r_int - x₀) :=
      dvd_mul_of_dvd_right hmod (a : ℤ)
    have hbase : (d : ℤ) ∣ (a : ℤ) * x₀ + b := by
      refine ⟨b * (a : ℤ).gcdB (d : ℤ), ?_⟩
      dsimp [x₀]
      linear_combination b * hbezout
    have hsum := dvd_add hmul hbase
    have heq : (a : ℤ) * (r_int - x₀) + ((a : ℤ) * x₀ + b) = (a : ℤ) * r_int + b := by ring
    rwa [heq] at hsum
  have hcop_int : IsCoprime (d : ℤ) (a : ℤ) :=
    Nat.Coprime.isCoprime hcop.symm
  constructor
  · intro hn
    have hdiff : (d : ℤ) ∣ (a : ℤ) * ((n : ℤ) - (r : ℤ)) := by
      have hsub := dvd_sub hn hr_sol
      have heq : (a : ℤ) * (n : ℤ) + b - ((a : ℤ) * (r : ℤ) + b) =
          (a : ℤ) * ((n : ℤ) - (r : ℤ)) := by ring
      rwa [heq] at hsub
    have hdvd_nr : (d : ℤ) ∣ (n : ℤ) - (r : ℤ) :=
      hcop_int.dvd_of_dvd_mul_left hdiff
    rcases hdvd_nr with ⟨k, hk⟩
    have hn_eq : (n : ℤ) = (r : ℤ) + (d : ℤ) * k := by linarith
    have hmod_int : (n : ℤ) % (d : ℤ) = (r : ℤ) := by
      rw [hn_eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by omega)]
    exact_mod_cast hmod_int
  · intro hmod
    have hdvd_nr : (d : ℤ) ∣ (n : ℤ) - (r : ℤ) := by
      refine ⟨(n / d : ℕ), ?_⟩
      have hdiv := Nat.div_add_mod n d
      omega
    have hdiff : (d : ℤ) ∣ (a : ℤ) * ((n : ℤ) - (r : ℤ)) :=
      dvd_mul_of_dvd_right hdvd_nr (a : ℤ)
    have hsum := dvd_add hdiff hr_sol
    have heq : (a : ℤ) * ((n : ℤ) - (r : ℤ)) + ((a : ℤ) * (r : ℤ) + b) =
        (a : ℤ) * (n : ℤ) + b := by ring
    rwa [heq] at hsum

theorem card_range_filter_mod_eq_bounds (K d r : ℕ) (hr : r < d) :
    K / d ≤ ((Finset.range K).filter (fun n ↦ n % d = r)).card ∧
    ((Finset.range K).filter (fun n ↦ n % d = r)).card ≤ K / d + 1 := by
  constructor
  · rw [← Finset.card_range (K / d)]
    refine Finset.card_le_card_of_injOn (fun q ↦ q * d + r) (fun q hq ↦ ?_) (fun q₁ _ q₂ _ h ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_range] at hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have h1 : (q + 1) * d ≤ (K / d) * d := Nat.mul_le_mul_right d (by omega)
        have h2 : (K / d) * d ≤ K := Nat.div_mul_le_self K d
        linarith
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    · dsimp at h
      nlinarith
  · rw [← Finset.card_range (K / d + 1)]
    refine Finset.card_le_card_of_injOn (fun n ↦ n / d) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_coe, Finset.mem_range]
      have : n / d ≤ K / d := Nat.div_le_div_right (by omega)
      omega
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
      dsimp at h
      have h1 := Nat.div_add_mod n₁ d
      have h2 := Nat.div_add_mod n₂ d
      rw [← h1, ← h2, h, hn₁.2, hn₂.2]

theorem card_Ico_filter_dvd_bounds (N₀ M a d : ℕ) (b : ℤ) (hN₀ : N₀ ≤ M + 1)
    (hcop : a.Coprime d) (hpos : ∀ n ∈ Finset.Ico N₀ (M + 1), 1 ≤ (a : ℤ) * (n : ℤ) + b) :
    |((((Finset.Ico N₀ (M + 1)).filter (fun (n : ℕ) ↦ (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + b)).card : ℕ) : ℝ) -
      (M : ℝ) / (d : ℝ)| ≤ (N₀ : ℝ) + 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hemp : (Finset.Ico N₀ (M + 1)).filter (fun (n : ℕ) ↦ ((0 : ℕ) : ℤ) ∣ (a : ℤ) * (n : ℤ) + b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn hdvd
      simp only [Nat.cast_zero, zero_dvd_iff] at hdvd
      have := hpos n hn
      omega
    rw [hemp]
    simp
    positivity
  · rcases dvd_linear_iff_mod_eq a d b hd hcop with ⟨r, hr, hiff⟩
    have hfilter_eq : (Finset.Ico N₀ (M + 1)).filter (fun (n : ℕ) ↦ (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + b) =
        (Finset.Ico N₀ (M + 1)).filter (fun (n : ℕ) ↦ n % d = r) := by
      ext n
      simp [hiff n]
    rw [hfilter_eq]
    have hsplit : ((Finset.range (M + 1)).filter (fun n ↦ n % d = r)).card =
        ((Finset.range N₀).filter (fun n ↦ n % d = r)).card +
        ((Finset.Ico N₀ (M + 1)).filter (fun n ↦ n % d = r)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      · rw [Finset.disjoint_left]
        intro n hn₁ hn₂
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hn₁ hn₂
        omega
    have hN₀_le : ((Finset.range N₀).filter (fun n ↦ n % d = r)).card ≤ N₀ := by
      calc ((Finset.range N₀).filter (fun n ↦ n % d = r)).card
        _ ≤ (Finset.range N₀).card := Finset.card_filter_le _ _
        _ = N₀ := Finset.card_range N₀
    have hM_bounds := card_range_filter_mod_eq_bounds (M + 1) d r hr
    let S := ((Finset.Ico N₀ (M + 1)).filter (fun n ↦ n % d = r)).card
    let Q := (M + 1) / d
    have hS_lower : (Q : ℝ) - (N₀ : ℝ) ≤ (S : ℝ) := by
      have : Q ≤ N₀ + S := by omega
      exact_mod_cast (by omega : (Q : ℤ) - (N₀ : ℤ) ≤ (S : ℤ))
    have hS_upper : (S : ℝ) ≤ (Q : ℝ) + 1 := by
      have : S ≤ Q + 1 := by omega
      exact_mod_cast this
    have hQd_le : (Q : ℝ) * (d : ℝ) ≤ (M : ℝ) + 1 := by
      have : Q * d ≤ M + 1 := Nat.div_mul_le_self (M + 1) d
      exact_mod_cast this
    have hQd_gt : (M : ℝ) + 1 - (d : ℝ) ≤ (Q : ℝ) * (d : ℝ) := by
      have hdiv := Nat.div_add_mod (M + 1) d
      have hmod_lt : (M + 1) % d < d := Nat.mod_lt (M + 1) hd
      have : M + 1 ≤ Q * d + d := by
        dsimp [Q]
        nlinarith
      have hcast : (M : ℝ) + 1 ≤ (Q : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast this
      linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hQ_le : (Q : ℝ) ≤ (M : ℝ) / (d : ℝ) + 1 := by
      rw [ ← div_le_div_iff_of_pos_right hd_pos ] at hQd_le
      have h1 : (1 : ℝ) / (d : ℝ) ≤ 1 := by
        rw [div_le_iff₀ hd_pos]
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have h2 : ((Q : ℝ) * (d : ℝ)) / (d : ℝ) = (Q : ℝ) := mul_div_cancel_right₀ (Q : ℝ) (by positivity)
      have h3 : ((M : ℝ) + 1) / (d : ℝ) = (M : ℝ) / (d : ℝ) + 1 / (d : ℝ) := add_div _ _ _
      linarith
    have hQ_ge : (M : ℝ) / (d : ℝ) - 1 ≤ (Q : ℝ) := by
      have h1 : (M : ℝ) - (d : ℝ) ≤ (Q : ℝ) * (d : ℝ) := by linarith
      have h2 := (div_le_div_iff_of_pos_right hd_pos).mpr h1
      have h3 : ((Q : ℝ) * (d : ℝ)) / (d : ℝ) = (Q : ℝ) := mul_div_cancel_right₀ (Q : ℝ) (by positivity)
      have h4 : ((M : ℝ) - (d : ℝ)) / (d : ℝ) = (M : ℝ) / (d : ℝ) - 1 := by
        rw [sub_div, div_self (by positivity)]
      linarith
    rw [abs_le]
    constructor <;> linarith

theorem natFloor_int_eq_toNat (z : ℤ) (hz : 0 ≤ z) : ⌊z⌋₊ = z.toNat := by
  rw [Nat.floor_eq_iff hz]
  omega

theorem sum_sigma_Ico_eq_sum_coprime (f : ℤ[X]) (hdeg1 : f.natDegree = 1) (hirr : Irreducible f)
    (N₀ M a K : ℕ) (ha_pos : 0 < a) (ha : (a : ℤ) = f.coeff 1)
    (hK : M + (f.coeff 0).natAbs + 1 ≤ K)
    (hpos : ∀ n ∈ Finset.Ico N₀ (M + 1), 1 ≤ (a : ℤ) * (n : ℤ) + f.coeff 0) :
    ∑ n ∈ Finset.Ico N₀ (M + 1), (σ 0 ⌊(a : ℤ) * (n : ℤ) + f.coeff 0⌋₊ : ℝ) =
      ∑ d ∈ (Finset.range (a * K)).filter a.Coprime,
        ((((Finset.Ico N₀ (M + 1)).filter (fun (n : ℕ) ↦ (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + f.coeff 0)).card : ℕ) : ℝ) := by
  classical
  let b : ℤ := f.coeff 0
  let D := (Finset.range (a * K)).filter a.Coprime
  have hterm : ∀ n ∈ Finset.Ico N₀ (M + 1),
      (σ 0 ⌊(a : ℤ) * (n : ℤ) + b⌋₊ : ℝ) =
        ∑ d ∈ D, if (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + b then (1 : ℝ) else 0 := by
    intro n hn
    have hzn : 1 ≤ (a : ℤ) * (n : ℤ) + b := hpos n hn
    let m : ℕ := ⌊(a : ℤ) * (n : ℤ) + b⌋₊
    have hm_eq : m = ((a : ℤ) * (n : ℤ) + b).toNat :=
      natFloor_int_eq_toNat _ (by omega)
    have hm_cast : (m : ℤ) = (a : ℤ) * (n : ℤ) + b := by omega
    have hm_pos : 0 < m := by omega
    have hn_le_M : n ≤ M := by
      simp only [Finset.mem_Ico] at hn
      omega
    have hm_lt : m < a * K := by
      have h1 : (m : ℤ) ≤ (a : ℤ) * (M : ℤ) + (b.natAbs : ℤ) := by
        have : (n : ℤ) ≤ (M : ℤ) := by exact_mod_cast hn_le_M
        have : (a : ℤ) * (n : ℤ) ≤ (a : ℤ) * (M : ℤ) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        have : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
        linarith
      have h2 : (a : ℤ) * (M : ℤ) + (b.natAbs : ℤ) < (a : ℤ) * (K : ℤ) := by
        have hK' : (M : ℤ) + (b.natAbs : ℤ) + 1 ≤ (K : ℤ) := by exact_mod_cast hK
        have ha' : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha_pos
        nlinarith
      exact_mod_cast (by linarith : (m : ℤ) < (a : ℤ) * (K : ℤ))
    have hdiv_eq : m.divisors = D.filter (fun (d : ℕ) ↦ (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + b) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range, D]
      constructor
      · rintro ⟨hd_dvd, _⟩
        have hd_le : d ≤ m := Nat.le_of_dvd hm_pos hd_dvd
        have hd_dvd_int : (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + b := by
          rw [← hm_cast]
          exact Int.natCast_dvd_natCast.mpr hd_dvd
        refine ⟨⟨by omega, coprime_of_dvd_deg_one f hdeg1 hirr a d n ha hd_dvd_int⟩, hd_dvd_int⟩
      · rintro ⟨_, hd_dvd_int⟩
        rw [← hm_cast] at hd_dvd_int
        exact ⟨Int.natCast_dvd_natCast.mp hd_dvd_int, by omega⟩
    have hsigma : σ 0 m = m.divisors.card := by
      simp [ArithmeticFunction.sigma_apply]
    change (σ 0 m : ℝ) = _
    rw [hsigma, hdiv_eq, Finset.card_filter]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ ↦ ?_)
  rw [Finset.card_filter]
  push_cast
  rfl

theorem sum_sigma_Ico_approx (f : ℤ[X]) (hdeg1 : f.natDegree = 1) (hirr : Irreducible f)
    (N₀ M a K : ℕ) (hN₀ : N₀ ≤ M + 1) (ha_pos : 0 < a) (ha : (a : ℤ) = f.coeff 1)
    (hK : M + (f.coeff 0).natAbs + 1 ≤ K)
    (hpos : ∀ n ∈ Finset.Ico N₀ (M + 1), 1 ≤ (a : ℤ) * (n : ℤ) + f.coeff 0) :
    |(∑ n ∈ Finset.Ico N₀ (M + 1), (σ 0 ⌊(a : ℤ) * (n : ℤ) + f.coeff 0⌋₊ : ℝ)) -
      (M : ℝ) * (∑ d ∈ (Finset.range (a * K)).filter a.Coprime, 1 / (d : ℝ))| ≤
        ((N₀ : ℝ) + 2) * (a : ℝ) * (K : ℝ) := by
  rw [sum_sigma_Ico_eq_sum_coprime f hdeg1 hirr N₀ M a K ha_pos ha hK hpos, Finset.mul_sum]
  let D := (Finset.range (a * K)).filter a.Coprime
  have hsub : (∑ d ∈ D, ((((Finset.Ico N₀ (M + 1)).filter (fun (n : ℕ) ↦ (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + f.coeff 0)).card : ℕ) : ℝ)) -
      (∑ d ∈ D, (M : ℝ) * (1 / (d : ℝ))) =
      ∑ d ∈ D, (((((Finset.Ico N₀ (M + 1)).filter (fun (n : ℕ) ↦ (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + f.coeff 0)).card : ℕ) : ℝ) -
        (M : ℝ) / (d : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ ↦ ?_)
    ring
  rw [hsub]
  calc |∑ d ∈ D, (((((Finset.Ico N₀ (M + 1)).filter (fun (n : ℕ) ↦ (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + f.coeff 0)).card : ℕ) : ℝ) -
        (M : ℝ) / (d : ℝ))|
    _ ≤ ∑ d ∈ D, |((((Finset.Ico N₀ (M + 1)).filter (fun (n : ℕ) ↦ (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + f.coeff 0)).card : ℕ) : ℝ) -
        (M : ℝ) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ D, ((N₀ : ℝ) + 2) := by
        refine Finset.sum_le_sum (fun d hd ↦ ?_)
        simp only [Finset.mem_filter, D] at hd
        exact card_Ico_filter_dvd_bounds N₀ M a d (f.coeff 0) hN₀ hd.2 hpos
    _ = (D.card : ℝ) * ((N₀ : ℝ) + 2) := by simp; ring
    _ ≤ ((a * K : ℕ) : ℝ) * ((N₀ : ℝ) + 2) := by
        have hle : D.card ≤ a * K := by
          calc D.card ≤ (Finset.range (a * K)).card := Finset.card_filter_le _ _
            _ = a * K := Finset.card_range _
        have hle' : (D.card : ℝ) ≤ ((a * K : ℕ) : ℝ) := by exact_mod_cast hle
        exact mul_le_mul_of_nonneg_right hle' (by positivity)
    _ = ((N₀ : ℝ) + 2) * (a : ℝ) * (K : ℝ) := by
        push_cast
        ring

theorem log_step_bounds (k : ℕ) (hk : 1 ≤ k) :
    1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ∧
    Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlog : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) = Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
    rw [Real.log_div (by positivity) (by positivity)]
  rw [hlog]
  have hu_pos : (0 : ℝ) < ((k : ℝ) + 1) / (k : ℝ) := by positivity
  constructor
  · have h1 := Real.one_sub_inv_le_log_of_pos hu_pos
    have h2 : 1 - (((k : ℝ) + 1) / (k : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) := by
      rw [inv_div]
      field_simp
      ring
    linarith
  · have h1 := Real.log_le_sub_one_of_pos hu_pos
    have h2 : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
      field_simp
      ring
    linarith

theorem sum_Ico_log_sub (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico 1 K, (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) = Real.log (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    push_cast
    ring

theorem sum_Ico_inv_sub (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico 1 K, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 1 - 1 / (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    push_cast
    ring

theorem harmonic_Ico_bounds (K : ℕ) (hK : 1 ≤ K) :
    Real.log (K : ℝ) - 1 ≤ ∑ k ∈ Finset.Ico 1 K, 1 / ((k : ℝ) + 1) ∧
    ∑ k ∈ Finset.Ico 1 K, 1 / (k : ℝ) ≤ Real.log (K : ℝ) + 1 := by
  have h1 : ∑ k ∈ Finset.Ico 1 K, 1 / ((k : ℝ) + 1) ≤ Real.log (K : ℝ) := by
    rw [← sum_Ico_log_sub K hK]
    refine Finset.sum_le_sum (fun k hk ↦ ?_)
    simp only [Finset.mem_Ico] at hk
    exact (log_step_bounds k hk.1).1
  have h2 : Real.log (K : ℝ) ≤ ∑ k ∈ Finset.Ico 1 K, 1 / (k : ℝ) := by
    rw [← sum_Ico_log_sub K hK]
    refine Finset.sum_le_sum (fun k hk ↦ ?_)
    simp only [Finset.mem_Ico] at hk
    exact (log_step_bounds k hk.1).2
  have hdiff : (∑ k ∈ Finset.Ico 1 K, 1 / (k : ℝ)) - (∑ k ∈ Finset.Ico 1 K, 1 / ((k : ℝ) + 1)) =
      1 - 1 / (K : ℝ) := by
    rw [← Finset.sum_sub_distrib, sum_Ico_inv_sub K hK]
  have hK_pos : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
  constructor <;> linarith

theorem sum_inv_arith_prog_bounds (a r K : ℕ) (ha : 0 < a) (hr : r < a) (hK : 1 ≤ K) :
    (1 / (a : ℝ)) * (Real.log (K : ℝ) - 1) ≤
      ∑ k ∈ Finset.range K, 1 / ((a : ℝ) * (k : ℝ) + (r : ℝ)) ∧
    ∑ k ∈ Finset.range K, 1 / ((a : ℝ) * (k : ℝ) + (r : ℝ)) ≤
      (1 / (a : ℝ)) * Real.log (K : ℝ) + 2 := by
  have hsplit : ∑ k ∈ Finset.range K, 1 / ((a : ℝ) * (k : ℝ) + (r : ℝ)) =
      1 / (r : ℝ) + ∑ k ∈ Finset.Ico 1 K, 1 / ((a : ℝ) * (k : ℝ) + (r : ℝ)) := by
    rw [← Finset.sum_range_add_sum_Ico _ hK]
    simp
  rw [hsplit]
  have hr0_nonneg : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
  have hr0_le_one : 1 / (r : ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp
    · rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      linarith
  have hIco_lower : (1 / (a : ℝ)) * (∑ k ∈ Finset.Ico 1 K, 1 / ((k : ℝ) + 1)) ≤
      ∑ k ∈ Finset.Ico 1 K, 1 / ((a : ℝ) * (k : ℝ) + (r : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk ↦ ?_)
    simp only [Finset.mem_Ico] at hk
    have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have ha_pos : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hr_le : (r : ℝ) ≤ (a : ℝ) := by
      have : r ≤ a := by omega
      exact_mod_cast this
    rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hIco_upper : ∑ k ∈ Finset.Ico 1 K, 1 / ((a : ℝ) * (k : ℝ) + (r : ℝ)) ≤
      (1 / (a : ℝ)) * (∑ k ∈ Finset.Ico 1 K, 1 / (k : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk ↦ ?_)
    simp only [Finset.mem_Ico] at hk
    have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have ha_pos : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := by positivity
    rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hharm := harmonic_Ico_bounds K hK
  have ha_inv_pos : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
  have ha_inv_le_one : 1 / (a : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have hlow := mul_le_mul_of_nonneg_left hharm.1 ha_inv_pos
  have hhigh := mul_le_mul_of_nonneg_left hharm.2 ha_inv_pos
  constructor <;> linarith

theorem coprime_mul_add_right (a k r : ℕ) : a.Coprime (a * k + r) ↔ a.Coprime r := by
  rw [Nat.Coprime, Nat.Coprime, Nat.add_comm, Nat.mul_comm, Nat.gcd_add_mul_right_right]

theorem sum_coprime_range_mul_eq (a K : ℕ) (g : ℕ → ℝ) :
    ∑ d ∈ (Finset.range (a * K)).filter a.Coprime, g d =
      ∑ r ∈ (Finset.range a).filter a.Coprime, ∑ k ∈ Finset.range K, g (a * k + r) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : (Finset.range (a * (K + 1))).filter a.Coprime =
        (Finset.range (a * K)).filter a.Coprime ∪
          (Finset.Ico (a * K) (a * K + a)).filter a.Coprime := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      constructor
      · rintro ⟨hd, hcop⟩
        have : d < a * K ∨ a * K ≤ d ∧ d < a * K + a := by
          have : a * (K + 1) = a * K + a := by ring
          omega
        tauto
      · rintro (⟨hd, hcop⟩ | ⟨⟨_, hd⟩, hcop⟩)
        · refine ⟨?_, hcop⟩
          have : a * (K + 1) = a * K + a := by ring
          omega
        · refine ⟨?_, hcop⟩
          have : a * (K + 1) = a * K + a := by ring
          omega
    have hdisj : Disjoint ((Finset.range (a * K)).filter a.Coprime)
        ((Finset.Ico (a * K) (a * K + a)).filter a.Coprime) := by
      rw [Finset.disjoint_left]
      intro d hd₁ hd₂
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hd₁ hd₂
      omega
    rw [hsplit, Finset.sum_union hdisj, ih]
    have hlast : ∑ d ∈ (Finset.Ico (a * K) (a * K + a)).filter a.Coprime, g d =
        ∑ r ∈ (Finset.range a).filter a.Coprime, g (a * K + r) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl (fun r _ ↦ ?_)
      simp
    rw [hlast, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ ↦ ?_)
    rw [Finset.sum_range_succ]

theorem sum_inv_coprime_bounds (a K : ℕ) (ha : 0 < a) (hK : 1 ≤ K) :
    |(∑ d ∈ (Finset.range (a * K)).filter a.Coprime, 1 / (d : ℝ)) -
      ((a.totient : ℝ) / (a : ℝ)) * Real.log (K : ℝ)| ≤ 2 * (a : ℝ) := by
  rw [sum_coprime_range_mul_eq a K (fun d ↦ 1 / (d : ℝ))]
  let R := (Finset.range a).filter a.Coprime
  have hcard : (R.card : ℝ) = (a.totient : ℝ) := by
    exact_mod_cast (Nat.totient_eq_card_coprime a).symm
  have hlow_sum : ∑ _r ∈ R, (1 / (a : ℝ)) * (Real.log (K : ℝ) - 1) ≤
      ∑ r ∈ R, ∑ k ∈ Finset.range K, 1 / ((a * k + r : ℕ) : ℝ) := by
    refine Finset.sum_le_sum (fun r hr ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_range, R] at hr
    have h := (sum_inv_arith_prog_bounds a r K ha hr.1 hK).1
    simpa [Nat.cast_add, Nat.cast_mul] using h
  have hhigh_sum : ∑ r ∈ R, ∑ k ∈ Finset.range K, 1 / ((a * k + r : ℕ) : ℝ) ≤
      ∑ _r ∈ R, ((1 / (a : ℝ)) * Real.log (K : ℝ) + 2) := by
    refine Finset.sum_le_sum (fun r hr ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_range, R] at hr
    have h := (sum_inv_arith_prog_bounds a r K ha hr.1 hK).2
    simpa [Nat.cast_add, Nat.cast_mul] using h
  simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hlow_sum hhigh_sum
  have htot_le : (a.totient : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast Nat.totient_le a
  have htot_nonneg : (0 : ℝ) ≤ (a.totient : ℝ) := by positivity
  have ha_inv_pos : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
  have hprod_le : (a.totient : ℝ) * (1 / (a : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have h1 : (a.totient : ℝ) * ((1 / (a : ℝ)) * (Real.log (K : ℝ) - 1)) =
      ((a.totient : ℝ) / (a : ℝ)) * Real.log (K : ℝ) - (a.totient : ℝ) * (1 / (a : ℝ)) := by ring
  have h2 : (a.totient : ℝ) * ((1 / (a : ℝ)) * Real.log (K : ℝ) + 2) =
      ((a.totient : ℝ) / (a : ℝ)) * Real.log (K : ℝ) + 2 * (a.totient : ℝ) := by ring
  have ha_ge_one : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  rw [abs_le]
  constructor <;> linarith

theorem deg_one_pointwise_bound (S H M K N₀ a B c x : ℝ)
    (hx_pos : 0 < x) (hlog_pos : 0 < Real.log x) (hc_pos : 0 ≤ c) (ha_pos : 0 ≤ a)
    (hN₀_pos : 0 ≤ N₀) (hB_pos : 1 ≤ B)
    (hM_le : M ≤ x) (hM_ge : x - 1 ≤ M) (hM_nonneg : 0 ≤ M)
    (hK_le : K ≤ (1 + B) * x)
    (hlog_ge : Real.log x ≤ Real.log K) (hlog_le : Real.log K ≤ Real.log x + B)
    (happrox1 : |S - M * H| ≤ (N₀ + 2) * a * K)
    (happrox2 : |H - c * Real.log K| ≤ 2 * a) :
    |S / (x * Real.log x) - c| ≤
      (((N₀ + 2) * a * (1 + B) + 2 * a + c * B) / Real.log x) + c / x := by
  have hxlog_pos : 0 < x * Real.log x := mul_pos hx_pos hlog_pos
  rcases abs_le.mp happrox1 with ⟨h1_low, h1_high⟩
  rcases abs_le.mp happrox2 with ⟨h2_low, h2_high⟩
  have hMH_low : M * (c * Real.log K - 2 * a) ≤ M * H :=
    mul_le_mul_of_nonneg_left (by linarith) hM_nonneg
  have hMH_high : M * H ≤ M * (c * Real.log K + 2 * a) :=
    mul_le_mul_of_nonneg_left (by linarith) hM_nonneg
  have hMc_nonneg : 0 ≤ M * c := mul_nonneg hM_nonneg hc_pos
  have hlogK_low : (M * c) * Real.log x ≤ (M * c) * Real.log K :=
    mul_le_mul_of_nonneg_left hlog_ge hMc_nonneg
  have hlogK_high : (M * c) * Real.log K ≤ (M * c) * (Real.log x + B) :=
    mul_le_mul_of_nonneg_left hlog_le hMc_nonneg
  have hclog_nonneg : 0 ≤ c * Real.log x := mul_nonneg hc_pos (le_of_lt hlog_pos)
  have hMx_low : (x - 1) * (c * Real.log x) ≤ M * (c * Real.log x) :=
    mul_le_mul_of_nonneg_right hM_ge hclog_nonneg
  have hMx_high : M * (c * Real.log x) ≤ x * (c * Real.log x) :=
    mul_le_mul_of_nonneg_right hM_le hclog_nonneg
  have herr1 : ((N₀ + 2) * a) * K ≤ ((N₀ + 2) * a) * ((1 + B) * x) :=
    mul_le_mul_of_nonneg_left hK_le (by positivity)
  have herr2 : M * (2 * a) ≤ x * (2 * a) :=
    mul_le_mul_of_nonneg_right hM_le (by positivity)
  have herr3 : M * (c * B) ≤ x * (c * B) :=
    mul_le_mul_of_nonneg_right hM_le (by positivity)
  let C₁ : ℝ := (N₀ + 2) * a * (1 + B) + 2 * a + c * B
  have hS_diff_abs : |S - c * (x * Real.log x)| ≤ C₁ * x + c * Real.log x := by
    rw [abs_le]
    dsimp [C₁]
    constructor <;> linarith
  have hdiv_eq : S / (x * Real.log x) - c = (S - c * (x * Real.log x)) / (x * Real.log x) := by
    rw [sub_div, mul_div_cancel_right₀ _ (by positivity)]
  have hrhs_eq : (C₁ * x + c * Real.log x) / (x * Real.log x) = C₁ / Real.log x + c / x := by
    rw [add_div]
    congr 1
    · rw [mul_comm x (Real.log x), mul_div_mul_right _ _ (by positivity)]
    · rw [mul_div_mul_right _ _ (by positivity)]
  rw [hdiv_eq, abs_div, abs_of_pos hxlog_pos, ← hrhs_eq]
  exact div_le_div_of_nonneg_right hS_diff_abs (by positivity)

/-- **Erdős Problem 975 for Degree 1 Polynomials**:
For any irreducible degree-1 polynomial `f : ℤ[X]` with `1 ≤ f.eval n` for all sufficiently large `n`,
there exists `c > 0` (namely `φ(a) / a` where `a = f.leadingCoeff`) such that
`(∑ n ≤ ⌊x⌋₊, σ 0 ⌊f.eval ↑n⌋₊) / (x * log x) → c` as `x → ∞`. -/
theorem erdos_975_deg_one (f : ℤ[X]) (hdeg1 : f.natDegree = 1) (hirr : Irreducible f)
    (hev : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ erdos975SumAux f x / (x * log x)) atTop (𝓝 c) := by
  have hlc_pos : 0 < f.leadingCoeff :=
    leadingCoeff_pos_of_eventually_ge_one f (by omega) hev
  have hlc_eq : f.leadingCoeff = f.coeff 1 := by
    rw [Polynomial.leadingCoeff, hdeg1]
  have ha_int_pos : 0 < f.coeff 1 := hlc_eq ▸ hlc_pos
  let a : ℕ := (f.coeff 1).toNat
  have ha_cast : (a : ℤ) = f.coeff 1 := Int.toNat_of_nonneg (by omega)
  have ha_pos : 0 < a := by omega
  have htot_pos : 0 < a.totient := Nat.totient_pos.mpr ha_pos
  let c : ℝ := (a.totient : ℝ) / (a : ℝ)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, ?_⟩
  have hf_eval : ∀ z : ℤ, f.eval z = (a : ℤ) * z + f.coeff 0 := by
    intro z
    have hf_eq := Polynomial.eq_X_add_C_of_natDegree_le_one (p := f) (by omega)
    conv_lhs => rw [hf_eq]
    simp [ha_cast]
  rcases Filter.eventually_atTop.mp hev with ⟨Z₀, hZ₀⟩
  let N₀ : ℕ := Z₀.toNat + 1
  have hN₀_eval : ∀ n : ℕ, N₀ ≤ n → 1 ≤ (a : ℤ) * (n : ℤ) + f.coeff 0 := by
    intro n hn
    rw [← hf_eval (n : ℤ)]
    exact hZ₀ (n : ℤ) (by omega)
  let g : ℕ → ℝ := fun n ↦ (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)
  change Tendsto (fun x ↦ (∑ n ∈ Finset.Iic ⌊x⌋₊, g n) / (x * Real.log x)) atTop (𝓝 c)
  rw [tendsto_sum_Iic_div_mul_log_iff N₀ g c]
  let B : ℕ := (f.coeff 0).natAbs + 1
  let C₁ : ℝ := ((N₀ : ℝ) + 2) * (a : ℝ) * (1 + (B : ℝ)) + 2 * (a : ℝ) + c * (B : ℝ)
  have hbound : ∀ᶠ x : ℝ in atTop,
      |(∑ n ∈ Finset.Ico N₀ (⌊x⌋₊ + 1), g n) / (x * Real.log x) - c| ≤
        C₁ / Real.log x + c / x := by
    filter_upwards [eventually_ge_atTop (max (N₀ : ℝ) 2)] with x hx
    have hx_ge_N₀ : (N₀ : ℝ) ≤ x := le_trans (le_max_left _ _) hx
    have hx_ge_two : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
    have hx_pos : (0 : ℝ) < x := by linarith
    have hlog_pos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
    let M : ℕ := ⌊x⌋₊
    let K : ℕ := M + B
    have hN₀_le_M : N₀ ≤ M := Nat.le_floor hx_ge_N₀
    have hN₀_le_M1 : N₀ ≤ M + 1 := by omega
    have hK_ge_one : 1 ≤ K := by dsimp [K, B]; omega
    have hM_le_x : (M : ℝ) ≤ x := Nat.floor_le (by positivity)
    have hx_lt_M1 : x < (M : ℝ) + 1 := Nat.lt_floor_add_one x
    have hB_ge_one : (1 : ℝ) ≤ (B : ℝ) := by
      have : 1 ≤ B := by dsimp [B]; omega
      exact_mod_cast this
    have hK_cast : (K : ℝ) = (M : ℝ) + (B : ℝ) := by push_cast [K]; rfl
    have hx_le_K : x ≤ (K : ℝ) := by linarith
    have hK_le_xB : (K : ℝ) ≤ x + (B : ℝ) := by linarith
    have hK_le_mul : (K : ℝ) ≤ (1 + (B : ℝ)) * x := by
      calc (K : ℝ) ≤ x + (B : ℝ) := hK_le_xB
        _ ≤ x + (B : ℝ) * x := by
          have : (B : ℝ) * 1 ≤ (B : ℝ) * x := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        _ = (1 + (B : ℝ)) * x := by ring
    have hlog_ge : Real.log x ≤ Real.log (K : ℝ) :=
      Real.log_le_log hx_pos hx_le_K
    have hlog_le : Real.log (K : ℝ) ≤ Real.log x + (B : ℝ) := by
      have hdiv_pos : (0 : ℝ) < (K : ℝ) / x := by positivity
      have h1 := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div (by positivity) (by positivity)] at h1
      have h2 : (K : ℝ) / x - 1 ≤ (B : ℝ) / x := by
        rw [div_sub_one (by positivity)]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h3 : (B : ℝ) / x ≤ (B : ℝ) := by
        rw [div_le_iff₀ hx_pos]
        have : (B : ℝ) * 1 ≤ (B : ℝ) * x := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      linarith
    have hpos_Ico : ∀ n ∈ Finset.Ico N₀ (M + 1), 1 ≤ (a : ℤ) * (n : ℤ) + f.coeff 0 := by
      intro n hn
      simp only [Finset.mem_Ico] at hn
      exact hN₀_eval n hn.1
    have hsum_eq : ∑ n ∈ Finset.Ico N₀ (M + 1), g n =
        ∑ n ∈ Finset.Ico N₀ (M + 1), (σ 0 ⌊(a : ℤ) * (n : ℤ) + f.coeff 0⌋₊ : ℝ) := by
      refine Finset.sum_congr rfl (fun n _ ↦ ?_)
      dsimp [g]
      rw [hf_eval]
    have happrox1 := sum_sigma_Ico_approx f hdeg1 hirr N₀ M a K hN₀_le_M1 ha_pos ha_cast
      (by dsimp [K, B]; omega) hpos_Ico
    rw [← hsum_eq] at happrox1
    have happrox2 := sum_inv_coprime_bounds a K ha_pos hK_ge_one
    exact deg_one_pointwise_bound
      (∑ n ∈ Finset.Ico N₀ (M + 1), g n)
      (∑ d ∈ (Finset.range (a * K)).filter a.Coprime, 1 / (d : ℝ))
      (M : ℝ) (K : ℝ) (N₀ : ℝ) (a : ℝ) (B : ℝ) c x
      hx_pos hlog_pos (le_of_lt hc_pos) (by positivity) (by positivity) hB_ge_one
      hM_le_x (by linarith) (by positivity) hK_le_mul hlog_ge hlog_le happrox1 happrox2
  have hzero_rhs : Tendsto (fun x : ℝ ↦ C₁ / Real.log x + c / x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add
      (tendsto_const_nhds.div_atTop tendsto_id)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) hbound hzero_rhs

theorem erdos_975_deg_one' (f : ℤ[X]) (hdeg1 : f.natDegree = 1) (hirr : Irreducible f)
    (hev : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ (∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)) / (x * log x)) atTop (𝓝 c) :=
  erdos_975_deg_one f hdeg1 hirr hev

end Erdos975
