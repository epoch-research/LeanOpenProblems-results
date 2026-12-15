import Submission.Basic

/-!
# Erdős Problem 975 — Polynomial Root Counts Modulo `d` and Cesàro-to-Harmonic Limit
-/

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975

/-- Number of roots of `f(X) ≡ 0 (mod d)` in `{0, 1, ..., d - 1}`. -/
def polyRootCount (f : ℤ[X]) (d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun r : ℕ ↦ (d : ℤ) ∣ f.eval (r : ℤ))).card

theorem polyRootCount_zero (f : ℤ[X]) : polyRootCount f 0 = 0 := by
  simp [polyRootCount]

theorem polyRootCount_one (f : ℤ[X]) : polyRootCount f 1 = 1 := by
  simp [polyRootCount]

theorem polyRootCount_le (f : ℤ[X]) (d : ℕ) : polyRootCount f d ≤ d := by
  calc polyRootCount f d
    _ ≤ (Finset.range d).card := Finset.card_filter_le _ _
    _ = d := Finset.card_range d

theorem dvd_eval_iff_of_dvd_sub (f : ℤ[X]) (d a b : ℤ) (h : d ∣ a - b) :
    d ∣ f.eval a ↔ d ∣ f.eval b := by
  have hdiff : d ∣ f.eval a - f.eval b := dvd_trans h (sub_dvd_eval_sub a b f)
  constructor
  · intro ha
    have hsub := dvd_sub ha hdiff
    have heq : f.eval a - (f.eval a - f.eval b) = f.eval b := by ring
    rwa [heq] at hsub
  · intro hb
    have hadd := dvd_add hdiff hb
    have heq : f.eval a - f.eval b + f.eval b = f.eval a := by ring
    rwa [heq] at hadd

theorem dvd_eval_iff_dvd_eval_mod (f : ℤ[X]) (d n : ℕ) :
    (d : ℤ) ∣ f.eval (n : ℤ) ↔ (d : ℤ) ∣ f.eval ((n % d : ℕ) : ℤ) := by
  apply dvd_eval_iff_of_dvd_sub
  refine ⟨(n / d : ℕ), ?_⟩
  have hdiv := Nat.div_add_mod n d
  omega

theorem polyRootCount_mul_of_coprime (f : ℤ[X]) {m n : ℕ} (hcop : m.Coprime n) :
    polyRootCount f (m * n) = polyRootCount f m * polyRootCount f n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [polyRootCount_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [polyRootCount_zero]
  let Smn := (Finset.range (m * n)).filter (fun r : ℕ ↦ ((m * n : ℕ) : ℤ) ∣ f.eval (r : ℤ))
  let Sm := (Finset.range m).filter (fun r : ℕ ↦ (m : ℤ) ∣ f.eval (r : ℤ))
  let Sn := (Finset.range n).filter (fun r : ℕ ↦ (n : ℤ) ∣ f.eval (r : ℤ))
  change Smn.card = Sm.card * Sn.card
  rw [← Finset.card_product]
  refine Finset.card_nbij (fun r ↦ (r % m, r % n)) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Smn] at hr
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range, Sm, Sn]
    have hm_dvd : (m : ℤ) ∣ f.eval (r : ℤ) := by
      refine dvd_trans ⟨(n : ℤ), ?_⟩ hr.2
      push_cast
      ring
    have hn_dvd : (n : ℤ) ∣ f.eval (r : ℤ) := by
      refine dvd_trans ⟨(m : ℤ), ?_⟩ hr.2
      push_cast
      ring
    exact ⟨⟨Nat.mod_lt r hm, (dvd_eval_iff_dvd_eval_mod f m r).mp hm_dvd⟩,
      ⟨Nat.mod_lt r hn, (dvd_eval_iff_dvd_eval_mod f n r).mp hn_dvd⟩⟩
  · intro r₁ hr₁ r₂ hr₂ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Smn] at hr₁ hr₂
    simp only [Prod.mk.injEq] at h
    have hmod : r₁ ≡ r₂ [MOD m * n] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h.1, h.2⟩
    have hlt₁ : r₁ % (m * n) = r₁ := Nat.mod_eq_of_lt hr₁.1
    have hlt₂ : r₂ % (m * n) = r₂ := Nat.mod_eq_of_lt hr₂.1
    rw [Nat.ModEq, hlt₁, hlt₂] at hmod
    exact hmod
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range, Sm, Sn] at hab
    rcases hab with ⟨⟨ha_lt, ha_dvd⟩, ⟨hb_lt, hb_dvd⟩⟩
    let crt := Nat.chineseRemainder hcop a b
    let r := crt.val % (m * n)
    have hrm : r % m = a := by
      dsimp [r]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m n)]
      have h1 : crt.val % m = a % m := crt.property.1
      rw [h1, Nat.mod_eq_of_lt ha_lt]
    have hrn : r % n = b := by
      dsimp [r]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left n m)]
      have h1 : crt.val % n = b % n := crt.property.2
      rw [h1, Nat.mod_eq_of_lt hb_lt]
    refine ⟨r, ?_, Prod.ext hrm hrn⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Smn]
    refine ⟨Nat.mod_lt _ (Nat.mul_pos hm hn), ?_⟩
    have hm_dvd : (m : ℤ) ∣ f.eval (r : ℤ) :=
      (dvd_eval_iff_dvd_eval_mod f m r).mpr (hrm.symm ▸ ha_dvd)
    have hn_dvd : (n : ℤ) ∣ f.eval (r : ℤ) :=
      (dvd_eval_iff_dvd_eval_mod f n r).mpr (hrn.symm ▸ hb_dvd)
    have hcop_int : IsCoprime (m : ℤ) (n : ℤ) := Nat.Coprime.isCoprime hcop
    have hmn_dvd : (m : ℤ) * (n : ℤ) ∣ f.eval (r : ℤ) := hcop_int.mul_dvd hm_dvd hn_dvd
    exact_mod_cast hmn_dvd

theorem card_Ico_filter_dvd_eval_eq_sum (f : ℤ[X]) (N₀ M d : ℕ) (hd : 0 < d) :
    ((Finset.Ico N₀ (M + 1)).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card =
      ∑ r ∈ (Finset.range d).filter (fun r : ℕ ↦ (d : ℤ) ∣ f.eval (r : ℤ)),
        ((Finset.Ico N₀ (M + 1)).filter (fun n : ℕ ↦ n % d = r)).card := by
  let S := (Finset.Ico N₀ (M + 1)).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))
  let R := (Finset.range d).filter (fun r : ℕ ↦ (d : ℤ) ∣ f.eval (r : ℤ))
  change S.card = ∑ r ∈ R, ((Finset.Ico N₀ (M + 1)).filter (fun n : ℕ ↦ n % d = r)).card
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

theorem card_Ico_filter_mod_eq_bounds (N₀ M d r : ℕ) (hN₀ : N₀ ≤ M + 1) (hr : r < d) :
    |((((Finset.Ico N₀ (M + 1)).filter (fun n : ℕ ↦ n % d = r)).card : ℕ) : ℝ) -
      (M : ℝ) / (d : ℝ)| ≤ (N₀ : ℝ) + 2 := by
  have hd : 0 < d := by omega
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
    rw [← div_le_div_iff_of_pos_right hd_pos] at hQd_le
    have h1 : (1 : ℝ) / (d : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hd_pos]
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have h2 : ((Q : ℝ) * (d : ℝ)) / (d : ℝ) = (Q : ℝ) :=
      mul_div_cancel_right₀ (Q : ℝ) (by positivity)
    have h3 : ((M : ℝ) + 1) / (d : ℝ) = (M : ℝ) / (d : ℝ) + 1 / (d : ℝ) := add_div _ _ _
    linarith
  have hQ_ge : (M : ℝ) / (d : ℝ) - 1 ≤ (Q : ℝ) := by
    have h1 : (M : ℝ) - (d : ℝ) ≤ (Q : ℝ) * (d : ℝ) := by linarith
    have h2 := (div_le_div_iff_of_pos_right hd_pos).mpr h1
    have h3 : ((Q : ℝ) * (d : ℝ)) / (d : ℝ) = (Q : ℝ) :=
      mul_div_cancel_right₀ (Q : ℝ) (by positivity)
    have h4 : ((M : ℝ) - (d : ℝ)) / (d : ℝ) = (M : ℝ) / (d : ℝ) - 1 := by
      rw [sub_div, div_self (by positivity)]
    linarith
  rw [abs_le]
  constructor <;> linarith

theorem card_Ico_filter_dvd_eval_bounds (f : ℤ[X]) (N₀ M d : ℕ) (hN₀ : N₀ ≤ M + 1) (hd : 0 < d) :
    |((((Finset.Ico N₀ (M + 1)).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) -
      (M : ℝ) * (polyRootCount f d : ℝ) / (d : ℝ)| ≤
        ((N₀ : ℝ) + 2) * (polyRootCount f d : ℝ) := by
  rw [card_Ico_filter_dvd_eval_eq_sum f N₀ M d hd]
  let R := (Finset.range d).filter (fun r : ℕ ↦ (d : ℤ) ∣ f.eval (r : ℤ))
  have hR_card : (R.card : ℝ) = (polyRootCount f d : ℝ) := rfl
  have hsub :
      (((∑ r ∈ R, ((Finset.Ico N₀ (M + 1)).filter (fun n : ℕ ↦ n % d = r)).card : ℕ) : ℝ) -
        (M : ℝ) * (polyRootCount f d : ℝ) / (d : ℝ)) =
      ∑ r ∈ R, (((((Finset.Ico N₀ (M + 1)).filter (fun n : ℕ ↦ n % d = r)).card : ℕ) : ℝ) -
        (M : ℝ) / (d : ℝ)) := by
    push_cast
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hR_card]
    ring
  rw [hsub]
  calc |∑ r ∈ R, (((((Finset.Ico N₀ (M + 1)).filter (fun n : ℕ ↦ n % d = r)).card : ℕ) : ℝ) -
        (M : ℝ) / (d : ℝ))|
    _ ≤ ∑ r ∈ R, |((((Finset.Ico N₀ (M + 1)).filter (fun n : ℕ ↦ n % d = r)).card : ℕ) : ℝ) -
        (M : ℝ) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, ((N₀ : ℝ) + 2) := by
        refine Finset.sum_le_sum (fun r hr ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_range, R] at hr
        exact card_Ico_filter_mod_eq_bounds N₀ M d r hN₀ hr.1
    _ = ((N₀ : ℝ) + 2) * (polyRootCount f d : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hR_card, mul_comm]

theorem sum_Icc_card_Ico_filter_dvd_eval_bounds (f : ℤ[X]) (N₀ M X₁ : ℕ) (hN₀ : N₀ ≤ M + 1) :
    |(∑ d ∈ Finset.Icc 1 X₁,
        ((((Finset.Ico N₀ (M + 1)).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ)) -
      (M : ℝ) * (∑ d ∈ Finset.Icc 1 X₁, (polyRootCount f d : ℝ) / (d : ℝ))| ≤
        ((N₀ : ℝ) + 2) * (∑ d ∈ Finset.Icc 1 X₁, (polyRootCount f d : ℝ)) := by
  have hsub :
      (∑ d ∈ Finset.Icc 1 X₁,
        ((((Finset.Ico N₀ (M + 1)).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ)) -
      (M : ℝ) * (∑ d ∈ Finset.Icc 1 X₁, (polyRootCount f d : ℝ) / (d : ℝ)) =
      ∑ d ∈ Finset.Icc 1 X₁,
        (((((Finset.Ico N₀ (M + 1)).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) -
          (M : ℝ) * (polyRootCount f d : ℝ) / (d : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ ↦ ?_)
    ring
  rw [hsub, Finset.mul_sum]
  calc |∑ d ∈ Finset.Icc 1 X₁,
        (((((Finset.Ico N₀ (M + 1)).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) -
          (M : ℝ) * (polyRootCount f d : ℝ) / (d : ℝ))|
    _ ≤ ∑ d ∈ Finset.Icc 1 X₁,
        |((((Finset.Ico N₀ (M + 1)).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) -
          (M : ℝ) * (polyRootCount f d : ℝ) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 X₁, ((N₀ : ℝ) + 2) * (polyRootCount f d : ℝ) := by
        refine Finset.sum_le_sum (fun d hd ↦ ?_)
        simp only [Finset.mem_Icc] at hd
        exact card_Ico_filter_dvd_eval_bounds f N₀ M d hN₀ (by omega)

theorem sum_Icc_div_eq_sum_Ico (g : ℕ → ℝ) (K : ℕ) (hK : 1 ≤ K) :
    ∑ d ∈ Finset.Icc 1 K, g d / (d : ℝ) =
      (∑ d ∈ Finset.Icc 1 K, g d) / (K : ℝ) +
        ∑ k ∈ Finset.Ico 1 K, ((∑ d ∈ Finset.Icc 1 k, g d) / (k : ℝ)) * (1 / ((k : ℝ) + 1)) := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [Finset.sum_Icc_succ_top hm1, ih, Finset.sum_Icc_succ_top hm1, Finset.sum_Ico_succ_top hm]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let Gm := ∑ d ∈ Finset.Icc 1 m, g d
    change Gm / (m : ℝ) +
        (∑ k ∈ Finset.Ico 1 m, ((∑ d ∈ Finset.Icc 1 k, g d) / (k : ℝ)) * (1 / ((k : ℝ) + 1))) +
        g (m + 1) / ((m + 1 : ℕ) : ℝ) =
      (Gm + g (m + 1)) / ((m + 1 : ℕ) : ℝ) +
        ((∑ k ∈ Finset.Ico 1 m, ((∑ d ∈ Finset.Icc 1 k, g d) / (k : ℝ)) * (1 / ((k : ℝ) + 1))) +
          (Gm / (m : ℝ)) * (1 / ((m : ℝ) + 1)))
    push_cast
    have h_alg : Gm / (m : ℝ) + g (m + 1) / ((m : ℝ) + 1) =
        (Gm + g (m + 1)) / ((m : ℝ) + 1) + (Gm / (m : ℝ)) * (1 / ((m : ℝ) + 1)) := by
      field_simp
      ring
    linarith

theorem sum_Ico_inv_add_one_le_log (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico 1 K, 1 / ((k : ℝ) + 1) ≤ Real.log (K : ℝ) := by
  rw [← sum_Ico_log_sub K hK]
  refine Finset.sum_le_sum (fun k hk ↦ ?_)
  simp only [Finset.mem_Ico] at hk
  exact (log_step_bounds k hk.1).1

theorem tendsto_sum_Ico_inv_add_one_div_log :
    Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.Ico 1 K, 1 / ((k : ℝ) + 1)) / Real.log (K : ℝ))
      atTop (𝓝 1) := by
  have hbound : ∀ᶠ K : ℕ in atTop,
      ‖(∑ k ∈ Finset.Ico 1 K, 1 / ((k : ℝ) + 1)) / Real.log (K : ℝ) - 1‖ ≤
        1 / Real.log (K : ℝ) := by
    filter_upwards [eventually_ge_atTop 3] with K hK
    have hK1 : 1 ≤ K := by omega
    have hK_gt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
    have hlog_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK_gt1
    have hlow := (harmonic_Ico_bounds K hK1).1
    have hhigh := sum_Ico_inv_add_one_le_log K hK1
    rw [Real.norm_eq_abs]
    have hdiv_eq : (∑ k ∈ Finset.Ico 1 K, 1 / ((k : ℝ) + 1)) / Real.log (K : ℝ) - 1 =
        ((∑ k ∈ Finset.Ico 1 K, 1 / ((k : ℝ) + 1)) - Real.log (K : ℝ)) / Real.log (K : ℝ) := by
      rw [sub_div, div_self (ne_of_gt hlog_pos)]
    rw [hdiv_eq, abs_div, abs_of_pos hlog_pos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog_pos)
    rw [abs_le]
    constructor <;> linarith
  have hzero : Tendsto (fun K : ℕ ↦ 1 / Real.log (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) hbound hzero

theorem tendsto_sum_Ico_mul_inv_div_log_of_tendsto_zero (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.Ico 1 K, e k * (1 / ((k : ℝ) + 1))) / Real.log (K : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he_ev : ∀ᶠ k : ℕ in atTop, |e k| ≤ ε / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp he (ε / 2) (half_pos hε)] with k hk
    rw [Real.dist_eq, sub_zero] at hk
    exact le_of_lt hk
  rcases Filter.eventually_atTop.mp he_ev with ⟨N₁, hN₁⟩
  let N : ℕ := max N₁ 1
  have hN_ge_one : 1 ≤ N := le_max_right N₁ 1
  have hN_bound : ∀ k : ℕ, N ≤ k → |e k| ≤ ε / 2 :=
    fun k hk ↦ hN₁ k (le_trans (le_max_left N₁ 1) hk)
  let C : ℝ := ∑ k ∈ Finset.Ico 1 N, |e k| * (1 / ((k : ℝ) + 1))
  have hC_lim : Tendsto (fun K : ℕ ↦ C / Real.log (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hC_ev : ∀ᶠ K : ℕ in atTop, C / Real.log (K : ℝ) < ε / 2 :=
    hC_lim.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [eventually_ge_atTop (max N 3), hC_ev] with K hK hCK
  have hKN : N ≤ K := le_trans (le_max_left N 3) hK
  have hK3 : 3 ≤ K := le_trans (le_max_right N 3) hK
  have hK1 : 1 ≤ K := by omega
  have hlog_pos : 0 < Real.log (K : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hsplit : ∑ k ∈ Finset.Ico 1 K, e k * (1 / ((k : ℝ) + 1)) =
      (∑ k ∈ Finset.Ico 1 N, e k * (1 / ((k : ℝ) + 1))) +
      (∑ k ∈ Finset.Ico N K, e k * (1 / ((k : ℝ) + 1))) :=
    (Finset.sum_Ico_consecutive _ hN_ge_one hKN).symm
  have h1 : |∑ k ∈ Finset.Ico 1 N, e k * (1 / ((k : ℝ) + 1))| ≤ C := by
    calc |∑ k ∈ Finset.Ico 1 N, e k * (1 / ((k : ℝ) + 1))|
      _ ≤ ∑ k ∈ Finset.Ico 1 N, |e k * (1 / ((k : ℝ) + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ = C := by
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        rw [abs_mul, abs_of_pos hk_pos]
  have h2 : |∑ k ∈ Finset.Ico N K, e k * (1 / ((k : ℝ) + 1))| ≤ (ε / 2) * Real.log (K : ℝ) := by
    calc |∑ k ∈ Finset.Ico N K, e k * (1 / ((k : ℝ) + 1))|
      _ ≤ ∑ k ∈ Finset.Ico N K, |e k * (1 / ((k : ℝ) + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico N K, (ε / 2) * (1 / ((k : ℝ) + 1)) := by
        refine Finset.sum_le_sum (fun k hk ↦ ?_)
        simp only [Finset.mem_Ico] at hk
        have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        rw [abs_mul, abs_of_pos hk_pos]
        exact mul_le_mul_of_nonneg_right (hN_bound k hk.1) (le_of_lt hk_pos)
      _ = (ε / 2) * ∑ k ∈ Finset.Ico N K, 1 / ((k : ℝ) + 1) := by rw [← Finset.mul_sum]
      _ ≤ (ε / 2) * ∑ k ∈ Finset.Ico 1 K, 1 / ((k : ℝ) + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico hN_ge_one le_rfl) (fun k _ _ ↦ by positivity)
      _ ≤ (ε / 2) * Real.log (K : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_Ico_inv_add_one_le_log K hK1) (by positivity)
  have htot : |∑ k ∈ Finset.Ico 1 K, e k * (1 / ((k : ℝ) + 1))| ≤
      C + (ε / 2) * Real.log (K : ℝ) := by
    rw [hsplit]
    exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlog_pos]
  have hdiv : |∑ k ∈ Finset.Ico 1 K, e k * (1 / ((k : ℝ) + 1))| / Real.log (K : ℝ) ≤
      C / Real.log (K : ℝ) + ε / 2 := by
    calc |∑ k ∈ Finset.Ico 1 K, e k * (1 / ((k : ℝ) + 1))| / Real.log (K : ℝ)
      _ ≤ (C + (ε / 2) * Real.log (K : ℝ)) / Real.log (K : ℝ) :=
        div_le_div_of_nonneg_right htot (le_of_lt hlog_pos)
      _ = C / Real.log (K : ℝ) + ε / 2 := by
        rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hlog_pos)]
  linarith

theorem tendsto_sum_div_log_of_tendsto_sum_div (g : ℕ → ℝ) (A : ℝ)
    (hA : Tendsto (fun K : ℕ ↦ (∑ d ∈ Finset.Icc 1 K, g d) / (K : ℝ)) atTop (𝓝 A)) :
    Tendsto (fun K : ℕ ↦ (∑ d ∈ Finset.Icc 1 K, g d / (d : ℝ)) / Real.log (K : ℝ)) atTop (𝓝 A) := by
  let a : ℕ → ℝ := fun k ↦ (∑ d ∈ Finset.Icc 1 k, g d) / (k : ℝ)
  let e : ℕ → ℝ := fun k ↦ a k - A
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e, sub_self] using hA.sub (tendsto_const_nhds (x := A))
  have heq : (fun K : ℕ ↦ (∑ d ∈ Finset.Icc 1 K, g d / (d : ℝ)) / Real.log (K : ℝ)) =ᶠ[atTop]
      (fun K : ℕ ↦ a K / Real.log (K : ℝ) +
        A * ((∑ k ∈ Finset.Ico 1 K, 1 / ((k : ℝ) + 1)) / Real.log (K : ℝ)) +
        (∑ k ∈ Finset.Ico 1 K, e k * (1 / ((k : ℝ) + 1))) / Real.log (K : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    rw [sum_Icc_div_eq_sum_Ico g K hK]
    have hsum : ∑ k ∈ Finset.Ico 1 K, a k * (1 / ((k : ℝ) + 1)) =
        A * (∑ k ∈ Finset.Ico 1 K, 1 / ((k : ℝ) + 1)) +
        ∑ k ∈ Finset.Ico 1 K, e k * (1 / ((k : ℝ) + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      dsimp [e]
      ring
    change (a K + ∑ k ∈ Finset.Ico 1 K, a k * (1 / ((k : ℝ) + 1))) / Real.log (K : ℝ) = _
    rw [hsum]
    ring
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun K : ℕ ↦ a K / Real.log (K : ℝ)) atTop (𝓝 0) :=
    hA.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun K : ℕ ↦ A * ((∑ k ∈ Finset.Ico 1 K, 1 / ((k : ℝ) + 1)) / Real.log (K : ℝ)))
      atTop (𝓝 A) := by
    simpa using tendsto_const_nhds.mul tendsto_sum_Ico_inv_add_one_div_log
  have h3 : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.Ico 1 K, e k * (1 / ((k : ℝ) + 1))) / Real.log (K : ℝ))
      atTop (𝓝 0) :=
    tendsto_sum_Ico_mul_inv_div_log_of_tendsto_zero e he
  simpa using (h1.add h2).add h3

end Erdos975
