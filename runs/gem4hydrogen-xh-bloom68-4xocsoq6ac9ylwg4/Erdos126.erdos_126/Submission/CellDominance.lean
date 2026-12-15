import Submission.Basic

/-!
# Scale-Free Cell Bound and Universal GCD Dominance
-/

namespace Erdos126

open Finset

private lemma factorization_add_le_of_dvd_add {a b₁ b₂ p u : ℕ}
    (hp : p.Prime) (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hu : 1 ≤ u)
    (h1 : p ^ (a.factorization p + (if p = 2 then 1 else 0) + u) ∣ a + b₁)
    (h2 : p ^ (a.factorization p + (if p = 2 then 1 else 0) + u) ∣ a + b₂) :
    (b₁ + b₂).factorization p ≤ a.factorization p + (if p = 2 then 1 else 0) := by
  set e := a.factorization p
  set e' := e + (if p = 2 then 1 else 0)
  by_contra hgt
  push Not at hgt
  have hne : b₁ + b₂ ≠ 0 := by omega
  have hdvd_sum : p ^ (e' + 1) ∣ b₁ + b₂ := (hp.pow_dvd_iff_le_factorization hne).mpr hgt
  have hle_t : e' + 1 ≤ e' + u := by omega
  have hdvd1 : p ^ (e' + 1) ∣ a + b₁ := (pow_dvd_pow p hle_t).trans h1
  have hdvd2 : p ^ (e' + 1) ∣ a + b₂ := (pow_dvd_pow p hle_t).trans h2
  have hdvd_tot : p ^ (e' + 1) ∣ 2 * a + (b₁ + b₂) := by
    have heq : 2 * a + (b₁ + b₂) = (a + b₁) + (a + b₂) := by ring
    rw [heq]
    exact dvd_add hdvd1 hdvd2
  have hdvd_2a : p ^ (e' + 1) ∣ 2 * a := (Nat.dvd_add_left hdvd_sum).mp hdvd_tot
  by_cases hp2 : p = 2
  · have he' : e' = e + 1 := by dsimp [e']; simp [hp2]
    rw [hp2, he'] at hdvd_2a
    have hpow : 2 ^ (e + 1 + 1) = 2 * 2 ^ (e + 1) := by rw [pow_succ']
    rw [hpow] at hdvd_2a
    have hdvd_a : 2 ^ (e + 1) ∣ a := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdvd_2a
    have hp2' : Nat.Prime 2 := Nat.prime_two
    have hle_a : e + 1 ≤ a.factorization 2 :=
      (hp2'.pow_dvd_iff_le_factorization ha.ne').mp hdvd_a
    have ha2 : a.factorization 2 = e := by simp [e, hp2]
    omega
  · have he' : e' = e := by dsimp [e']; simp [hp2]
    rw [he'] at hdvd_2a
    have hp_ndvd2 : ¬ (p ∣ 2) := by
      intro hd
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
      have hge2 : 2 ≤ p := hp.two_le
      exact hp2 (by omega)
    have hcop : Nat.Coprime (p ^ (e + 1)) 2 :=
      (hp.coprime_iff_not_dvd.mpr hp_ndvd2).pow_left (e + 1)
    have hdvd_a : p ^ (e + 1) ∣ a := hcop.dvd_of_dvd_mul_left hdvd_2a
    have hle_a : e + 1 ≤ a.factorization p :=
      (hp.pow_dvd_iff_le_factorization ha.ne').mp hdvd_a
    omega

private lemma dvd_absDiff_of_dvd_add {a b₁ b₂ m : ℕ}
    (h1 : m ∣ a + b₁) (h2 : m ∣ a + b₂) : m ∣ absDiff b₁ b₂ := by
  unfold absDiff
  split_ifs with h12
  · have heq : b₂ - b₁ = (a + b₂) - (a + b₁) := by omega
    rw [heq]
    exact Nat.dvd_sub h2 h1
  · have heq : b₁ - b₂ = (a + b₁) - (a + b₂) := by omega
    rw [heq]
    exact Nat.dvd_sub h1 h2

theorem cell_card_bound {A P : Finset ℕ} (hA : AddSmooth A P)
    {a p Xmax u : ℕ} (ha : a ∈ A) (hp : p ∈ P)
    (hmax : ∀ b ∈ A, b ≤ Xmax) (hu : 1 ≤ u) :
    (((A.erase a).filter (fun b =>
        p ^ (a.factorization p + (if p = 2 then 1 else 0) + u) ∣ a + b)).card : ℝ) ≤
      1 + ((P.card : ℝ) - 1) * Real.log (2 * Xmax) / ((u : ℝ) * Real.log p) := by
  classical
  rcases hA with ⟨hP, hpos, hsum_smooth⟩
  set e := a.factorization p
  set e' := e + (if p = 2 then 1 else 0)
  set t := e' + u
  set B := (A.erase a).filter (fun b => p ^ t ∣ a + b)
  have hP_card : 1 ≤ P.card := Finset.card_pos.mpr ⟨p, hp⟩
  have hPm1_nn : (0 : ℝ) ≤ (P.card : ℝ) - 1 := by
    have : (1 : ℝ) ≤ P.card := by exact_mod_cast hP_card
    linarith
  have ha_pos : 0 < a := hpos a ha
  have hXmax_pos : 1 ≤ Xmax := ha_pos.trans_le (hmax a ha)
  have h2X_ge : (1 : ℝ) ≤ 2 * (Xmax : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * Xmax)
  have hlog2X_nn : 0 ≤ Real.log (2 * (Xmax : ℝ)) := Real.log_nonneg h2X_ge
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (hP p hp).one_lt)
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  by_cases hB1 : B.card ≤ 1
  · have hB1r : (B.card : ℝ) ≤ 1 := by exact_mod_cast hB1
    have hdiv_nn : 0 ≤ ((P.card : ℝ) - 1) * Real.log (2 * Xmax) / ((u : ℝ) * Real.log p) :=
      div_nonneg (mul_nonneg hPm1_nn hlog2X_nn) (mul_pos hu_pos hlogp_pos).le
    linarith
  have hB_ge2 : 2 ≤ B.card := by omega
  have hB_pos : 1 ≤ B.card := by omega
  have hB_sub_A : ∀ b ∈ B, b ∈ A := fun b hb => Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1
  have hB_dvd : ∀ b ∈ B, p ^ t ∣ a + b := fun b hb => (Finset.mem_filter.mp hb).2
  have hB_off_smooth : ∀ x ∈ B.offDiag, (x.1 + x.2).primeFactors ⊆ P := by
    intro x hx
    rw [Finset.mem_offDiag] at hx
    exact hsum_smooth x.1 (hB_sub_A x.1 hx.1) x.2 (hB_sub_A x.2 hx.2.1) hx.2.2
  have h_ptwise : ∀ x ∈ B.offDiag,
      (u : ℝ) * Real.log p +
        ∑ q ∈ P.erase p, ((absDiff x.1 x.2).factorization q : ℝ) * Real.log q ≤
      ∑ q ∈ P.erase p, ((x.1 + x.2).factorization q : ℝ) * Real.log q := by
    intro x hx
    rw [Finset.mem_offDiag] at hx
    have hx1_pos : 0 < x.1 := hpos x.1 (hB_sub_A x.1 hx.1)
    have hx2_pos : 0 < x.2 := hpos x.2 (hB_sub_A x.2 hx.2.1)
    have hsum_pos : 0 < x.1 + x.2 := Nat.add_pos_left hx1_pos _
    have hd_pos : 0 < absDiff x.1 x.2 := absDiff_pos_of_ne hx.2.2
    have h_add_le : (x.1 + x.2).factorization p ≤ e' :=
      factorization_add_le_of_dvd_add (hP p hp) ha_pos hx1_pos hx2_pos hu
        (hB_dvd x.1 hx.1) (hB_dvd x.2 hx.2.1)
    have hdvd_d : p ^ t ∣ absDiff x.1 x.2 :=
      dvd_absDiff_of_dvd_add (hB_dvd x.1 hx.1) (hB_dvd x.2 hx.2.1)
    have ht_le_d : t ≤ (absDiff x.1 x.2).factorization p :=
      ((hP p hp).pow_dvd_iff_le_factorization hd_pos.ne').mp hdvd_d
    have hfac_cmp : (x.1 + x.2).factorization p + u ≤ (absDiff x.1 x.2).factorization p := by
      dsimp [t] at ht_le_d; omega
    have hfac_cmp_r : ((x.1 + x.2).factorization p : ℝ) * Real.log p + (u : ℝ) * Real.log p ≤
        ((absDiff x.1 x.2).factorization p : ℝ) * Real.log p := by
      have hcast : ((x.1 + x.2).factorization p : ℝ) + (u : ℝ) ≤
          ((absDiff x.1 x.2).factorization p : ℝ) := by exact_mod_cast hfac_cmp
      nlinarith
    have hlog_add : Real.log ((x.1 : ℝ) + x.2) =
        ((x.1 + x.2).factorization p : ℝ) * Real.log p +
          ∑ q ∈ P.erase p, ((x.1 + x.2).factorization q : ℝ) * Real.log q := by
      have h1 := log_eq_sum_factorization P hP hsum_pos (hB_off_smooth x (Finset.mem_offDiag.mpr hx))
      push_cast at h1
      rw [h1, ← Finset.add_sum_erase P (fun q => ((x.1 + x.2).factorization q : ℝ) * Real.log q) hp]
    have hlog_diff : ((absDiff x.1 x.2).factorization p : ℝ) * Real.log p +
          ∑ q ∈ P.erase p, ((absDiff x.1 x.2).factorization q : ℝ) * Real.log q ≤
        Real.log (absDiff x.1 x.2) := by
      rw [Finset.add_sum_erase P (fun q => ((absDiff x.1 x.2).factorization q : ℝ) * Real.log q) hp]
      exact sum_factorization_mul_log_le P hP hd_pos
    have hlog_lt : Real.log (absDiff x.1 x.2) ≤ Real.log (x.1 + x.2) := by
      refine Real.log_le_log (by exact_mod_cast hd_pos) ?_
      exact_mod_cast (absDiff_lt_add hx1_pos hx2_pos).le
    linarith
  have hsum_pt : (B.offDiag.card : ℝ) * ((u : ℝ) * Real.log p) +
      ∑ x ∈ B.offDiag, ∑ q ∈ P.erase p, ((absDiff x.1 x.2).factorization q : ℝ) * Real.log q ≤
      ∑ x ∈ B.offDiag, ∑ q ∈ P.erase p, ((x.1 + x.2).factorization q : ℝ) * Real.log q := by
    calc (B.offDiag.card : ℝ) * ((u : ℝ) * Real.log p) +
          ∑ x ∈ B.offDiag, ∑ q ∈ P.erase p,
            ((absDiff x.1 x.2).factorization q : ℝ) * Real.log q
        = ∑ x ∈ B.offDiag, ((u : ℝ) * Real.log p +
            ∑ q ∈ P.erase p, ((absDiff x.1 x.2).factorization q : ℝ) * Real.log q) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ B.offDiag, ∑ q ∈ P.erase p,
            ((x.1 + x.2).factorization q : ℝ) * Real.log q :=
          Finset.sum_le_sum h_ptwise
  let T : ℕ → ℕ := fun q => Nat.log q (2 * Xmax)
  have hsum_add_ub : ∑ x ∈ B.offDiag, ∑ q ∈ P.erase p,
        ((x.1 + x.2).factorization q : ℝ) * Real.log q ≤
      (B.card : ℝ) * (((P.card : ℝ) - 1) * Real.log (2 * Xmax)) +
      ∑ x ∈ B.offDiag, ∑ q ∈ P.erase p,
        ((absDiff x.1 x.2).factorization q : ℝ) * Real.log q := by
    have hstep1 : ∑ x ∈ B.offDiag, ∑ q ∈ P.erase p,
          ((x.1 + x.2).factorization q : ℝ) * Real.log q =
        ∑ q ∈ P.erase p, Real.log q * ∑ s ∈ Finset.Icc 1 (T q),
          (((B.offDiag).filter (fun x => q ^ s ∣ x.1 + x.2)).card : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqP : q ∈ P := Finset.mem_of_mem_erase hq
      have hswap1 : ∑ x ∈ B.offDiag, ((x.1 + x.2).factorization q : ℝ) * Real.log q =
          Real.log q * ∑ x ∈ B.offDiag, (((Finset.Icc 1 (T q)).sum
            (fun s => if q ^ s ∣ x.1 + x.2 then 1 else 0) : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_offDiag] at hx
        have hxp : 0 < x.1 + x.2 := Nat.add_pos_left (hpos x.1 (hB_sub_A x.1 hx.1)) _
        have hx_le : x.1 + x.2 ≤ 2 * Xmax := by
          have h1 := hmax x.1 (hB_sub_A x.1 hx.1)
          have h2 := hmax x.2 (hB_sub_A x.2 hx.2.1)
          omega
        have hT : (x.1 + x.2).factorization q ≤ T q :=
          (factorization_le_nat_log (hP q hqP) hxp).trans (Nat.log_mono_right hx_le)
        rw [factorization_eq_card_Icc_dvd (hP q hqP) hxp hT, mul_comm]
      rw [hswap1]
      congr 1
      push_cast
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [Finset.sum_boole]
    have hstep2 : ∑ q ∈ P.erase p, Real.log q * ∑ s ∈ Finset.Icc 1 (T q),
          (((B.offDiag).filter (fun x => q ^ s ∣ x.1 + x.2)).card : ℝ) ≤
        ∑ q ∈ P.erase p, ((B.card : ℝ) * ((T q : ℝ) * Real.log q) +
          Real.log q * ∑ s ∈ Finset.Icc 1 (T q),
            (((B.offDiag).filter (fun x => q ^ s ∣ absDiff x.1 x.2)).card : ℝ)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hqP : q ∈ P := Finset.mem_of_mem_erase hq
      have hlq_nn : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (hP q hqP).one_lt.le)
      have hcoll : ∑ s ∈ Finset.Icc 1 (T q),
            (((B.offDiag).filter (fun x => q ^ s ∣ x.1 + x.2)).card : ℝ) ≤
          (T q : ℝ) * (B.card : ℝ) +
          ∑ s ∈ Finset.Icc 1 (T q),
            (((B.offDiag).filter (fun x => q ^ s ∣ absDiff x.1 x.2)).card : ℝ) := by
        calc ∑ s ∈ Finset.Icc 1 (T q),
              (((B.offDiag).filter (fun x => q ^ s ∣ x.1 + x.2)).card : ℝ)
            ≤ ∑ s ∈ Finset.Icc 1 (T q), ((B.card : ℝ) +
                (((B.offDiag).filter (fun x => q ^ s ∣ absDiff x.1 x.2)).card : ℝ)) := by
              refine Finset.sum_le_sum fun s _ => ?_
              exact_mod_cast residue_collision_bound B (pow_pos (hP q hqP).pos s)
          _ = (T q : ℝ) * (B.card : ℝ) + ∑ s ∈ Finset.Icc 1 (T q),
                (((B.offDiag).filter (fun x => q ^ s ∣ absDiff x.1 x.2)).card : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
              have hsub : T q + 1 - 1 = T q := by omega
              rw [hsub]
      calc Real.log q * ∑ s ∈ Finset.Icc 1 (T q),
              (((B.offDiag).filter (fun x => q ^ s ∣ x.1 + x.2)).card : ℝ)
          ≤ Real.log q * ((T q : ℝ) * (B.card : ℝ) +
              ∑ s ∈ Finset.Icc 1 (T q),
                (((B.offDiag).filter (fun x => q ^ s ∣ absDiff x.1 x.2)).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hcoll hlq_nn
        _ = (B.card : ℝ) * ((T q : ℝ) * Real.log q) +
            Real.log q * ∑ s ∈ Finset.Icc 1 (T q),
              (((B.offDiag).filter (fun x => q ^ s ∣ absDiff x.1 x.2)).card : ℝ) := by ring
    have hstep3 : ∑ q ∈ P.erase p, (B.card : ℝ) * ((T q : ℝ) * Real.log q) ≤
        (B.card : ℝ) * (((P.card : ℝ) - 1) * Real.log (2 * Xmax)) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc ∑ q ∈ P.erase p, (T q : ℝ) * Real.log q
          ≤ ∑ _q ∈ P.erase p, Real.log (2 * Xmax) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqP : q ∈ P := Finset.mem_of_mem_erase hq
            exact_mod_cast nat_log_mul_log_le (hP q hqP).two_le (by omega : 0 < 2 * Xmax)
        _ = ((P.erase p).card : ℝ) * Real.log (2 * Xmax) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((P.card : ℝ) - 1) * Real.log (2 * Xmax) := by
            rw [Finset.card_erase_of_mem hp, Nat.cast_sub hP_card, Nat.cast_one]
    have hstep4 : ∑ q ∈ P.erase p, Real.log q * ∑ s ∈ Finset.Icc 1 (T q),
          (((B.offDiag).filter (fun x => q ^ s ∣ absDiff x.1 x.2)).card : ℝ) ≤
        ∑ x ∈ B.offDiag, ∑ q ∈ P.erase p,
          ((absDiff x.1 x.2).factorization q : ℝ) * Real.log q := by
      have hswap2 : ∀ q ∈ P.erase p, Real.log q * ∑ s ∈ Finset.Icc 1 (T q),
            (((B.offDiag).filter (fun x => q ^ s ∣ absDiff x.1 x.2)).card : ℝ) =
          ∑ x ∈ B.offDiag, (((Finset.Icc 1 (T q)).sum
            (fun s => if q ^ s ∣ absDiff x.1 x.2 then 1 else 0) : ℕ) : ℝ) * Real.log q := by
        intro q _
        have hcard_sum : ∑ s ∈ Finset.Icc 1 (T q),
              (((B.offDiag).filter (fun x => q ^ s ∣ absDiff x.1 x.2)).card : ℝ) =
            ∑ x ∈ B.offDiag, (((Finset.Icc 1 (T q)).sum
              (fun s => if q ^ s ∣ absDiff x.1 x.2 then 1 else 0) : ℕ) : ℝ) := by
          push_cast
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp [Finset.sum_boole]
        rw [hcard_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [Finset.sum_congr rfl hswap2, Finset.sum_comm]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [Finset.mem_offDiag] at hx
      have hd_pos : 0 < absDiff x.1 x.2 := absDiff_pos_of_ne hx.2.2
      refine Finset.sum_le_sum fun q hq => ?_
      have hqP : q ∈ P := Finset.mem_of_mem_erase hq
      refine mul_le_mul_of_nonneg_right ?_
        (Real.log_nonneg (by exact_mod_cast (hP q hqP).one_lt.le))
      exact_mod_cast card_Icc_dvd_le_factorization (hP q hqP) hd_pos
    calc ∑ x ∈ B.offDiag, ∑ q ∈ P.erase p,
          ((x.1 + x.2).factorization q : ℝ) * Real.log q
        = ∑ q ∈ P.erase p, Real.log q * ∑ s ∈ Finset.Icc 1 (T q),
            (((B.offDiag).filter (fun x => q ^ s ∣ x.1 + x.2)).card : ℝ) := hstep1
      _ ≤ ∑ q ∈ P.erase p, ((B.card : ℝ) * ((T q : ℝ) * Real.log q) +
            Real.log q * ∑ s ∈ Finset.Icc 1 (T q),
              (((B.offDiag).filter (fun x => q ^ s ∣ absDiff x.1 x.2)).card : ℝ)) := hstep2
      _ = (∑ q ∈ P.erase p, (B.card : ℝ) * ((T q : ℝ) * Real.log q)) +
            ∑ q ∈ P.erase p, Real.log q * ∑ s ∈ Finset.Icc 1 (T q),
              (((B.offDiag).filter (fun x => q ^ s ∣ absDiff x.1 x.2)).card : ℝ) :=
          Finset.sum_add_distrib
      _ ≤ (B.card : ℝ) * (((P.card : ℝ) - 1) * Real.log (2 * Xmax)) +
            ∑ x ∈ B.offDiag, ∑ q ∈ P.erase p,
              ((absDiff x.1 x.2).factorization q : ℝ) * Real.log q :=
          add_le_add hstep3 hstep4
  have hoff_ineq : (B.offDiag.card : ℝ) * ((u : ℝ) * Real.log p) ≤
      (B.card : ℝ) * (((P.card : ℝ) - 1) * Real.log (2 * Xmax)) := by
    linarith
  have hoff_card : (B.offDiag.card : ℝ) = (B.card : ℝ) * ((B.card : ℝ) - 1) := by
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast; ring
  rw [hoff_card] at hoff_ineq
  have hB_pos_r : (0 : ℝ) < B.card := by exact_mod_cast hB_pos
  have hden_pos : 0 < (u : ℝ) * Real.log p := mul_pos hu_pos hlogp_pos
  have hstep_div : (B.card : ℝ) - 1 ≤
      ((P.card : ℝ) - 1) * Real.log (2 * Xmax) / ((u : ℝ) * Real.log p) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith
  linarith

private lemma factorization_add_sub_min_le {a b p : ℕ}
    (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    ((a + b).factorization p : ℝ) - (min (a.factorization p) (b.factorization p) : ℝ) ≤
      (if p = 2 then (1 : ℝ) else 0) +
        (((a + b).factorization p - (a.factorization p + (if p = 2 then 1 else 0)) : ℕ) : ℝ) := by
  set m := min (a.factorization p) (b.factorization p)
  have hsum_pos : 0 < a + b := Nat.add_pos_left ha _
  have hm_dvd_a : p ^ m ∣ a := (hp.pow_dvd_iff_le_factorization ha.ne').mpr (min_le_left _ _)
  have hm_dvd_b : p ^ m ∣ b := (hp.pow_dvd_iff_le_factorization hb.ne').mpr (min_le_right _ _)
  have hm_dvd_ab : p ^ m ∣ a + b := dvd_add hm_dvd_a hm_dvd_b
  have hm_le : m ≤ (a + b).factorization p :=
    (hp.pow_dvd_iff_le_factorization hsum_pos.ne').mp hm_dvd_ab
  have hnat : (a + b).factorization p - m ≤
      (if p = 2 then 1 else 0) +
        ((a + b).factorization p - (a.factorization p + (if p = 2 then 1 else 0))) := by
    by_cases heq : a.factorization p = b.factorization p
    · have hm_eq : m = a.factorization p := by simp [m, heq]
      rw [hm_eq]
      omega
    · have hne_lt : b.factorization p < a.factorization p ∨ a.factorization p < b.factorization p :=
        by omega
      rcases hne_lt with hlt | hlt
      · have hm_eq : m = b.factorization p := min_eq_right hlt.le
        have hdvd_a1 : p ^ (m + 1) ∣ a :=
          (hp.pow_dvd_iff_le_factorization ha.ne').mpr (by omega)
        have hnot_ab : ¬ (p ^ (m + 1) ∣ a + b) := by
          intro hdvd_ab
          have hdvd_b : p ^ (m + 1) ∣ b := by
            have heq_b : b = (a + b) - a := by omega
            rw [heq_b]
            exact Nat.dvd_sub hdvd_ab hdvd_a1
          have hle_b := (hp.pow_dvd_iff_le_factorization hb.ne').mp hdvd_b
          omega
        have hle_ab : (a + b).factorization p ≤ m := by
          by_contra hgt
          push Not at hgt
          exact hnot_ab ((hp.pow_dvd_iff_le_factorization hsum_pos.ne').mpr hgt)
        have hzero : (a + b).factorization p - m = 0 := by omega
        omega
      · have hm_eq : m = a.factorization p := min_eq_left hlt.le
        have hdvd_b1 : p ^ (m + 1) ∣ b :=
          (hp.pow_dvd_iff_le_factorization hb.ne').mpr (by omega)
        have hnot_ab : ¬ (p ^ (m + 1) ∣ a + b) := by
          intro hdvd_ab
          have hdvd_a : p ^ (m + 1) ∣ a := by
            have heq_a : a = (a + b) - b := by omega
            rw [heq_a]
            exact Nat.dvd_sub hdvd_ab hdvd_b1
          have hle_a := (hp.pow_dvd_iff_le_factorization ha.ne').mp hdvd_a
          omega
        have hle_ab : (a + b).factorization p ≤ m := by
          by_contra hgt
          push Not at hgt
          exact hnot_ab ((hp.pow_dvd_iff_le_factorization hsum_pos.ne').mpr hgt)
        have hzero : (a + b).factorization p - m = 0 := by omega
        omega
  have hreal : (((a + b).factorization p - m : ℕ) : ℝ) ≤
      ((if p = 2 then 1 else 0 : ℕ) : ℝ) +
        (((a + b).factorization p - (a.factorization p + (if p = 2 then 1 else 0)) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hm_cast : (m : ℝ) = min (a.factorization p : ℝ) (b.factorization p : ℝ) := by
    simp [m, Nat.cast_min]
  rw [Nat.cast_sub hm_le, hm_cast] at hreal
  split_ifs at hreal ⊢ <;> simpa using hreal

private lemma sub_factorization_eq_card_Icc {p x e' U : ℕ}
    (hp : p.Prime) (hx : 0 < x) (hU : x.factorization p ≤ U) :
    x.factorization p - e' =
      (Finset.Icc 1 U).sum (fun u => if p ^ (e' + u) ∣ x then 1 else 0) := by
  have heq : (Finset.Icc 1 U).filter (fun u => p ^ (e' + u) ∣ x) =
      Finset.Icc 1 (x.factorization p - e') := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization hx.ne']
    omega
  have hsum : (Finset.Icc 1 U).sum (fun u => if p ^ (e' + u) ∣ x then 1 else 0) =
      ((Finset.Icc 1 U).filter (fun u => p ^ (e' + u) ∣ x)).card := by
    rw [Finset.sum_boole, Finset.card_filter]; simp
  rw [hsum, heq]
  simp [Nat.card_Icc]

private lemma sum_log_add_per_prime {A P : Finset ℕ} (hA : AddSmooth A P)
    {a p Xmax : ℕ} (ha : a ∈ A) (hp : p ∈ P) (hmax : ∀ b ∈ A, b ≤ Xmax) :
    Real.log p * ∑ u ∈ Finset.Icc 1 (Nat.log p (2 * Xmax)),
        (((A.erase a).filter (fun b =>
          p ^ (a.factorization p + (if p = 2 then 1 else 0) + u) ∣ a + b)).card : ℝ) ≤
      (P.card : ℝ) * (2 + Real.log (2 * A.card)) * Real.log (2 * Xmax) := by
  classical
  rcases hA with ⟨hP, hpos, hsum_smooth⟩
  set n := A.card
  set k := P.card
  set M := Real.log (2 * (Xmax : ℝ))
  set U := Nat.log p (2 * Xmax)
  set e' := a.factorization p + (if p = 2 then 1 else 0)
  let B : ℕ → Finset ℕ := fun u => (A.erase a).filter (fun b => p ^ (e' + u) ∣ a + b)
  have ha_pos : 0 < a := hpos a ha
  have hXmax_pos : 1 ≤ Xmax := ha_pos.trans_le (hmax a ha)
  have hA_pos : 1 ≤ n := Finset.card_pos.mpr ⟨a, ha⟩
  have hP_pos : 1 ≤ k := Finset.card_pos.mpr ⟨p, hp⟩
  have h2X_ge : (1 : ℝ) ≤ 2 * (Xmax : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * Xmax)
  have hlog2X_nn : 0 ≤ M := Real.log_nonneg h2X_ge
  have h2A_ge : (1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
  have hlog2A_nn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg h2A_ge
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (hP p hp).one_lt)
  have hU_mul : (U : ℝ) * Real.log p ≤ M := by
    simpa [U, M] using nat_log_mul_log_le (hP p hp).two_le (by omega : 0 < 2 * Xmax)
  by_cases hU0 : U = 0
  · have hIcc : Finset.Icc 1 U = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [hIcc, Finset.sum_empty, mul_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hlog2X_nn
  have hU_pos : 1 ≤ U := Nat.pos_of_ne_zero hU0
  set u0 := Nat.floor ((k : ℝ) * M / ((n : ℝ) * Real.log p))
  set u_star := min U u0
  have hsplit : ∑ u ∈ Finset.Icc 1 U, (B u).card =
      ∑ u ∈ Finset.Icc 1 u_star, (B u).card +
      ∑ u ∈ Finset.Icc (u_star + 1) U, (B u).card := by
    have hu_le : u_star ≤ U := min_le_left _ _
    have hunion : Finset.Icc 1 U = Finset.Icc 1 u_star ∪ Finset.Icc (u_star + 1) U := by
      ext u; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 u_star) (Finset.Icc (u_star + 1) U) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_Icc] at hu1 hu2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hsplit_r : ∑ u ∈ Finset.Icc 1 U, ((B u).card : ℝ) =
      ∑ u ∈ Finset.Icc 1 u_star, ((B u).card : ℝ) +
      ∑ u ∈ Finset.Icc (u_star + 1) U, ((B u).card : ℝ) := by
    exact_mod_cast hsplit
  have h_head : Real.log p * ∑ u ∈ Finset.Icc 1 u_star, ((B u).card : ℝ) ≤ (k : ℝ) * M := by
    have hB_le_n : ∀ u, ((B u).card : ℝ) ≤ (n : ℝ) := by
      intro u
      have hsub : B u ⊆ A := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      exact_mod_cast Finset.card_le_card hsub
    have hsum_head : ∑ u ∈ Finset.Icc 1 u_star, ((B u).card : ℝ) ≤ (u_star : ℝ) * (n : ℝ) := by
      calc ∑ u ∈ Finset.Icc 1 u_star, ((B u).card : ℝ)
          ≤ ∑ _u ∈ Finset.Icc 1 u_star, (n : ℝ) := Finset.sum_le_sum fun u _ => hB_le_n u
        _ = ((Finset.Icc 1 u_star).card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (u_star : ℝ) * (n : ℝ) := by simp [Nat.card_Icc]
    have hu_star_le : (u_star : ℝ) ≤ (k : ℝ) * M / ((n : ℝ) * Real.log p) := by
      have h1 : (u_star : ℝ) ≤ (u0 : ℝ) := by exact_mod_cast min_le_right U u0
      have h_nonneg : 0 ≤ (k : ℝ) * M / ((n : ℝ) * Real.log p) := by positivity
      exact h1.trans (Nat.floor_le h_nonneg)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hA_pos
    have hden_pos : 0 < (n : ℝ) * Real.log p := mul_pos hn_pos hlogp_pos
    have hmul_le : (u_star : ℝ) * (n : ℝ) * Real.log p ≤ (k : ℝ) * M := by
      calc (u_star : ℝ) * (n : ℝ) * Real.log p
          = (u_star : ℝ) * ((n : ℝ) * Real.log p) := by ring
        _ ≤ ((k : ℝ) * M / ((n : ℝ) * Real.log p)) * ((n : ℝ) * Real.log p) :=
            mul_le_mul_of_nonneg_right hu_star_le hden_pos.le
        _ = (k : ℝ) * M := div_mul_cancel₀ _ hden_pos.ne'
    calc Real.log p * ∑ u ∈ Finset.Icc 1 u_star, ((B u).card : ℝ)
        ≤ Real.log p * ((u_star : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_head hlogp_pos.le
      _ = (u_star : ℝ) * (n : ℝ) * Real.log p := by ring
      _ ≤ (k : ℝ) * M := hmul_le
  have h_tail : Real.log p * ∑ u ∈ Finset.Icc (u_star + 1) U, ((B u).card : ℝ) ≤
      (k : ℝ) * M * (1 + Real.log (2 * n)) := by
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hP_pos
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hA_pos
    have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    have hM_le : M ≤ M * (1 + Real.log (2 * n)) :=
      le_mul_of_one_le_right hlog2X_nn (by linarith)
    by_cases hU_eq : u_star = U
    · have heq : Finset.Icc (u_star + 1) U = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [heq, Finset.sum_empty, mul_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog2X_nn) (by linarith)
    have hu_lt_U : u_star < U := lt_of_le_of_ne (min_le_left _ _) hU_eq
    have hu_eq_u0 : u_star = u0 := by dsimp [u_star] at hu_lt_U ⊢; omega
    have hcell_sum : Real.log p * ∑ u ∈ Finset.Icc (u_star + 1) U, ((B u).card : ℝ) ≤
        ((U - u_star : ℕ) : ℝ) * Real.log p +
        ((k : ℝ) - 1) * M * ∑ u ∈ Finset.Icc (u_star + 1) U, (u : ℝ)⁻¹ := by
      have hcell_pt : ∀ u ∈ Finset.Icc (u_star + 1) U,
          ((B u).card : ℝ) ≤ 1 + ((k : ℝ) - 1) * M / ((u : ℝ) * Real.log p) := by
        intro u hu
        rw [Finset.mem_Icc] at hu
        exact cell_card_bound ⟨hP, hpos, hsum_smooth⟩ ha hp hmax (by omega : 1 ≤ u)
      calc Real.log p * ∑ u ∈ Finset.Icc (u_star + 1) U, ((B u).card : ℝ)
          ≤ Real.log p * ∑ u ∈ Finset.Icc (u_star + 1) U,
              (1 + ((k : ℝ) - 1) * M / ((u : ℝ) * Real.log p)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell_pt) hlogp_pos.le
        _ = Real.log p * ((Finset.Icc (u_star + 1) U).card : ℝ) +
            Real.log p * ∑ u ∈ Finset.Icc (u_star + 1) U,
              (((k : ℝ) - 1) * M / ((u : ℝ) * Real.log p)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_add]
        _ = ((U - u_star : ℕ) : ℝ) * Real.log p +
            ((k : ℝ) - 1) * M * ∑ u ∈ Finset.Icc (u_star + 1) U, (u : ℝ)⁻¹ := by
            rw [Nat.card_Icc]
            have hsub : U + 1 - (u_star + 1) = U - u_star := by omega
            rw [hsub, mul_comm (Real.log p) ((U - u_star : ℕ) : ℝ)]
            congr 1
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [Finset.mem_Icc] at hu
            have hu_r_ne : (u : ℝ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
            field_simp [hlogp_pos.ne', hu_r_ne]
    have h_lin_le : ((U - u_star : ℕ) : ℝ) * Real.log p ≤ M := by
      have hsub : ((U - u_star : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast Nat.sub_le U u_star
      exact (mul_le_mul_of_nonneg_right hsub hlogp_pos.le).trans hU_mul
    have hfloor_lt : (k : ℝ) * M / ((n : ℝ) * Real.log p) < (u0 : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    by_cases hu0z : u0 = 0
    · have hu_star0 : u_star = 0 := hu_eq_u0.trans hu0z
      have hU_lt_n : (U : ℝ) < (n : ℝ) := by
        rw [hu0z, Nat.cast_zero, zero_add] at hfloor_lt
        have h1 : (k : ℝ) * M < (n : ℝ) * Real.log p :=
          (div_lt_one (mul_pos hn_pos hlogp_pos)).mp hfloor_lt
        have h2 : (U : ℝ) * Real.log p ≤ (k : ℝ) * M :=
          hU_mul.trans (le_mul_of_one_le_left hlog2X_nn hk_ge1)
        have h3 : (U : ℝ) * Real.log p < (n : ℝ) * Real.log p := lt_of_le_of_lt h2 h1
        exact lt_of_mul_lt_mul_right h3 hlogp_pos.le
      have hinv_sum : ∑ u ∈ Finset.Icc (u_star + 1) U, (u : ℝ)⁻¹ ≤ 1 + Real.log (2 * n) := by
        rw [hu_star0, zero_add]
        have h1 := sum_inv_Icc_one_le hU_pos
        have hlogU_le : Real.log U ≤ Real.log (2 * n) := by
          refine Real.log_le_log (by exact_mod_cast hU_pos) ?_
          linarith
        linarith
      have h_term2 : ((k : ℝ) - 1) * M * ∑ u ∈ Finset.Icc (u_star + 1) U, (u : ℝ)⁻¹ ≤
          ((k : ℝ) - 1) * M * (1 + Real.log (2 * n)) :=
        mul_le_mul_of_nonneg_left hinv_sum (mul_nonneg hkm1_nn hlog2X_nn)
      calc Real.log p * ∑ u ∈ Finset.Icc (u_star + 1) U, ((B u).card : ℝ)
          ≤ ((U - u_star : ℕ) : ℝ) * Real.log p +
            ((k : ℝ) - 1) * M * ∑ u ∈ Finset.Icc (u_star + 1) U, (u : ℝ)⁻¹ := hcell_sum
        _ ≤ M + ((k : ℝ) - 1) * M * (1 + Real.log (2 * n)) := add_le_add h_lin_le h_term2
        _ ≤ M * (1 + Real.log (2 * n)) + ((k : ℝ) - 1) * M * (1 + Real.log (2 * n)) :=
            add_le_add hM_le le_rfl
        _ = (k : ℝ) * M * (1 + Real.log (2 * n)) := by ring
    · have hu0_pos : 1 ≤ u0 := Nat.pos_of_ne_zero hu0z
      have hu_star_pos : 1 ≤ u_star := hu_eq_u0 ▸ hu0_pos
      have hinv_sum := sum_inv_Icc_le_log_div hu_star_pos hu_lt_U.le
      have hu_star_r_pos : (0 : ℝ) < u_star := by exact_mod_cast hu_star_pos
      have hU_div_lt : (U : ℝ) / (u_star : ℝ) < 2 * (n : ℝ) := by
        have h2u : (u0 : ℝ) + 1 ≤ 2 * (u0 : ℝ) := by
          have : (1 : ℝ) ≤ u0 := by exact_mod_cast hu0_pos
          linarith
        have hlt1 : (k : ℝ) * M / ((n : ℝ) * Real.log p) < 2 * (u_star : ℝ) := by
          rw [hu_eq_u0]
          exact lt_of_lt_of_le hfloor_lt h2u
        have hden_pos : 0 < (n : ℝ) * Real.log p := mul_pos hn_pos hlogp_pos
        have hlt2 : (k : ℝ) * M < 2 * (u_star : ℝ) * ((n : ℝ) * Real.log p) :=
          (div_lt_iff₀ hden_pos).mp hlt1
        have hU_le_kM : (U : ℝ) * Real.log p ≤ (k : ℝ) * M :=
          hU_mul.trans (le_mul_of_one_le_left hlog2X_nn hk_ge1)
        have hlt3 : (U : ℝ) * Real.log p < 2 * (n : ℝ) * (u_star : ℝ) * Real.log p := by
          linarith
        have hlt4 : (U : ℝ) < 2 * (n : ℝ) * (u_star : ℝ) :=
          lt_of_mul_lt_mul_right hlt3 hlogp_pos.le
        exact (div_lt_iff₀ hu_star_r_pos).mpr hlt4
      have hlog_div_le : Real.log ((U : ℝ) / (u_star : ℝ)) ≤ Real.log (2 * n) := by
        have hU_pos_r : (0 : ℝ) < U := by exact_mod_cast hU_pos
        refine Real.log_le_log (div_pos hU_pos_r hu_star_r_pos) ?_
        exact hU_div_lt.le
      have hinv_le : ∑ u ∈ Finset.Icc (u_star + 1) U, (u : ℝ)⁻¹ ≤ 1 + Real.log (2 * n) :=
        (hinv_sum.trans hlog_div_le).trans (by linarith)
      have h_term2 : ((k : ℝ) - 1) * M * ∑ u ∈ Finset.Icc (u_star + 1) U, (u : ℝ)⁻¹ ≤
          ((k : ℝ) - 1) * M * (1 + Real.log (2 * n)) :=
        mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hkm1_nn hlog2X_nn)
      calc Real.log p * ∑ u ∈ Finset.Icc (u_star + 1) U, ((B u).card : ℝ)
          ≤ ((U - u_star : ℕ) : ℝ) * Real.log p +
            ((k : ℝ) - 1) * M * ∑ u ∈ Finset.Icc (u_star + 1) U, (u : ℝ)⁻¹ := hcell_sum
        _ ≤ M + ((k : ℝ) - 1) * M * (1 + Real.log (2 * n)) := add_le_add h_lin_le h_term2
        _ ≤ M * (1 + Real.log (2 * n)) + ((k : ℝ) - 1) * M * (1 + Real.log (2 * n)) :=
            add_le_add hM_le le_rfl
        _ = (k : ℝ) * M * (1 + Real.log (2 * n)) := by ring
  calc Real.log p * ∑ u ∈ Finset.Icc 1 U, ((B u).card : ℝ)
      = Real.log p * ∑ u ∈ Finset.Icc 1 u_star, ((B u).card : ℝ) +
        Real.log p * ∑ u ∈ Finset.Icc (u_star + 1) U, ((B u).card : ℝ) := by
        rw [hsplit_r, mul_add]
    _ ≤ (k : ℝ) * M + (k : ℝ) * M * (1 + Real.log (2 * n)) := add_le_add h_head h_tail
    _ = (k : ℝ) * (2 + Real.log (2 * n)) * M := by ring

theorem sum_log_add_sub_logGcdP_le {A P : Finset ℕ} (hA : AddSmooth A P)
    {a Xmax : ℕ} (ha : a ∈ A) (hmax : ∀ b ∈ A, b ≤ Xmax) :
    ∑ b ∈ A.erase a, (Real.log (a + b) - logGcdP P a b) ≤
      ((A.card - 1 : ℕ) : ℝ) * Real.log 2 +
        (P.card : ℝ) ^ 2 * (2 + Real.log (2 * A.card)) * Real.log (2 * Xmax) := by
  classical
  have ha_pos : 0 < a := hA.2.1 a ha
  have hXmax_pos : 1 ≤ Xmax := ha_pos.trans_le (hmax a ha)
  by_cases hP0 : P.card = 0
  · have hP_empty : P = ∅ := Finset.card_eq_zero.mp hP0
    have h_erase_empty : A.erase a = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      rw [Finset.mem_erase] at hb
      have hb_pos : 0 < b := hA.2.1 b hb.2
      have hmin_mem : (a + b).minFac ∈ (a + b).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
      have hsub := hA.2.2 a ha b hb.2 hb.1.symm hmin_mem
      rw [hP_empty] at hsub
      exact Finset.notMem_empty _ hsub
    rw [h_erase_empty, Finset.sum_empty, hP0]
    simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  rcases hA with ⟨hP, hpos, hsum_smooth⟩
  set n := A.card
  set k := P.card
  set M := Real.log (2 * (Xmax : ℝ))
  let U : ℕ → ℕ := fun p => Nat.log p (2 * Xmax)
  let e' : ℕ → ℕ := fun p => a.factorization p + (if p = 2 then 1 else 0)
  have h_decomp : ∑ b ∈ A.erase a, (Real.log (a + b) - logGcdP P a b) ≤
      ((n - 1 : ℕ) : ℝ) * Real.log 2 +
      ∑ p ∈ P, Real.log p * ∑ u ∈ Finset.Icc 1 (U p),
        (((A.erase a).filter (fun b => p ^ (e' p + u) ∣ a + b)).card : ℝ) := by
    have hpt : ∀ b ∈ A.erase a,
        Real.log (a + b) - logGcdP P a b ≤
          (∑ p ∈ P, (if p = 2 then (1 : ℝ) else 0) * Real.log p) +
          ∑ p ∈ P, (((a + b).factorization p - e' p : ℕ) : ℝ) * Real.log p := by
      intro b hb
      rw [Finset.mem_erase] at hb
      have hb_pos : 0 < b := hpos b hb.2
      have hsum_pos : 0 < a + b := Nat.add_pos_left ha_pos _
      have hlog_eq : Real.log ((a : ℝ) + b) =
          ∑ p ∈ P, (((a + b).factorization p : ℕ) : ℝ) * Real.log p := by
        have h1 := log_eq_sum_factorization P hP hsum_pos (hsum_smooth a ha b hb.2 hb.1.symm)
        push_cast at h1; exact h1
      rw [hlog_eq]
      unfold logGcdP
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hlp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
      have hle := factorization_add_sub_min_le (hP p hp) ha_pos hb_pos
      have hmul := mul_le_mul_of_nonneg_right hle hlp_nn
      dsimp [e']
      linarith
    have hsum1 : ∑ b ∈ A.erase a, (Real.log (a + b) - logGcdP P a b) ≤
        ((n - 1 : ℕ) : ℝ) * (∑ p ∈ P, (if p = 2 then (1 : ℝ) else 0) * Real.log p) +
        ∑ b ∈ A.erase a, ∑ p ∈ P, (((a + b).factorization p - e' p : ℕ) : ℝ) * Real.log p := by
      calc ∑ b ∈ A.erase a, (Real.log (a + b) - logGcdP P a b)
          ≤ ∑ b ∈ A.erase a,
              ((∑ p ∈ P, (if p = 2 then (1 : ℝ) else 0) * Real.log p) +
              ∑ p ∈ P, (((a + b).factorization p - e' p : ℕ) : ℝ) * Real.log p) :=
            Finset.sum_le_sum hpt
        _ = ((A.erase a).card : ℝ) * (∑ p ∈ P, (if p = 2 then (1 : ℝ) else 0) * Real.log p) +
            ∑ b ∈ A.erase a, ∑ p ∈ P,
              (((a + b).factorization p - e' p : ℕ) : ℝ) * Real.log p := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = ((n - 1 : ℕ) : ℝ) * (∑ p ∈ P, (if p = 2 then (1 : ℝ) else 0) * Real.log p) +
            ∑ b ∈ A.erase a, ∑ p ∈ P,
              (((a + b).factorization p - e' p : ℕ) : ℝ) * Real.log p := by
            rw [Finset.card_erase_of_mem ha]
    have hsum_two : ∑ p ∈ P, (if p = 2 then (1 : ℝ) else 0) * Real.log p ≤ Real.log 2 := by
      by_cases h2P : (2 : ℕ) ∈ P
      · have heq : ∑ p ∈ P, (if p = 2 then (1 : ℝ) else 0) * Real.log p = Real.log 2 := by
          rw [Finset.sum_eq_single 2]
          · simp
          · intro p _ hp2; simp [hp2]
          · intro h2not; exact absurd h2P h2not
        exact heq.le
      · have hzero : ∑ p ∈ P, (if p = 2 then (1 : ℝ) else 0) * Real.log p = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          have hp2 : p ≠ 2 := fun h => h2P (h ▸ hp)
          simp [hp2]
        rw [hzero]
        exact Real.log_nonneg (by norm_num)
    have hterm1 : ((n - 1 : ℕ) : ℝ) * (∑ p ∈ P, (if p = 2 then (1 : ℝ) else 0) * Real.log p) ≤
        ((n - 1 : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hsum_two (Nat.cast_nonneg _)
    have hswap : ∑ b ∈ A.erase a, ∑ p ∈ P,
          (((a + b).factorization p - e' p : ℕ) : ℝ) * Real.log p =
        ∑ p ∈ P, Real.log p * ∑ u ∈ Finset.Icc 1 (U p),
          (((A.erase a).filter (fun b => p ^ (e' p + u) ∣ a + b)).card : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      have h1 : ∑ b ∈ A.erase a, (((a + b).factorization p - e' p : ℕ) : ℝ) * Real.log p =
          Real.log p * ∑ b ∈ A.erase a, (((Finset.Icc 1 (U p)).sum
            (fun u => if p ^ (e' p + u) ∣ a + b then 1 else 0) : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.mem_erase] at hb
        have hb_pos : 0 < b := hpos b hb.2
        have hsum_pos : 0 < a + b := Nat.add_pos_left ha_pos _
        have hle_2X : a + b ≤ 2 * Xmax := by
          have h1 := hmax a ha
          have h2 := hmax b hb.2
          omega
        have hU : (a + b).factorization p ≤ U p :=
          (factorization_le_nat_log (hP p hp) hsum_pos).trans (Nat.log_mono_right hle_2X)
        rw [sub_factorization_eq_card_Icc (hP p hp) hsum_pos hU, mul_comm]
      rw [h1]
      congr 1
      push_cast
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [Finset.sum_boole]
    linarith
  have h_per_p : ∀ p ∈ P,
      Real.log p * ∑ u ∈ Finset.Icc 1 (U p),
        (((A.erase a).filter (fun b => p ^ (e' p + u) ∣ a + b)).card : ℝ) ≤
      (k : ℝ) * (2 + Real.log (2 * n)) * M :=
    fun p hp => sum_log_add_per_prime ⟨hP, hpos, hsum_smooth⟩ ha hp hmax
  calc ∑ b ∈ A.erase a, (Real.log (a + b) - logGcdP P a b)
      ≤ ((n - 1 : ℕ) : ℝ) * Real.log 2 +
        ∑ p ∈ P, Real.log p * ∑ u ∈ Finset.Icc 1 (U p),
          (((A.erase a).filter (fun b => p ^ (e' p + u) ∣ a + b)).card : ℝ) := h_decomp
    _ ≤ ((n - 1 : ℕ) : ℝ) * Real.log 2 +
        ∑ _p ∈ P, (k : ℝ) * (2 + Real.log (2 * n)) * M :=
        add_le_add le_rfl (Finset.sum_le_sum h_per_p)
    _ = ((n - 1 : ℕ) : ℝ) * Real.log 2 + (k : ℝ) ^ 2 * (2 + Real.log (2 * n)) * M := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end Erdos126
