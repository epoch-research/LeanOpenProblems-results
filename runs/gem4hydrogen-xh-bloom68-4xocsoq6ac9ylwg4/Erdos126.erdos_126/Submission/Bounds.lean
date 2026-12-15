import Submission.Basic

/-!
# Dyadic Collision-Entropy Bound and Short-Interval Smooth Bound
-/

namespace Erdos126

open Finset

theorem dyadic_card_bound {S P : Finset ℕ} (hS : AddSmooth S P)
    {X : ℕ} (hX : 2 ≤ X) (hdy : ∀ a ∈ S, X ≤ 2 * a ∧ a ≤ X) :
    (S.card : ℝ) ≤ 1 + (P.card : ℝ) * Real.log (2 * X) / Real.log 2 := by
  classical
  rcases hS with ⟨hP, hpos, hsum_smooth⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2X_ge : (1 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
  by_cases hcard : S.card ≤ 1
  · have hnn : 0 ≤ (P.card : ℝ) * Real.log (2 * X) / Real.log 2 :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h2X_ge)) hlog2_pos.le
    have hcard_r : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    linarith
  have hcard_ge : 2 ≤ S.card := by omega
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  let T : ℕ → ℕ := fun p => Nat.log p (2 * X)
  have h_lhs : (S.offDiag.card : ℝ) * Real.log X ≤
      ∑ x ∈ S.offDiag, Real.log ((x.1 + x.2 : ℕ) : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mem_offDiag] at hx
    have h1 := (hdy x.1 hx.1).1
    have h2 := (hdy x.2 hx.2.1).1
    have hle : (X : ℝ) ≤ ((x.1 + x.2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : X ≤ x.1 + x.2)
    exact Real.log_le_log hX_pos hle
  have h_sum_eq : ∑ x ∈ S.offDiag, Real.log ((x.1 + x.2 : ℕ) : ℝ) =
      ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T p),
        (((S.offDiag).filter (fun x => p ^ t ∣ x.1 + x.2)).card : ℝ) := by
    have hstep1 : ∑ x ∈ S.offDiag, Real.log ((x.1 + x.2 : ℕ) : ℝ) =
        ∑ x ∈ S.offDiag, ∑ p ∈ P,
          (((x.1 + x.2).factorization p : ℕ) : ℝ) * Real.log p := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_offDiag] at hx
      have hxp : 0 < x.1 + x.2 := Nat.add_pos_left (hpos x.1 hx.1) _
      exact log_eq_sum_factorization P hP hxp (hsum_smooth x.1 hx.1 x.2 hx.2.1 hx.2.2)
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hstep2 : ∑ x ∈ S.offDiag, (((x.1 + x.2).factorization p : ℕ) : ℝ) * Real.log p =
        Real.log p * ∑ x ∈ S.offDiag, (((Finset.Icc 1 (T p)).sum
          (fun t => if p ^ t ∣ x.1 + x.2 then 1 else 0) : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_offDiag] at hx
      have hxp : 0 < x.1 + x.2 := Nat.add_pos_left (hpos x.1 hx.1) _
      have hle_2X : x.1 + x.2 ≤ 2 * X := by
        have h1 := (hdy x.1 hx.1).2
        have h2 := (hdy x.2 hx.2.1).2
        omega
      have hT : (x.1 + x.2).factorization p ≤ T p :=
        (factorization_le_nat_log (hP p hp) hxp).trans (Nat.log_mono_right hle_2X)
      rw [factorization_eq_card_Icc_dvd (hP p hp) hxp hT, mul_comm]
    rw [hstep2]
    congr 1
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_boole, Finset.card_filter]
  have h_coll : ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T p),
        (((S.offDiag).filter (fun x => p ^ t ∣ x.1 + x.2)).card : ℝ) ≤
      (S.card : ℝ) * (P.card : ℝ) * Real.log (2 * X) +
      ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T p),
        (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ) := by
    have h1 : ∀ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T p),
          (((S.offDiag).filter (fun x => p ^ t ∣ x.1 + x.2)).card : ℝ) ≤
        (S.card : ℝ) * ((T p : ℝ) * Real.log p) +
        Real.log p * ∑ t ∈ Finset.Icc 1 (T p),
          (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ) := by
      intro p hp
      have hlp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
      have hsum_le : ∑ t ∈ Finset.Icc 1 (T p),
            (((S.offDiag).filter (fun x => p ^ t ∣ x.1 + x.2)).card : ℝ) ≤
          ∑ t ∈ Finset.Icc 1 (T p), ((S.card : ℝ) +
            (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        exact_mod_cast residue_collision_bound S (pow_pos (hP p hp).pos t)
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_le
      have h_sub : T p + 1 - 1 = T p := by omega
      rw [h_sub] at hsum_le
      calc Real.log p * ∑ t ∈ Finset.Icc 1 (T p),
              (((S.offDiag).filter (fun x => p ^ t ∣ x.1 + x.2)).card : ℝ)
          ≤ Real.log p * ((T p : ℝ) * (S.card : ℝ) +
              ∑ t ∈ Finset.Icc 1 (T p),
                (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le hlp_nn
        _ = (S.card : ℝ) * ((T p : ℝ) * Real.log p) +
            Real.log p * ∑ t ∈ Finset.Icc 1 (T p),
              (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ) := by ring
    calc ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T p),
            (((S.offDiag).filter (fun x => p ^ t ∣ x.1 + x.2)).card : ℝ)
        ≤ ∑ p ∈ P, ((S.card : ℝ) * ((T p : ℝ) * Real.log p) +
            Real.log p * ∑ t ∈ Finset.Icc 1 (T p),
              (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ)) :=
          Finset.sum_le_sum h1
      _ = (S.card : ℝ) * (∑ p ∈ P, (T p : ℝ) * Real.log p) +
          ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T p),
            (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (S.card : ℝ) * (P.card : ℝ) * Real.log (2 * X) +
          ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T p),
            (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ) := by
          refine add_le_add ?_ le_rfl
          have hT_le : ∑ p ∈ P, (T p : ℝ) * Real.log p ≤ (P.card : ℝ) * Real.log (2 * X) := by
            calc ∑ p ∈ P, (T p : ℝ) * Real.log p
                ≤ ∑ _p ∈ P, Real.log (2 * X) := by
                  refine Finset.sum_le_sum fun p hp => ?_
                  exact_mod_cast nat_log_mul_log_le (hP p hp).two_le (by omega : 0 < 2 * X)
              _ = (P.card : ℝ) * Real.log (2 * X) := by rw [Finset.sum_const, nsmul_eq_mul]
          calc (S.card : ℝ) * ∑ p ∈ P, (T p : ℝ) * Real.log p
              ≤ (S.card : ℝ) * ((P.card : ℝ) * Real.log (2 * X)) :=
                mul_le_mul_of_nonneg_left hT_le (Nat.cast_nonneg _)
            _ = (S.card : ℝ) * (P.card : ℝ) * Real.log (2 * X) := by ring
  have h_diff_ub : ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T p),
        (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ) ≤
      (S.offDiag.card : ℝ) * Real.log ((X : ℝ) / 2) := by
    have hswap : ∀ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T p),
          (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ) =
        ∑ x ∈ S.offDiag, (((Finset.Icc 1 (T p)).sum
          (fun t => if p ^ t ∣ absDiff x.1 x.2 then 1 else 0) : ℕ) : ℝ) * Real.log p := by
      intro p _
      have hcard_sum : ∑ t ∈ Finset.Icc 1 (T p),
            (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ) =
          ∑ x ∈ S.offDiag, (((Finset.Icc 1 (T p)).sum
            (fun t => if p ^ t ∣ absDiff x.1 x.2 then 1 else 0) : ℕ) : ℝ) := by
        push_cast
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_boole, Finset.card_filter]
      rw [hcard_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mem_offDiag] at hx
    have hpos_d : 0 < absDiff x.1 x.2 := absDiff_pos_of_ne hx.2.2
    have hpos_dr : (0 : ℝ) < absDiff x.1 x.2 := by exact_mod_cast hpos_d
    have hle_X2 : (absDiff x.1 x.2 : ℝ) ≤ (X : ℝ) / 2 := by
      have h2d := absDiff_le_sub_of_mem_dyadic (hdy x.1 hx.1).1 (hdy x.1 hx.1).2
        (hdy x.2 hx.2.1).1 (hdy x.2 hx.2.1).2
      have h2dr : 2 * (absDiff x.1 x.2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2d
      linarith
    calc ∑ p ∈ P, (((Finset.Icc 1 (T p)).sum
            (fun t => if p ^ t ∣ absDiff x.1 x.2 then 1 else 0) : ℕ) : ℝ) * Real.log p
        ≤ ∑ p ∈ P, ((absDiff x.1 x.2).factorization p : ℝ) * Real.log p := by
          refine Finset.sum_le_sum fun p hp => ?_
          refine mul_le_mul_of_nonneg_right ?_
            (Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le))
          exact_mod_cast card_Icc_dvd_le_factorization (hP p hp) hpos_d
      _ ≤ Real.log (absDiff x.1 x.2) := sum_factorization_mul_log_le P hP hpos_d
      _ ≤ Real.log ((X : ℝ) / 2) := Real.log_le_log hpos_dr hle_X2
  have hoff_card : (S.offDiag.card : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    rw [Finset.offDiag_card]
    have hle_sq : S.card ≤ S.card * S.card := Nat.le_mul_self _
    rw [Nat.cast_sub hle_sq, Nat.cast_mul]
    ring
  have hcomb : (S.card : ℝ) * ((S.card : ℝ) - 1) * Real.log 2 ≤
      (S.card : ℝ) * (P.card : ℝ) * Real.log (2 * X) := by
    have hlog_div : Real.log ((X : ℝ) / 2) = Real.log X - Real.log 2 :=
      Real.log_div hX_pos.ne' (by norm_num)
    have hstep1 : (S.offDiag.card : ℝ) * Real.log X ≤
        (S.card : ℝ) * (P.card : ℝ) * Real.log (2 * X) +
        (S.offDiag.card : ℝ) * (Real.log X - Real.log 2) := by
      rw [← hlog_div]
      linarith
    rw [hoff_card] at hstep1
    nlinarith
  have hS_pos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hdiv : ((S.card : ℝ) - 1) * Real.log 2 ≤ (P.card : ℝ) * Real.log (2 * X) := by
    nlinarith
  rw [← le_div_iff₀ hlog2_pos] at hdiv
  linarith

theorem card_le_of_max {A P : Finset ℕ} (hA : AddSmooth A P)
    (hAne : A.Nonempty) (_hmax2 : 2 ≤ A.max' hAne) :
    (A.card : ℝ) ≤ ((P.card : ℝ) + 1) * (Real.log (A.max' hAne) / Real.log 2 + 2) ^ 2 := by
  classical
  set a_max := A.max' hAne
  set J := Nat.log 2 a_max + 1
  have hA_cov : A ⊆ insert 1 ((Finset.Icc 1 J).biUnion
      (fun j => A.filter (fun a => 2 ^ j ≤ 2 * a ∧ a ≤ 2 ^ j))) := by
    intro a ha
    have ha_pos : 0 < a := hA.2.1 a ha
    have ha_le : a ≤ a_max := Finset.le_max' A a ha
    by_cases ha1 : a = 1
    · rw [ha1]
      exact Finset.mem_insert_self _ _
    · have ha2 : 2 ≤ a := by omega
      refine Finset.mem_insert_of_mem ?_
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 a + 1, Finset.mem_Icc.mpr ⟨by omega, Nat.add_le_add_right (Nat.log_mono_right ha_le) 1⟩, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨ha, ?_, ?_⟩
      · rw [pow_succ']
        exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
      · exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a).le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard_le : (A.card : ℝ) ≤ 1 + ∑ j ∈ Finset.Icc 1 J,
      ((A.filter (fun a => 2 ^ j ≤ 2 * a ∧ a ≤ 2 ^ j)).card : ℝ) := by
    have hnat : A.card ≤ 1 + ∑ j ∈ Finset.Icc 1 J,
        (A.filter (fun a => 2 ^ j ≤ 2 * a ∧ a ≤ 2 ^ j)).card := by
      calc A.card ≤ (insert 1 ((Finset.Icc 1 J).biUnion
            (fun j => A.filter (fun a => 2 ^ j ≤ 2 * a ∧ a ≤ 2 ^ j)))).card :=
          Finset.card_le_card hA_cov
        _ ≤ 1 + ((Finset.Icc 1 J).biUnion
            (fun j => A.filter (fun a => 2 ^ j ≤ 2 * a ∧ a ≤ 2 ^ j))).card :=
          (Finset.card_insert_le _ _).trans_eq (add_comm _ 1)
        _ ≤ 1 + ∑ j ∈ Finset.Icc 1 J,
            (A.filter (fun a => 2 ^ j ≤ 2 * a ∧ a ≤ 2 ^ j)).card :=
          Nat.add_le_add_left Finset.card_biUnion_le 1
    exact_mod_cast hnat
  have hterm_le : ∀ j ∈ Finset.Icc 1 J,
      ((A.filter (fun a => 2 ^ j ≤ 2 * a ∧ a ≤ 2 ^ j)).card : ℝ) ≤
        ((P.card : ℝ) + 1) * ((J : ℝ) + 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    set S := A.filter (fun a => 2 ^ j ≤ 2 * a ∧ a ≤ 2 ^ j)
    have hS : AddSmooth S P := by
      refine ⟨hA.1, ?_, ?_⟩
      · intro a ha; exact hA.2.1 a (Finset.mem_filter.mp ha).1
      · intro a ha b hb hab
        exact hA.2.2 a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    have hpow2 : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1
    have hdy := dyadic_card_bound hS hpow2 (fun a ha => (Finset.mem_filter.mp ha).2)
    have hlog_pow : Real.log (2 * ((2 ^ j : ℕ) : ℝ)) = ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
      have hcast : (2 : ℝ) * ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) := by
        push_cast; rw [pow_succ']
      rw [hcast, Real.log_pow]
    rw [hlog_pow, ← mul_assoc, mul_div_cancel_right₀ _ hlog2_pos.ne'] at hdy
    have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) + 1 := by
      exact_mod_cast (by omega : j + 1 ≤ J + 1)
    have hp_nn : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    have hJ1_nn : (0 : ℝ) ≤ (J : ℝ) + 1 := by positivity
    nlinarith
  have hsum_le : (A.card : ℝ) ≤ 1 + (J : ℝ) * (((P.card : ℝ) + 1) * ((J : ℝ) + 1)) := by
    calc (A.card : ℝ)
        ≤ 1 + ∑ j ∈ Finset.Icc 1 J,
            ((A.filter (fun a => 2 ^ j ≤ 2 * a ∧ a ≤ 2 ^ j)).card : ℝ) := hcard_le
      _ ≤ 1 + ∑ _j ∈ Finset.Icc 1 J, (((P.card : ℝ) + 1) * ((J : ℝ) + 1)) :=
          add_le_add le_rfl (Finset.sum_le_sum hterm_le)
      _ = 1 + (J : ℝ) * (((P.card : ℝ) + 1) * ((J : ℝ) + 1)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hsub : J + 1 - 1 = J := by omega
          rw [hsub]
  have hJ_bound : (J : ℝ) + 1 ≤ Real.log a_max / Real.log 2 + 2 := by
    have hlog_le := nat_log_mul_log_le (p := 2) (Y := a_max) le_rfl (by omega : 0 < a_max)
    have hdiv : (Nat.log 2 a_max : ℝ) ≤ Real.log a_max / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog_le
    have hJ_eq : (J : ℝ) = (Nat.log 2 a_max : ℝ) + 1 := by
      dsimp [J]; push_cast; rfl
    linarith
  have hJ_nn : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hP_nn : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hstep : (A.card : ℝ) ≤ ((P.card : ℝ) + 1) * ((J : ℝ) + 1) ^ 2 := by
    nlinarith
  have hsq : ((J : ℝ) + 1) ^ 2 ≤ (Real.log a_max / Real.log 2 + 2) ^ 2 := by
    have h1 : 0 ≤ (J : ℝ) + 1 := by positivity
    nlinarith
  exact hstep.trans (mul_le_mul_of_nonneg_left hsq (by positivity))

private lemma short_interval_L_lb {S P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (hS : ∀ s ∈ S, 0 < s ∧ s.primeFactors ⊆ P)
    {Z : ℕ} {H : ℝ} (hZ_pos : 0 < (Z : ℝ)) (_hH_pos : 0 < H)
    (hInt : ∀ s ∈ S, (Z : ℝ) ≤ s ∧ (s : ℝ) ≤ Z + H)
    (hH_le_Z : H ≤ Z) :
    (S.card : ℝ) * Real.log Z ≤
      (∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (Nat.log p (Nat.floor H)),
        ((S.filter (fun s => p ^ t ∣ s)).card : ℝ)) +
      (P.card : ℝ) * Real.log (2 * Z) := by
  classical
  set Hnat := Nat.floor H
  let T' : ℕ → ℕ := fun p => Nat.log p Hnat
  let T : ℕ → ℕ := fun p => Nat.log p (2 * Z)
  let c : ℕ → ℕ → ℕ := fun p t => (S.filter (fun s => p ^ t ∣ s)).card
  have hc_tail : ∀ p ∈ P, ∀ t, T' p < t → c p t ≤ 1 := by
    intro p hp t ht
    rw [Finset.card_le_one]
    intro s₁ hs₁ s₂ hs₂
    rw [Finset.mem_filter] at hs₁ hs₂
    by_contra hne
    have hpos_d : 0 < absDiff s₁ s₂ := absDiff_pos_of_ne hne
    have hdvd_d : p ^ t ∣ absDiff s₁ s₂ := by
      unfold absDiff
      split_ifs
      · exact Nat.dvd_sub hs₂.2 hs₁.2
      · exact Nat.dvd_sub hs₁.2 hs₂.2
    have hle_d : p ^ t ≤ absDiff s₁ s₂ := Nat.le_of_dvd hpos_d hdvd_d
    have hlt_pow : Hnat < p ^ t := by
      have h1 : Hnat < p ^ (T' p + 1) := Nat.lt_pow_succ_log_self (hP p hp).one_lt Hnat
      have h2 : p ^ (T' p + 1) ≤ p ^ t := Nat.pow_le_pow_right (hP p hp).pos ht
      omega
    have hd_le_H : (absDiff s₁ s₂ : ℝ) ≤ H := by
      have h1 := hInt s₁ hs₁.1
      have h2 := hInt s₂ hs₂.1
      unfold absDiff
      split_ifs with hle12
      · rw [Nat.cast_sub hle12]; linarith
      · rw [Nat.cast_sub (le_of_not_ge hle12)]; linarith
    have hd_le_Hnat : absDiff s₁ s₂ ≤ Hnat := Nat.le_floor hd_le_H
    omega
  have hS_lb : (S.card : ℝ) * Real.log Z ≤ ∑ s ∈ S, Real.log s := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun s hs => ?_
    exact Real.log_le_log hZ_pos (hInt s hs).1
  have hs_le_2Z : ∀ s ∈ S, s ≤ 2 * Z := by
    intro s hs
    have hs2 := (hInt s hs).2
    have hsr : (s : ℝ) ≤ ((2 * Z : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hsr
  have hsum_eq : ∑ s ∈ S, Real.log s =
      ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T p), (c p t : ℝ) := by
    have h1 : ∑ s ∈ S, Real.log s =
        ∑ s ∈ S, ∑ p ∈ P, ((s.factorization p : ℕ) : ℝ) * Real.log p := by
      refine Finset.sum_congr rfl fun s hs => ?_
      exact log_eq_sum_factorization P hP (hS s hs).1 (hS s hs).2
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h2 : ∑ s ∈ S, ((s.factorization p : ℕ) : ℝ) * Real.log p =
        Real.log p * ∑ s ∈ S, (((Finset.Icc 1 (T p)).sum
          (fun t => if p ^ t ∣ s then 1 else 0) : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hT : s.factorization p ≤ T p :=
        (factorization_le_nat_log (hP p hp) (hS s hs).1).trans (Nat.log_mono_right (hs_le_2Z s hs))
      rw [factorization_eq_card_Icc_dvd (hP p hp) (hS s hs).1 hT, mul_comm]
    rw [h2]
    congr 1
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Finset.sum_boole, c]
  have hZ_nat_pos : 0 < Z := by exact_mod_cast hZ_pos
  have hsplit_p : ∀ p ∈ P,
      Real.log p * ∑ t ∈ Finset.Icc 1 (T p), (c p t : ℝ) ≤
      Real.log p * ∑ t ∈ Finset.Icc 1 (T' p), (c p t : ℝ) + Real.log (2 * Z) := by
    intro p hp
    have hlp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
    have hpart : ∑ t ∈ Finset.Icc 1 (T p), (c p t : ℝ) =
        ∑ t ∈ (Finset.Icc 1 (T p)).filter (fun t => t ≤ T' p), (c p t : ℝ) +
        ∑ t ∈ (Finset.Icc 1 (T p)).filter (fun t => T' p < t), (c p t : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (T p)) (fun t => t ≤ T' p)]
      congr 1
      refine Finset.sum_congr (by ext t; simp [not_le]) (fun _ _ => rfl)
    have hle1 : ∑ t ∈ (Finset.Icc 1 (T p)).filter (fun t => t ≤ T' p), (c p t : ℝ) ≤
        ∑ t ∈ Finset.Icc 1 (T' p), (c p t : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
      exact ⟨ht.1.1, ht.2⟩
    have hle2 : ∑ t ∈ (Finset.Icc 1 (T p)).filter (fun t => T' p < t), (c p t : ℝ) ≤
        (T p : ℝ) := by
      calc ∑ t ∈ (Finset.Icc 1 (T p)).filter (fun t => T' p < t), (c p t : ℝ)
          ≤ ∑ _t ∈ (Finset.Icc 1 (T p)).filter (fun t => T' p < t), (1 : ℝ) := by
            refine Finset.sum_le_sum fun t ht => ?_
            exact_mod_cast hc_tail p hp t (Finset.mem_filter.mp ht).2
        _ = (((Finset.Icc 1 (T p)).filter (fun t => T' p < t)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((Finset.Icc 1 (T p)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = (T p : ℝ) := by simp [Nat.card_Icc]
    have hT_log : Real.log p * (T p : ℝ) ≤ Real.log (2 * Z) := by
      rw [mul_comm]
      exact_mod_cast nat_log_mul_log_le (hP p hp).two_le (by omega : 0 < 2 * Z)
    calc Real.log p * ∑ t ∈ Finset.Icc 1 (T p), (c p t : ℝ)
        = Real.log p * (∑ t ∈ (Finset.Icc 1 (T p)).filter (fun t => t ≤ T' p), (c p t : ℝ) +
            ∑ t ∈ (Finset.Icc 1 (T p)).filter (fun t => T' p < t), (c p t : ℝ)) := by
          rw [hpart]
      _ ≤ Real.log p * (∑ t ∈ Finset.Icc 1 (T' p), (c p t : ℝ) + (T p : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hle1 hle2) hlp_nn
      _ ≤ Real.log p * ∑ t ∈ Finset.Icc 1 (T' p), (c p t : ℝ) + Real.log (2 * Z) := by
          rw [mul_add]
          exact add_le_add le_rfl hT_log
  calc (S.card : ℝ) * Real.log Z
      ≤ ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T p), (c p t : ℝ) := hS_lb.trans_eq hsum_eq
    _ ≤ ∑ p ∈ P, (Real.log p * ∑ t ∈ Finset.Icc 1 (T' p), (c p t : ℝ) + Real.log (2 * Z)) :=
        Finset.sum_le_sum hsplit_p
    _ = (∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T' p), (c p t : ℝ)) +
          (P.card : ℝ) * Real.log (2 * Z) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

private lemma short_interval_sq_ub {S P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    {Z Hnat : ℕ} {H : ℝ}
    (hInt : ∀ s ∈ S, (Z : ℝ) ≤ s ∧ (s : ℝ) ≤ Z + H) :
    ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (Nat.log p Hnat),
        ((S.filter (fun s => p ^ t ∣ s)).card : ℝ) ^ 2 ≤
      (∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (Nat.log p Hnat),
        ((S.filter (fun s => p ^ t ∣ s)).card : ℝ)) +
      (S.offDiag.card : ℝ) * Real.log H := by
  classical
  let T' : ℕ → ℕ := fun p => Nat.log p Hnat
  let c : ℕ → ℕ → ℕ := fun p t => (S.filter (fun s => p ^ t ∣ s)).card
  have h_pair_eq : ∀ p t, c p t * c p t =
      c p t + ((S.offDiag).filter (fun x => p ^ t ∣ x.1 ∧ p ^ t ∣ x.2)).card := by
    intro p t
    set St := S.filter (fun s => p ^ t ∣ s)
    have hprod : St ×ˢ St = St.diag ∪ St.offDiag := by
      ext ⟨a, b⟩
      simp only [Finset.mem_product, Finset.mem_union, Finset.mem_diag, Finset.mem_offDiag]
      by_cases h : a = b <;> simp [h]
    have hdisj : Disjoint St.diag St.offDiag := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_diag, Finset.mem_offDiag] at h1 h2
      exact h2.2.2 h1.2
    have hoff_eq : St.offDiag = (S.offDiag).filter (fun x => p ^ t ∣ x.1 ∧ p ^ t ∣ x.2) := by
      ext ⟨a, b⟩
      simp only [St, Finset.mem_offDiag, Finset.mem_filter]
      tauto
    calc c p t * c p t = (St ×ˢ St).card := by rw [Finset.card_product]
      _ = St.diag.card + St.offDiag.card := by rw [hprod, Finset.card_union_of_disjoint hdisj]
      _ = c p t + ((S.offDiag).filter (fun x => p ^ t ∣ x.1 ∧ p ^ t ∣ x.2)).card := by
          rw [Finset.diag_card, hoff_eq]
  have h_diff_le : ∀ p t, ((S.offDiag).filter (fun x => p ^ t ∣ x.1 ∧ p ^ t ∣ x.2)).card ≤
      ((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card := by
    intro p t
    refine Finset.card_le_card ?_
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    unfold absDiff
    split_ifs
    · exact Nat.dvd_sub hx.2.2 hx.2.1
    · exact Nat.dvd_sub hx.2.1 hx.2.2
  have h_p_le : ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T' p), (c p t : ℝ) ^ 2 ≤
      (∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T' p), (c p t : ℝ)) +
      ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T' p),
        (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ) := by
    have hper : ∀ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T' p), (c p t : ℝ) ^ 2 ≤
        Real.log p * ∑ t ∈ Finset.Icc 1 (T' p), (c p t : ℝ) +
        Real.log p * ∑ t ∈ Finset.Icc 1 (T' p),
          (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ) := by
      intro p hp
      have hlp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hlp_nn
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      have hnat : c p t * c p t ≤ c p t +
          ((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card :=
        (h_pair_eq p t).le.trans (Nat.add_le_add_left (h_diff_le p t) _)
      have hreal : ((c p t * c p t : ℕ) : ℝ) ≤
          ((c p t + ((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal
      simpa only [sq] using hreal
    calc ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T' p), (c p t : ℝ) ^ 2
        ≤ ∑ p ∈ P, (Real.log p * ∑ t ∈ Finset.Icc 1 (T' p), (c p t : ℝ) +
            Real.log p * ∑ t ∈ Finset.Icc 1 (T' p),
              (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ)) :=
          Finset.sum_le_sum hper
      _ = (∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T' p), (c p t : ℝ)) +
          ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T' p),
            (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ) :=
          Finset.sum_add_distrib
  have h_off_ub : ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T' p),
        (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ) ≤
      (S.offDiag.card : ℝ) * Real.log H := by
    have hswap : ∀ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T' p),
          (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ) =
        ∑ x ∈ S.offDiag, (((Finset.Icc 1 (T' p)).sum
          (fun t => if p ^ t ∣ absDiff x.1 x.2 then 1 else 0) : ℕ) : ℝ) * Real.log p := by
      intro p _
      have hcard_sum : ∑ t ∈ Finset.Icc 1 (T' p),
            (((S.offDiag).filter (fun x => p ^ t ∣ absDiff x.1 x.2)).card : ℝ) =
          ∑ x ∈ S.offDiag, (((Finset.Icc 1 (T' p)).sum
            (fun t => if p ^ t ∣ absDiff x.1 x.2 then 1 else 0) : ℕ) : ℝ) := by
        push_cast
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_boole, Finset.card_filter]
      rw [hcard_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mem_offDiag] at hx
    have hpos_d : 0 < absDiff x.1 x.2 := absDiff_pos_of_ne hx.2.2
    have hpos_dr : (0 : ℝ) < absDiff x.1 x.2 := by exact_mod_cast hpos_d
    have hle_H : (absDiff x.1 x.2 : ℝ) ≤ H := by
      have h1 := hInt x.1 hx.1
      have h2 := hInt x.2 hx.2.1
      unfold absDiff
      split_ifs with hle12
      · rw [Nat.cast_sub hle12]; linarith
      · rw [Nat.cast_sub (le_of_not_ge hle12)]; linarith
    calc ∑ p ∈ P, (((Finset.Icc 1 (T' p)).sum
            (fun t => if p ^ t ∣ absDiff x.1 x.2 then 1 else 0) : ℕ) : ℝ) * Real.log p
        ≤ ∑ p ∈ P, ((absDiff x.1 x.2).factorization p : ℝ) * Real.log p := by
          refine Finset.sum_le_sum fun p hp => ?_
          refine mul_le_mul_of_nonneg_right ?_
            (Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le))
          exact_mod_cast card_Icc_dvd_le_factorization (hP p hp) hpos_d
      _ ≤ Real.log (absDiff x.1 x.2) := sum_factorization_mul_log_le P hP hpos_d
      _ ≤ Real.log H := Real.log_le_log hpos_dr hle_H
  exact h_p_le.trans (add_le_add le_rfl h_off_ub)

theorem short_interval_smooth_card_lt {S P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hPk : 1 ≤ P.card)
    (hS : ∀ s ∈ S, 0 < s ∧ s.primeFactors ⊆ P)
    {Z : ℕ} {H : ℝ} (hZ : 16 ≤ Z) (_hH1 : 1 ≤ H)
    (hInt : ∀ s ∈ S, (Z : ℝ) ≤ s ∧ (s : ℝ) ≤ Z + H)
    (hH_bound : 2 * (P.card : ℝ) * Real.log H ≤ Real.log Z) :
    S.card < 4 * P.card := by
  classical
  by_cases hH2 : H < 2
  · have hsub : S ⊆ Finset.Icc Z (Z + 1) := by
      intro s hs
      obtain ⟨hs1, hs2⟩ := hInt s hs
      rw [Finset.mem_Icc]
      have hs1_nat : Z ≤ s := by exact_mod_cast hs1
      have hs2_lt : (s : ℝ) < (Z + 2 : ℕ) := by push_cast; linarith
      have hs2_nat : s < Z + 2 := by exact_mod_cast hs2_lt
      omega
    have hcard : S.card ≤ 2 := by
      calc S.card ≤ (Finset.Icc Z (Z + 1)).card := Finset.card_le_card hsub
        _ = 2 := by simp [Nat.card_Icc]; omega
    omega
  by_cases hS0 : S.card = 0
  · rw [hS0]; omega
  have hS_pos_nat : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
  have hH_ge2 : 2 ≤ H := le_of_not_gt hH2
  have hZ_pos : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have hH_pos : 0 < H := by linarith
  have hlogZ_pos : 0 < Real.log Z := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
  have hlogH_pos : 0 < Real.log H := Real.log_pos (by linarith)
  have hH_le_Z : H ≤ Z := by
    have hPk1 : (1 : ℝ) ≤ P.card := by exact_mod_cast hPk
    have hlogH_le : Real.log H ≤ Real.log Z := by nlinarith
    exact (Real.log_le_log_iff hH_pos hZ_pos).mp hlogH_le
  set Hnat := Nat.floor H
  have hHnat_ge2 : 2 ≤ Hnat := Nat.le_floor hH_ge2
  have hHnat_le : (Hnat : ℝ) ≤ H := Nat.floor_le hH_pos.le
  let T' : ℕ → ℕ := fun p => Nat.log p Hnat
  let c : ℕ → ℕ → ℕ := fun p t => (S.filter (fun s => p ^ t ∣ s)).card
  let L : ℝ := ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T' p), (c p t : ℝ)
  have hL_lb : (S.card : ℝ) * Real.log Z ≤ L + (P.card : ℝ) * Real.log (2 * Z) :=
    short_interval_L_lb hP hS hZ_pos hH_pos hInt hH_le_Z
  have h_sq_ub : ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T' p), (c p t : ℝ) ^ 2 ≤
      L + (S.offDiag.card : ℝ) * Real.log H :=
    short_interval_sq_ub hP hInt
  let I := P.sigma (fun p => Finset.Icc 1 (T' p))
  have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq I
    (fun i => Real.sqrt (Real.log i.1))
    (fun i => (c i.1 i.2 : ℝ) * Real.sqrt (Real.log i.1))
  have hsum_fg : ∑ i ∈ I, Real.sqrt (Real.log i.1) *
      ((c i.1 i.2 : ℝ) * Real.sqrt (Real.log i.1)) = L := by
    dsimp [I, L]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hlp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
    calc Real.sqrt (Real.log p) * ((c p t : ℝ) * Real.sqrt (Real.log p))
        = (c p t : ℝ) * (Real.sqrt (Real.log p) * Real.sqrt (Real.log p)) := by ring
      _ = (c p t : ℝ) * Real.log p := by rw [Real.mul_self_sqrt hlp_nn]
      _ = Real.log p * (c p t : ℝ) := by ring
  have hsum_f2 : ∑ i ∈ I, (Real.sqrt (Real.log i.1)) ^ 2 ≤ (P.card : ℝ) * Real.log H := by
    dsimp [I]
    rw [Finset.sum_sigma]
    calc ∑ p ∈ P, ∑ _t ∈ Finset.Icc 1 (T' p), (Real.sqrt (Real.log p)) ^ 2
        = ∑ p ∈ P, (T' p : ℝ) * Real.log p := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hlp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Real.sq_sqrt hlp_nn]
          have hsub : T' p + 1 - 1 = T' p := by omega
          rw [hsub]
      _ ≤ ∑ _p ∈ P, Real.log H := by
          refine Finset.sum_le_sum fun p hp => ?_
          have h1 := nat_log_mul_log_le (p := p) (Y := Hnat) (hP p hp).two_le (by omega)
          have h2 : Real.log Hnat ≤ Real.log H :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < Hnat)) hHnat_le
          exact h1.trans h2
      _ = (P.card : ℝ) * Real.log H := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_g2 : ∑ i ∈ I, ((c i.1 i.2 : ℝ) * Real.sqrt (Real.log i.1)) ^ 2 ≤
      L + (S.offDiag.card : ℝ) * Real.log H := by
    have heq : ∑ i ∈ I, ((c i.1 i.2 : ℝ) * Real.sqrt (Real.log i.1)) ^ 2 =
        ∑ p ∈ P, Real.log p * ∑ t ∈ Finset.Icc 1 (T' p), (c p t : ℝ) ^ 2 := by
      dsimp [I]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hlp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
      rw [mul_pow, Real.sq_sqrt hlp_nn]
      ring
    exact heq.le.trans h_sq_ub
  have hL_nn : 0 ≤ L := by
    refine Finset.sum_nonneg fun p hp => mul_nonneg
      (Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le))
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hsum_g2_nn : 0 ≤ ∑ i ∈ I, ((c i.1 i.2 : ℝ) * Real.sqrt (Real.log i.1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hsum_fg] at hcs_raw
  have hL_quad : L ^ 2 ≤ ((P.card : ℝ) * Real.log H) * (L + (S.offDiag.card : ℝ) * Real.log H) :=
    hcs_raw.trans (mul_le_mul hsum_f2 hsum_g2 hsum_g2_nn
      (mul_nonneg (Nat.cast_nonneg _) hlogH_pos.le))
  have hL_le_R : L ≤ ((S.card : ℝ) + 1) / 2 * Real.log Z := by
    by_contra hgt
    push Not at hgt
    set R := ((S.card : ℝ) + 1) / 2 * Real.log Z
    have hP_le : (P.card : ℝ) * Real.log H ≤ Real.log Z / 2 := by linarith
    have hP2_le : ((P.card : ℝ) * Real.log H) * Real.log H ≤ (Real.log Z) ^ 2 / 4 := by
      have hPk1 : (1 : ℝ) ≤ P.card := by exact_mod_cast hPk
      have hH_le_half : Real.log H ≤ Real.log Z / 2 := by nlinarith
      nlinarith
    have hoff_strict : (S.offDiag.card : ℝ) < (S.card : ℝ) * ((S.card : ℝ) + 1) := by
      rw [Finset.offDiag_card]
      have hle_sq : S.card ≤ S.card * S.card := Nat.le_mul_self _
      rw [Nat.cast_sub hle_sq, Nat.cast_mul]
      have hS_pos_r : (1 : ℝ) ≤ S.card := by exact_mod_cast hS_pos_nat
      linarith
    have h1 : ((P.card : ℝ) * Real.log H) * L ≤ (Real.log Z / 2) * L :=
      mul_le_mul_of_nonneg_right hP_le hL_nn
    have h2 : (((P.card : ℝ) * Real.log H) * Real.log H) * (S.offDiag.card : ℝ) <
        ((Real.log Z) ^ 2 / 4) * ((S.card : ℝ) * ((S.card : ℝ) + 1)) := by
      have hpos2 : 0 < (Real.log Z) ^ 2 / 4 := by positivity
      calc (((P.card : ℝ) * Real.log H) * Real.log H) * (S.offDiag.card : ℝ)
          ≤ ((Real.log Z) ^ 2 / 4) * (S.offDiag.card : ℝ) :=
            mul_le_mul_of_nonneg_right hP2_le (Nat.cast_nonneg _)
        _ < ((Real.log Z) ^ 2 / 4) * ((S.card : ℝ) * ((S.card : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hoff_strict hpos2
    have hL_quad' : L ^ 2 < (Real.log Z / 2) * L +
        (Real.log Z) ^ 2 / 4 * ((S.card : ℝ) * ((S.card : ℝ) + 1)) := by
      have hmul_assoc : ((P.card : ℝ) * Real.log H) * (L + (S.offDiag.card : ℝ) * Real.log H) =
          ((P.card : ℝ) * Real.log H) * L +
          (((P.card : ℝ) * Real.log H) * Real.log H) * (S.offDiag.card : ℝ) := by ring
      linarith
    have hR_eq : R ^ 2 - (Real.log Z / 2) * R =
        (Real.log Z) ^ 2 / 4 * ((S.card : ℝ) * ((S.card : ℝ) + 1)) := by
      dsimp [R]; ring
    have hL_gt : R ^ 2 - (Real.log Z / 2) * R < L ^ 2 - (Real.log Z / 2) * L := by
      have hS_nn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      have hdiff_pos : 0 < L - R := by linarith
      have hsum_gt : 0 < L + R - Real.log Z / 2 := by
        dsimp [R]
        nlinarith
      nlinarith
    linarith
  have hlog2_le : Real.log 2 ≤ Real.log Z / 4 := by
    have h16 : (2 : ℝ) ^ 4 ≤ (Z : ℝ) := by exact_mod_cast (by omega : 2 ^ 4 ≤ Z)
    have hlog16 : Real.log ((2 : ℝ) ^ 4) ≤ Real.log Z :=
      Real.log_le_log (by norm_num) h16
    rw [Real.log_pow] at hlog16
    push_cast at hlog16
    linarith
  have hlog2Z_le : Real.log (2 * Z) ≤ 5 / 4 * Real.log Z := by
    rw [Real.log_mul (by norm_num) hZ_pos.ne']
    linarith
  have hcomb : (S.card : ℝ) * Real.log Z ≤
      ((S.card : ℝ) + 1) / 2 * Real.log Z + (P.card : ℝ) * (5 / 4 * Real.log Z) := by
    have hPm : (P.card : ℝ) * Real.log (2 * Z) ≤ (P.card : ℝ) * (5 / 4 * Real.log Z) :=
      mul_le_mul_of_nonneg_left hlog2Z_le (Nat.cast_nonneg _)
    linarith
  have hcomb2 : ((S.card : ℝ) / 2) * Real.log Z ≤ (5 / 4 * (P.card : ℝ) + 1 / 2) * Real.log Z := by
    linarith
  have hdiv : (S.card : ℝ) / 2 ≤ 5 / 4 * (P.card : ℝ) + 1 / 2 :=
    le_of_mul_le_mul_right hcomb2 hlogZ_pos
  have hPk_r : (1 : ℝ) ≤ P.card := by exact_mod_cast hPk
  have hlt_real : (S.card : ℝ) < 4 * (P.card : ℝ) := by linarith
  exact_mod_cast hlt_real

end Erdos126
