import Submission.Scale
import Submission.Vdc

/-! Uniform dyadic box parameters and cancellation above the cutoff. -/
noncomputable section
namespace E821
open Finset Real Filter
open scoped ComplexConjugate

/-- The period dominates every fixed polynomial in the index. -/
theorem box_poly (a : ℕ) : ∀ᶠ k : ℕ in atTop, k^a ≤ 2^(k^4) := by
  filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) a one_lt_two).bound
    zero_lt_one] with k hk
  have h : (k:ℝ)^a ≤ 2^k := by
    simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (k:ℝ)^a),
      Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k), one_mul] using hk
  exact (show k^a ≤ 2^k by exact_mod_cast h).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_pow (by decide)))

/-- Every fixed power of the cutoff fits inside every admissible slab. -/
theorem box_u_pow (d n : ℕ) (hd : 0 < d) : ∀ᶠ k : ℕ in atTop,
    ∀ H : ℕ, 2^(k^200) ≤ H^d → (2^(k^197))^n ≤ H := by
  filter_upwards [eventually_ge_atTop (n*d)] with k hk H h
  refine (Nat.pow_le_pow_iff_left hd.ne').mp (le_trans ?_ h)
  rw [← pow_mul, ← pow_mul, show 200 = 197+3 by rfl, pow_add]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (hk.trans (Nat.le_pow (by decide))))

private lemma box_log {k n : ℕ} (hk : 1000 ≤ k) (hP : k^204 ≤ 2^(k^4))
    (hn : 0 < n) (h : n ≤ 2^(8*k^203)) : 4 * log (n:ℝ) ≤ (2:ℝ)^(k^4) := by
  calc
    _ ≤ 4 * log ((2:ℝ)^(8*k^203)) := by
      gcongr
      exact_mod_cast h
    _ ≤ 4 * ((8*k^203 : ℕ):ℝ) := by
      rw [log_pow]
      have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h2) (by norm_num)
    _ ≤ _ := by
      have ht : 4*(8*k^203) ≤ k^204 := by
        rw [← mul_assoc, show 204 = 203+1 by rfl, pow_succ' k 203]
        exact Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast ht.trans hP

/-- An arbitrary fixed polynomial range of modes. Below the range of `vdc_log`
we use the first derivative directly, retaining the period loss. -/
theorem box_modes (D : ℕ) (hD : 2 ≤ D) :
    ∃ N : ℕ, ∀ᶠ H : ℕ in atTop, ∀ (P : ℝ) (R q U : ℕ),
      1000 ≤ P → 1 ≤ q → (q:ℝ) ≤ P → P ≤ U → U^N ≤ H → R*H ≤ H^D →
      ∀ b : ℕ, ∀ m ∈ modes (R*H), (U:ℤ) < |m| →
        ‖dir P (slab H q b) (fun _ => 1) m‖ ≤ (H:ℝ) * P^2 / U := by
  obtain ⟨c, hc, hv⟩ := vdc_log D hD
  obtain ⟨n, hn⟩ := exists_nat_ge (1/c)
  refine ⟨n + 4*D, ?_⟩
  filter_upwards [hv, eventually_ge_atTop 1] with H v hH P R q U hp hq hq' hpu hu hR b m hm hm'
  have hp1 : 1 ≤ P := by linarith
  have hp0 : 0 < P := by linarith
  have hu1 : 1 ≤ (U:ℝ) := hp1.trans hpu
  have hu0 : 0 < (U:ℝ) := zero_lt_one.trans_le hu1
  have hU : (U:ℝ)^(n+4*D) ≤ H := by exact_mod_cast hu
  have hPH : P^(4*D) ≤ H := (pow_le_pow_left₀ hp0.le hpu _).trans
    ((pow_le_pow_right₀ hu1 (by omega)).trans hU)
  have hqH := (pow_le_pow_left₀ (Nat.cast_nonneg q) hq' _).trans hPH
  let t := (m:ℝ) / P
  have htval : |t| = |(m:ℝ)| / P := by simp only [t, abs_div, abs_of_pos hp0]
  have htU : (U:ℝ) / P ≤ |t| := by
    rw [htval]
    gcongr
    exact_mod_cast hm'.le
  have ht : 1 ≤ |t| := ((one_le_div hp0).mpr hpu).trans htU
  simp only [dir, one_mul, mch, slab, dy]
  by_cases hf : (H:ℝ) ≤ |t|^D
  · have hmH : |(m:ℝ)| ≤ (H:ℝ)^D := by
      have h : |m| ≤ ((R*H:ℕ):ℤ) := abs_le.mpr (mem_Icc.mp hm)
      exact_mod_cast h.trans (Int.ofNat_le.mpr hR)
    have htH : |t| ≤ (H:ℝ)^D := by
      rw [htval]
      exact (div_le_self (abs_nonneg _) hp1).trans hmH
    refine (v H (2*H) q b le_rfl (by omega) le_rfl hq hqH t hf htH).trans ?_
    have huc : (U:ℝ) ≤ (H:ℝ)^c := by
      calc
        _ = (U:ℝ)^(1:ℝ) := (rpow_one _).symm
        _ ≤ (U:ℝ)^((n:ℝ)*c) := rpow_le_rpow_of_exponent_le hu1 ((div_le_iff₀ hc).mp hn)
        _ = ((U:ℝ)^n)^c := rpow_natCast_mul hu0.le _ _
        _ ≤ _ := rpow_le_rpow (by positivity) ((pow_le_pow_right₀ hu1 (by omega)).trans hU) hc.le
    rw [rpow_sub (Nat.cast_pos.mpr hH), rpow_one]
    exact div_le_div₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp1)) hu0 huc
  · have ht0 := zero_lt_one.trans_le ht
    have hqH' : q ≤ H := by
      exact_mod_cast (le_self_pow₀ (Nat.one_le_cast.mpr hq : 1 ≤ (q:ℝ))
        (by omega : 4*D ≠ 0)).trans hqH
    have hsmall : 16 * |t| / H * (q:ℝ) ≤ 1/2 := by
      have ht2 := (pow_le_pow_right₀ ht hD).trans (not_le.mp hf).le
      have hq2 : (32 * (q:ℝ))^2 ≤ H := by
        calc
          _ ≤ (P*P)^2 := by gcongr; linarith
          _ = P^4 := by ring
          _ ≤ _ := (pow_le_pow_right₀ hp1 (by omega)).trans hPH
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [sq_nonneg (|t| - 32 * (q:ℝ)), hq2, ht2]
    have lc := Vdc.log_control (m := 0) (A := H) (B := 2*H) (C := 16)
      hH le_rfl le_rfl ht0 (by norm_num) (by norm_num)
    calc
      _ = ‖∑ i ∈ Ico H (2*H) with i % q = b % q, e (|t| * log i)‖ := by
        change ‖∑ i ∈ Ico H (2*H) with i % q = b % q, e (t * log i)‖ = _
        rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h]
        · simp only [abs_of_nonpos h, neg_mul, e_neg, ← map_sum, Complex.norm_conj]
      _ ≤ 10 * 16 * H / |t| := by
        rw [sum_filter]
        exact lc.first hH (by omega) ht0 (by norm_num) hq hqH' b hsmall
      _ ≤ 10 * 16 * H / ((U:ℝ) / P) := div_le_div_of_nonneg_left (by positivity) (by positivity) htU
      _ = H * 160 * P / U := by rw [div_div_eq_mul_div]; ring
      _ ≤ _ := by rw [mul_assoc, sq]; gcongr; linarith

/-- The `BoxOK` inequalities in field order, with loss `P²` in the final bound. -/
theorem box_scales (d : ℕ) (hd : 2 ≤ d) : ∀ᶠ k : ℕ in atTop,
    let X : ℕ := 2^(k^200)
    let P : ℝ := 2^(k^4)
    let s : ℕ := k^190
    let U : ℕ := 2^(k^197)
    ∀ R H J q : ℕ, 1 ≤ R → 2 ≤ H → 1 ≤ q → (q:ℝ) ≤ P →
      2^(k^11) ≤ J → J ≤ 2^(k^13) → X ≤ H^d → R*J*H ≤ X^5 →
      1000 ≤ P ∧ 1 ≤ J ∧ 1 ≤ R ∧ 2 ≤ H ∧ 1 ≤ q ∧ (q:ℝ) ≤ P ∧
      4*log ((8*R*J*H:ℕ):ℝ) ≤ P ∧ 1 ≤ s ∧ (s:ℝ) ≤ P ∧ R*H ≤ J^s ∧
      4*log (((2*J)^s:ℕ):ℝ) ≤ P ∧ P^(400*s) ≤ (U:ℝ) ∧ U^5 ≤ H ∧
      ∀ b : ℕ, ∀ m ∈ modes (R*H), (U:ℤ) < |m| →
        ‖dir P (slab H q b) (fun _ => 1) m‖ ≤ (H:ℝ) * P^2 / U := by
  have hd0 : 0 < d := by omega
  obtain ⟨N, hN⟩ := box_modes (10*d) (by omega)
  obtain ⟨B, hB⟩ := eventually_atTop.1 hN
  filter_upwards [box_poly 204, box_u_pow d 5 hd0, box_u_pow d N hd0,
    eventually_ge_atTop (B^d), eventually_ge_atTop 1000] with k hP h5 hN hb hk
  intro X P s U R H J q hr hh hq hq' hj₀ hj' hx hrjh
  have hk0 : 0 < k := by omega
  have hj : 1 ≤ J := (show 0 < 2^(k^11) by positivity).trans_le hj₀
  have hs : 1 ≤ s := Nat.pow_pos hk0
  have hp : 1000 ≤ P := by
    dsimp only [P]
    exact_mod_cast (hk.trans (Nat.le_pow (by decide : 0 < 204))).trans hP
  have hu : P^(400*s) ≤ (U:ℝ) := by
    dsimp only [P, s, U]
    push_cast
    rw [← pow_mul, mul_left_comm, ← pow_add, show 197 = 3+194 by rfl, pow_add k 3 194]
    exact pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ ((show 400 ≤ k by omega).trans (Nat.le_pow (by decide : 0 < 3))))
  have hrh : R*H ≤ X^5 :=
    (Nat.mul_le_mul_right H (Nat.le_mul_of_pos_right R hj)).trans hrjh
  refine ⟨hp, hj, hr, hh, hq, hq', ?_, hs, ?_, ?_, ?_, hu, h5 H hx, ?_⟩
  · apply box_log hk hP (by positivity)
    calc
      _ = 2^3 * (R*J*H) := by ring
      _ ≤ 2^3 * X^5 := Nat.mul_le_mul_left _ hrjh
      _ = 2^(3+k^200*5) := by rw [pow_add, pow_mul]
      _ ≤ _ := by
        have := Nat.pow_le_pow_right hk0 (by decide : 200 ≤ 203)
        have : 0 < k^203 := by positivity
        exact Nat.pow_le_pow_right (by decide) (by omega)
  · dsimp only [s, P]
    exact_mod_cast (Nat.pow_le_pow_right hk0 (by decide : 190 ≤ 204)).trans hP
  · refine hrh.trans (le_trans ?_ (Nat.pow_le_pow_left hj₀ s))
    dsimp only [X, s]
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left _ (show 5 ≤ k by omega)).trans_eq (pow_succ k 200).symm)
  · apply box_log hk hP (by positivity)
    calc
      _ ≤ (2*2^(k^13))^s := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hj') _
      _ = 2^((1+k^13)*k^190) := by rw [pow_mul, pow_add, pow_one]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        rw [show 203 = 13+190 by rfl, pow_add, ← mul_assoc]
        have : 0 < k^13 := by positivity
        exact Nat.mul_le_mul_right _ (by omega)
  · have hBH : B ≤ H := by
      apply (Nat.pow_le_pow_iff_left hd0.ne').mp
      exact (hb.trans (Nat.le_pow (by decide : 0 < 200))).trans (Nat.lt_two_pow_self.le.trans hx)
    have hpu : P ≤ U :=
      (le_self_pow₀ (by linarith : 1 ≤ P) (by positivity : 400*s ≠ 0)).trans hu
    apply hB H hBH P R q U hp hq hq' hpu (hN H hx)
    refine hrh.trans ((Nat.pow_le_pow_left hx 5).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)

end E821
