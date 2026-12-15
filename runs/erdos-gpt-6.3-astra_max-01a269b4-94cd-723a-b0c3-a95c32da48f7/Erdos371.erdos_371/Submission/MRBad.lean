import Submission.LadderSetup

/-!
# Controlling the bad frequencies on the next rung

On the initial short range no amplification is needed. On a bad set, a large
bin polynomial pays for its own amplification and leaves a gain for the next
rung, even after summing over all the bins.
-/

noncomputable section
namespace ET
open Finset Real

namespace MB

lemma dyad_bounds {M : ℝ} (hM : 1 ≤ M) :
    ∀ n ∈ dyad M, M ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*M := by
  intro n hn
  obtain ⟨hl, hu⟩ := (mem_dyad (zero_le_one.trans hM)).mp hn
  exact ⟨hl.le, hu⟩

open MR

/-- A single bin pays for amplification on all the frequencies it witnesses. -/
lemma one_bin {D c N L Y M : ℝ} (ha : AmpBound D) (hL : 2 ≤ L) (hg : Gains c L)
    (hY : exp (L^3) ≤ Y) (hY' : Y ≤ exp (L^12)) (hM : 1 ≤ M) (hMY : N = M*Y)
    {s : Finset ℕ} (hs : ∀ n ∈ s, M ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*M)
    {g : ℕ → ℂ} (hg' : ∀ n, ‖g n‖ ≤ 1) (b : Bin L)
    {U : Finset ℤ} (hU : U ⊆ freqs N) (hb : ∀ t ∈ U, cut c L b.P < ‖b.poly t‖) :
    (cut c (L^4) Y)^2 * (∑ t ∈ U, ‖scaled M s g t‖^2) * L^400 ≤ D := by
  obtain ⟨k, hk, hPk, hgain⟩ := hg.2 b.P Y b.lower b.upper hY hY'
  have hM₀ := zero_le_one.trans hM
  have hN₀ : 0 ≤ N := hMY.ge.trans' (mul_nonneg hM₀ ((exp_pos _).le.trans hY))
  have hT := hMY.le.trans (mul_le_mul_of_nonneg_left hPk hM₀)
  have hamp := ha hL b k hk M N hM hN₀ hT s hs g hg'
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (4+2*(k:ℝ))^(2*k))
  calc
    _ = (cut c (L^4) Y)^2 * (4+2*(k:ℝ))^(2*k) * L^400 *
        (∑ t ∈ U, ‖scaled M s g t‖^2) := by ac_rfl
    _ ≤ (cut c L b.P)^(2*k) * (∑ t ∈ U, ‖scaled M s g t‖^2) :=
      mul_le_mul_of_nonneg_right hgain (by positivity)
    _ ≤ ∑ t ∈ U, ‖(b.poly t)^k * scaled M s g t‖^2 := by
      rw [mul_sum]
      refine sum_le_sum fun t ht ↦ ?_
      rw [norm_mul, norm_pow, mul_pow, ← pow_mul, Nat.mul_comm k 2]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (cut_pos _ _ _).le (hb t ht).le _) (sq_nonneg _)
    _ ≤ ∑ t ∈ freqs N, ‖(b.poly t)^k * scaled M s g t‖^2 :=
      sum_le_sum_of_subset_of_nonneg hU fun _ _ _ ↦ sq_nonneg _
    _ ≤ _ := hamp

/-- Sum the estimates for the bad bins. The gain `L^400` absorbs both the
number of bins and the factor at the next rung. -/
lemma bad_sum {D c N L Y M : ℝ} (hD : 0 < D) (ha : AmpBound D) (hL : 2 ≤ L)
    (hg : Gains c L) {S : Finset ℤ} (hS : S ⊆ freqs N)
    {m : ℕ} (b : Fin m → Bin L) (hm : (m:ℝ) ≤ L^30) (hbad : ∀ t ∈ S, Bad c b t)
    (hY : exp (L^3) ≤ Y) (hY' : Y ≤ exp (L^12)) (hM : 1 ≤ M) (hMY : N = M*Y)
    {s : Finset ℕ} (hs : ∀ n ∈ s, M ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*M)
    {g : ℕ → ℂ} (hg' : ∀ n, ‖g n‖ ≤ 1) :
    (cut c (L^4) Y)^2 * (∑ t ∈ S, ‖scaled M s g t‖^2) * (L^4)^90 ≤ D := by
  let U (i : Fin m) := S.filter fun t ↦ cut c L (b i).P < ‖(b i).poly t‖
  have hcov : (∑ t ∈ S, ‖scaled M s g t‖^2) ≤
      ∑ i : Fin m, ∑ t ∈ U i, ‖scaled M s g t‖^2 := by
    simp only [U, sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun t ht ↦ ?_
    obtain ⟨i, hi⟩ := hbad t ht
    refine le_trans ?_ (single_le_sum ?_ (mem_univ i))
    · rw [if_pos hi]
    · intro j _; split <;> positivity
  have hL₁ : 1 ≤ L := by linarith
  have hp : (L^4)^90 * L^30 ≤ L^400 := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hL₁ (by decide)
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < L^30)
  rw [mul_assoc _ _ (L^30)]
  calc
    _ ≤ (cut c (L^4) Y)^2 * (∑ i : Fin m, ∑ t ∈ U i, ‖scaled M s g t‖^2) * L^400 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hcov (sq_nonneg _)) hp (by positivity) (by positivity)
    _ ≤ ∑ _i : Fin m, D := by
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun i _ ↦ ?_
      exact one_bin ha hL hg hY hY' hM hMY hs hg' (b i)
        ((filter_subset _ _).trans hS) (fun _ ht ↦ (mem_filter.mp ht).2)
    _ = (m:ℝ)*D := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ D * L^30 := by rw [mul_comm D]; exact mul_le_mul_of_nonneg_right hm hD.le

end MB

namespace MR

theorem first_cheap {D c N L : ℝ} (hD : 0 < D) (ha : AmpBound D) (hL : 2 ≤ L)
    (hN : exp (L^3) ≤ N) (hg : Gains c L) : Cheap D c N L (freqs (N / exp (L^2))) := by
  intro Y hY hY' g hg'
  have hL₁ : 1 ≤ L := by linarith
  have hN₀ := (exp_pos _).trans_le hN
  have hY₀ := (exp_pos _).trans_le hY
  have hYN : Y ≤ N := hY'.trans ((exp_le_exp.mpr
    (pow_le_pow_right₀ hL₁ (by decide : 2 ≤ 3))).trans hN)
  have hM : 1 ≤ N/Y := (one_le_div hY₀).mpr hYN
  let b : Bin L := ⟨Y, ∅, hY, hY', by simp, by simp⟩
  have hT : N / exp (L^2) ≤ N/Y * b.P^0 := by
    rw [pow_zero, mul_one]
    exact div_le_div_of_nonneg_left hN₀.le hY₀ hY'
  have h := ha hL b 0 (by rw [Nat.cast_zero]; positivity) (N/Y) (N / exp (L^2)) hM
    (by positivity) hT (dyad (N/Y)) (MB.dyad_bounds hM) g hg'
  simp only [mul_zero, pow_zero, one_mul, mul_one] at h
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (hg.1 Y hY) hD.le).trans_eq (one_mul _))

theorem carry_or_stop {D c N L : ℝ} (hD : 0 < D) (ha : AmpBound D) (hc : 0 < c) (hL : 2 ≤ L)
    (hN : exp (L^3) ≤ N) (hg : Gains c L) {S : Finset ℤ} (hS : S ⊆ freqs N)
    {m : ℕ} (b : Fin m → Bin L) (hm : (m:ℝ) ≤ L^30) (hbad : ∀ t ∈ S, Bad c b t) :
    (exp (L^12) ≤ N → Cheap D c N (L^4) S) ∧
    (N ≤ exp (L^12) → (∑ _t ∈ S, (N^(-c))^2) ≤ D / log L) := by
  have hL₁ : 1 ≤ L := by linarith
  constructor
  · intro hcarry Y hY hY' g hg'
    have hy : exp (L^3) ≤ Y :=
      (exp_le_exp.mpr (pow_le_pow_right₀ hL₁ (by decide : 3 ≤ 4))).trans hY
    have hy' : Y ≤ exp (L^12) := by
      rw [← pow_mul] at hY'
      exact hY'.trans (exp_le_exp.mpr (pow_le_pow_right₀ hL₁ (by decide)))
    have hy₀ := (exp_pos _).trans_le hy
    have hM := (one_le_div hy₀).mpr (hy'.trans hcarry)
    exact MB.bad_sum hD ha hL hg hS b hm hbad hy hy' hM
      (div_mul_cancel₀ N hy₀.ne').symm (MB.dyad_bounds hM) hg'
  · intro hstop
    have h := MB.bad_sum hD ha hL hg hS b hm hbad hN hstop
      (M := 1) le_rfl (one_mul _).symm (s := {1}) (by norm_num)
      (g := fun _ ↦ 1) (by simp)
    have hN₁ : 1 ≤ N := (one_le_exp (by positivity)).trans hN
    have hcut : N^(-c) ≤ cut c (L^4) N := by
      rw [rpow_def_of_pos (zero_lt_one.trans_le hN₁), cut, exp_le_exp, mul_comm (log N)]
      refine mul_le_mul_of_nonneg_right ?_ (log_nonneg hN₁)
      linarith only [hc, show 0 ≤ 1/√(L^4) by positivity]
    have hlog : 0 < log L := log_pos (by linarith)
    have hlog' : log L ≤ (L^4)^90 := by
      rw [← pow_mul]
      exact (log_le_self (zero_le_one.trans hL₁)).trans (le_self_pow₀ hL₁ (by decide))
    refine (le_div_iff₀ hlog).mpr (le_trans ?_ h)
    refine mul_le_mul ?_ hlog' hlog.le (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun t _ ↦ ?_
    simp [scaled, dp]
    exact pow_le_pow_left₀ (by positivity) hcut _

end MR
end ET
