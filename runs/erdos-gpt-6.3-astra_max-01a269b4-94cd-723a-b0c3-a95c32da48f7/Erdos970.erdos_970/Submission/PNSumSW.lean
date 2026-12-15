import Submission.PNSumSharp
import Submission.PNSumTwist

/-! Passage from the twisted von Mangoldt sums to a prime number theorem
in arithmetic progressions of logarithmically bounded modulus. -/

set_option autoImplicit false
noncomputable section
namespace E970.PN
open Real Filter Finset DirichletCharacter
open ArithmeticFunction hiding log id

private def psiAP (x : ℝ) (q a : ℕ) :=
  ∑ n ∈ (seg x).filter (fun n ↦ n ≡ a [MOD q]), vonMangoldt n

private def thetaAP (x : ℝ) (q a : ℕ) :=
  ∑ p ∈ (pr 0 x).filter (fun p ↦ p ≡ a [MOD q]), log p

private lemma theta_psi_bound {x : ℝ} (hx : 1 ≤ x) (q a : ℕ) :
    |thetaAP x q a - psiAP x q a| ≤ 2 * √x * log x := by
  let S := (seg x).filter (fun n ↦ n ≡ a [MOD q])
  have hpr : (pr 0 x).filter (fun n ↦ n ≡ a [MOD q]) = S.filter Nat.Prime := by
    ext n
    simp only [S, Finset.mem_filter, mem_pr, mem_seg, Nat.cast_pos]
    tauto
  have htheta : thetaAP x q a = ∑ n ∈ S with n.Prime, vonMangoldt n := by
    rw [thetaAP, hpr]
    exact Finset.sum_congr rfl fun _ hn ↦ (vonMangoldt_apply_prime (mem_filter.mp hn).2).symm
  have he : psiAP x q a = thetaAP x q a + ∑ n ∈ S with ¬ n.Prime, vonMangoldt n := by
    rw [htheta, Finset.sum_filter_add_sum_filter_not]
    rfl
  rw [abs_sub_comm, he, add_sub_cancel_left, abs_of_nonneg (Finset.sum_nonneg
    fun _ _ ↦ vonMangoldt_nonneg)]
  apply le_trans _ (Chebyshev.psi_sub_theta_le hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) (fun _ _ _ ↦ vonMangoldt_nonneg)

variable {q a : ℕ} [NeZero q]

private lemma orthog_term (ha : q.Coprime a) (n : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, χ (a:ZMod q)⁻¹ * twistSub χ n) =
      (q.totient:ℂ) * ((if n ≡ a [MOD q] then vonMangoldt n else 0 : ℝ):ℂ) - 1 := by
  have hu : IsUnit (a:ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr ha.symm
  have hi : IsUnit (a:ZMod q)⁻¹ := by
    have h := ZMod.inv_mul_of_unit _ hu
    exact ⟨⟨_, _, h, (mul_comm _ _).trans h⟩, rfl⟩
  have hc : (∑ χ : DirichletCharacter ℂ q, χ (a:ZMod q)⁻¹ * (if χ = 1 then 1 else 0)) = 1 := by
    simp [mul_ite, MulChar.one_apply hi]
  simp only [twistSub, mul_sub, Finset.sum_sub_distrib, hc, ← mul_assoc, ← Finset.sum_mul,
    sum_char_inv_mul_char_eq ℂ hu n]
  have he : (a:ZMod q) = n ↔ n ≡ a [MOD q] := eq_comm.trans (ZMod.natCast_eq_natCast_iff _ _ _)
  simp only [he]
  split <;> simp

private lemma orthog_sum (ha : q.Coprime a) (x : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, χ (a:ZMod q)⁻¹ * ∑ n ∈ seg x, twistSub χ n) =
      (((q.totient:ℝ) * psiAP x q a - ⌊x⌋₊ : ℝ):ℂ) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [orthog_term ha]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, psiAP, Finset.sum_filter, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_sum]
  simp [seg, Nat.card_Ioc]

private lemma psiAP_bound (ha : q.Coprime a) {x E : ℝ}
    (hb : ∀ χ : DirichletCharacter ℂ q, ‖∑ n ∈ seg x, twistSub χ n‖ ≤ E) :
    |psiAP x q a - (⌊x⌋₊:ℝ) / q.totient| ≤ E := by
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr q.pos_of_neZero)
  apply le_of_mul_le_mul_left _ ht
  calc
    _ = |(q.totient:ℝ) * psiAP x q a - ⌊x⌋₊| := by
      rw [← mul_div_cancel₀ (⌊x⌋₊:ℝ) ht.ne' |> congrArg (fun t ↦ |(q.totient:ℝ) * psiAP x q a - t|),
        ← mul_sub, abs_mul, abs_of_pos ht]
    _ = ‖∑ χ : DirichletCharacter ℂ q, χ (a:ZMod q)⁻¹ * ∑ n ∈ seg x, twistSub χ n‖ := by
      rw [orthog_sum ha, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, E := by
      refine norm_sum_le_of_le _ fun χ _ ↦ ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hb χ)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        card_eq_totient_of_hasEnoughRootsOfUnity ℂ q, nsmul_eq_mul]

private lemma floor_bound (q : ℕ) [NeZero q] {x : ℝ} (hx : 0 ≤ x) :
    |(⌊x⌋₊:ℝ) / q.totient - x / q.totient| ≤ 1 := by
  have ht : 1 ≤ (q.totient:ℝ) := Nat.one_le_cast.mpr (Nat.totient_pos.mpr q.pos_of_neZero)
  rw [abs_sub_comm, div_sub_div_same, abs_div, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx)),
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact (div_le_self (sub_nonneg.mpr (Nat.floor_le hx)) ht).trans (by
    linarith [Nat.lt_floor_add_one x])

private lemma saving (A : ℕ) : ∀ᶠ x : ℝ in atTop,
    2 * √x * log x + (x / (log x)^(A+1) + 1) ≤ x / (log x)^A := by
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    log_pow_le_x (A+1), log_pow_le_x ((A+2)*2)] with x hx hl h₁ h₂
  have hx' : 0 ≤ x := by linarith
  have hl' : 0 < log x := by linarith
  have hs : √x * log x ≤ x / (log x)^(A+1) := by
    rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_succ']
    rw [pow_mul] at h₂
    exact (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h₂) (Real.sqrt_nonneg x)).trans
      (le_of_eq (Real.mul_self_sqrt hx'))
  have h₃ := (one_le_div (by positivity : 0 < (log x)^(A+1))).mpr h₁
  calc
    _ ≤ 4 * (x / (log x)^(A+1)) := by linarith only [hs,h₃]
    _ ≤ log x * (x / (log x)^(A+1)) := by gcongr
    _ = x / (log x)^A := by rw [pow_succ]; field_simp

/-- Power-log error in progressions of any fixed logarithmic size. -/
theorem sw_of_bounds (hh : RampBound) (hz : ZeroBound) (hr : RegBound) : SW := by
  intro A B
  obtain ⟨k,hk,hb⟩ := sharp hh (A+1) (200*B)
  filter_upwards [hb, saving A, sharpT_atTop.eventually (nice_twistSub hz hr k),
    sharpT_atTop.eventually (eventually_ge_atTop 1), eventually_ge_atTop (1:ℝ)]
    with x hb hs hn ht hx
  intro q a hq hqx ha
  let : NeZero q := ⟨hq.ne'⟩
  have hqk : (q:ℝ) ≤ sharpT x ^ k := by
    rw [← sharpT_pow hx, ← pow_mul] at hqx
    exact hqx.trans (pow_le_pow_right₀ ht hk)
  have hp := psiAP_bound (x:=x) ha
    (fun χ ↦ hb (twistSub χ) (small_twistSub χ) (hn q hqk χ))
  exact (abs_sub_le (thetaAP x q a) (psiAP x q a) _).trans <|
    (add_le_add (theta_psi_bound hx q a) ((abs_sub_le _ ((⌊x⌋₊:ℝ)/q.totient) _).trans <|
      add_le_add hp (floor_bound q (by linarith)))).trans hs

end E970.PN
