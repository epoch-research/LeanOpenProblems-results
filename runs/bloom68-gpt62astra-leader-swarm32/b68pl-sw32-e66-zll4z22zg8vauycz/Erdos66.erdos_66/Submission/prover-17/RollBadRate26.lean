import Submission.RollBadPeriod26

/-! Scalar dyadic (width,round) bound on the fractional bad-period density. -/
namespace Erdos66.Roll.BadMean26
open Finset
open scoped Classical

/-- Convenient width-only coefficient. The round clock absorbs it before residual
candidates are submitted to the rare-stretch test. -/
noncomputable def widthCap (d : ℕ) : ℝ := 16 * 22 * (d+2:ℝ) * ((2:ℝ)^(d+2) * 4^(d+2))

/-- A local hue table of digit depth at most `2^(j + j/2 + 2)` has this bad-index cap. -/
def roundBad (j : ℕ) : ℕ := 4 * Nat.sqrt (2^(j+j/2+2)) + 3

lemma roundBad_fraction {j k : ℕ} (hk : 2^j ≤ 2*k) :
    (roundBad j : ℝ)/k ≤ 22 * Real.exp (-(j:ℝ)/16) := by
  have hk' : (2:ℝ)^j ≤ 2*(k:ℝ) := by exact_mod_cast hk
  have hkn : 0 < k := by have : 0 < 2^j := pow_pos (by decide) _; omega
  have hkn' : 0 < (k:ℝ) := by exact_mod_cast hkn
  have hminus : ((j/2:ℕ):ℝ) ≤ (j:ℝ)/2 := by
    apply (le_div_iff₀ (by norm_num)).mpr; exact_mod_cast (Nat.div_mul_le_self j 2)
  have he : ((j+j/2+2:ℕ):ℝ)/2 ≤ 3*(j:ℝ)/4+1 := by push_cast; linarith
  have hs : (Nat.sqrt (2^(j+j/2+2)):ℝ) ≤ 2*(2:ℝ)^(3*(j:ℝ)/4) := calc
    _ ≤ Real.sqrt ((2^(j+j/2+2):ℕ):ℝ) := Real.nat_sqrt_le_real_sqrt
    _ = (2:ℝ)^(((j+j/2+2:ℕ):ℝ)/2) := by
      rw [Real.sqrt_eq_rpow, Nat.cast_pow, Nat.cast_ofNat, ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)] <;> norm_num [div_eq_mul_inv]
    _ ≤ (2:ℝ)^(3*(j:ℝ)/4+1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ = _ := by rw [Real.rpow_add (by norm_num),Real.rpow_one, mul_comm]
  have h1 : 1 ≤ (2:ℝ)^(3*(j:ℝ)/4) := Real.one_le_rpow (by norm_num) (by positivity)
  have hB : (roundBad j:ℝ) ≤ 11*(2:ℝ)^(3*(j:ℝ)/4) := by
    simp only [roundBad,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; linarith
  have hratio : (2:ℝ)^(3*(j:ℝ)/4) / (2:ℝ)^j ≤ Real.exp (-(j:ℝ)/16) := by
    rw [←Real.rpow_natCast 2 j,←Real.rpow_sub (by norm_num),Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have hlog : (1:ℝ)/4 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α:=ℝ) j)]
  calc
    _ ≤ 11*(2:ℝ)^(3*(j:ℝ)/4) / k := div_le_div_of_nonneg_right hB hkn'.le
    _ ≤ 22*((2:ℝ)^(3*(j:ℝ)/4) / (2:ℝ)^j) := by
      rw [mul_div_assoc', div_le_div_iff₀ hkn' (pow_pos (by norm_num) _)]
      nlinarith [mul_le_mul_of_nonneg_right hk' (show 0≤(2:ℝ)^(3*(j:ℝ)/4) by positivity)]
    _ ≤ _ := by gcongr

private lemma bufCap (M : Model) (u d : ℕ) :
    (∏ c ∈ Ico u (u+d), (1+1/(M.b c:ℝ))^2) ≤ (4:ℝ)^d := by
  have hcard := Nat.card_Ico u (u+d)
  rw [Nat.add_sub_cancel_left] at hcard
  conv_rhs => rw [←hcard,←prod_const]
  apply prod_le_prod (fun i _ => sq_nonneg _); intro i _
  have hb : (1:ℝ) ≤ M.b i := by exact_mod_cast M.b_pos i
  have hd : 1/(M.b i:ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  nlinarith [sq_nonneg (1/(M.b i:ℝ)),mul_nonneg (show 0≤1+1/(M.b i:ℝ) by positivity) (by linarith : 0 ≤ 1-1/(M.b i:ℝ))]

/-- Uniform normalized bad count with the only growing loss depending on width.
It suffices that the combined wall and the common wall have at most `w+2` factors,
and the first label capacity is at least half the current round's. -/
theorem badCycle_exp {M : Model} {u d n t s K j w : ℕ} (hK : 0 < K)
    (hut : u ≤ M.left t) (htu : t ≤ u+d) (hkt : M.k t ∣ M.U u)
    (hus : u ≤ M.left s) (hsu : s ≤ u+d) (hks : M.k s ∣ M.U u)
    (h1 : K ∣ M.k t) (h2 : K ∣ M.k s) (h₁ : M.k t ≤ 2*K) (h₂ : M.k s ≤ 2*K)
    (hc : CollisionBound M t s (roundBad j)) (ho : SlopeOK M t s)
    (hd : d ≤ w+2) (hj : 2^j ≤ 2*M.k t) :
    (badCycle M (M.U (u+d)) n t s:ℝ) * M.den t * M.den s / M.U (u+d) ≤
      widthCap w * Real.exp (-(j:ℝ)/16) := by
  have h := badCycle_density M (n:=n) hK hut htu hkt hus hsu hks h1 h2 h₁ h₂ hc ho
  let D := (M.wall t ∩ M.wall s).card
  have hD : D ≤ w+2 := calc
    _ ≤ (Ico u (u+d)).card := card_le_card (inter_subset_left.trans (Ico_subset_Ico hut htu))
    _ ≤ _ := by simpa using hd
  have hf : (badFactor M t s (roundBad j):ℝ)/M.k t =
    16*(D:ℝ)*((2:ℝ)^D)*((roundBad j:ℝ)/M.k t) := by
    simp [badFactor,D]; ring
  rw [hf] at h
  calc
    _ ≤ _ := h
    _ ≤ 16*((w:ℝ)+2)*(2:ℝ)^(w+2)*(22*Real.exp (-(j:ℝ)/16))*(4:ℝ)^(w+2) := by
      gcongr
      all_goals first | exact_mod_cast hD | exact roundBad_fraction hj | exact (bufCap M u d).trans (pow_le_pow_right₀ (by norm_num) hd) | norm_num
    _ = _ := by unfold widthCap; ring

end Erdos66.Roll.BadMean26
#print axioms Erdos66.Roll.BadMean26.badCycle_exp
