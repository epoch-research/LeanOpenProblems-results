import Submission.QuadRowTop773
import Submission.QuadRowGeometry773

/-! # Simultaneous approximation on a single prime-pair row

A large normalized mean on the original rectangle gives rational approximations for
its three quadratic coefficients. Translating the original box by their common denominator
also reads the two linear coefficients, on the same row and at that denominator.
-/

namespace Erdos773.QuadRow
open SplitPhase

/-- An integer numerator at the specified denominator, with the stated residual in turns. -/
abbrev Near (q : ℕ) (θ e : ℝ) : Prop := ∃ z : ℤ, |(q:ℝ)*θ - z| ≤ e

private theorem div_pow_loss {U C ρ : ℝ} (hC : 0 ≤ C) (h : 1/ρ ≤ U) (hρ : 0 < ρ) (k : ℕ) :
    C/ρ^k ≤ C*U^k := by
  have e : C/ρ^k = C*(1/ρ)^k := by simp [div_eq_mul_inv]
  rw [e]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h k) hC

private theorem common_near {q s : ℕ} {z : ℤ} {θ U v : ℝ} (hu : 1 ≤ U) (hv : 0 < v)
    (hs : (s:ℝ) ≤ U^7) (h : |(q:ℝ)*θ-z| *v^2 ≤ U^8) : Near (q*s) θ (U^17/v^2) := by
  refine ⟨(s:ℤ)*z, (le_div_iff₀ (sq_pos_of_pos hv)).mpr ?_⟩
  push_cast
  rw [show (q:ℝ)*s*θ-(s:ℝ)*z = s*(q*θ-z) by ring, abs_mul, Nat.abs_cast, mul_assoc]
  calc
    _ ≤ U^7*U^8 := mul_le_mul hs h (by positivity) (pow_nonneg (zero_le_one.trans hu) _)
    _ = U^15 := by ring
    _ ≤ _ := pow_le_pow_right₀ hu (by decide)

private theorem linear_loss {q r w L U ρ : ℝ} (hU : (2:ℝ)^22 ≤ U) (hp : 0 < ρ)
    (hB : 1/ρ ≤ U) (hL : 0 < L) (hlo : L ≤ 3*r) (hr : r ≤ 2*L) (hw : w ≤ 2*L)
    (hqB : q ≤ U^7) (hqL : q ≤ L) :
    (2*q/(2*r+1) + 2*Real.pi*((U^17/L^2)*(2*r+q)+(U^17/L^2)*w))/ρ ≤ U^21/L := by
  have hu : 1 ≤ U := (by norm_num : (1:ℝ) ≤ 2^22).trans hU
  have hu' := zero_le_one.trans hu
  have hqB' := hqB.trans (pow_le_pow_right₀ hu (by decide : 7 ≤ 17))
  have hbound : 2*q/(2*r+1) ≤ 6*U^17/L := by
    apply (div_le_div_iff₀ (by linarith only [hlo,hL]) hL).mpr
    have hscale := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 2*U^17 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hqB' hL.le, hscale,
      mul_nonneg (show 0 ≤ r by linarith only [hlo,hL]) (pow_nonneg hu' 17), pow_nonneg hu' 17]
  have hphase : (U^17/L^2)*(2*r+q)+(U^17/L^2)*w ≤ (U^17/L^2)*(7*L) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith only [hr, hw, hqL]) (by positivity)
  have hsum : 2*q/(2*r+1) + 2*Real.pi*((U^17/L^2)*(2*r+q)+(U^17/L^2)*w) ≤ 62*U^17/L := by
    apply (add_le_add hbound ((mul_le_mul_of_nonneg_left hphase (by positivity : 0 ≤ 2*Real.pi)).trans
      (mul_le_mul_of_nonneg_right (show (2:ℝ)*Real.pi ≤ 8 by linarith only [Real.pi_lt_four]) (by positivity)))).trans_eq
    field_simp; ring
  calc
    _ ≤ (62*U^17/L)/ρ := div_le_div_of_nonneg_right hsum hp.le
    _ = (62*U^17/L)*(1/ρ) := by ring
    _ ≤ (62*U^17/L)*U := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (62*U^18)/L := by ring
    _ ≤ (U*U^18)/L := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((by norm_num : (62:ℝ) ≤ 2^22).trans hU) (by positivity)) hL.le
    _ = U^19/L := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_right₀ hu (by decide)) hL.le

/-- A simultaneous inverse for a dense quadratic row on the actual, possibly unequal,
two box radii. -/
theorem inverse {R V : ℕ} {t w x y z k U ρ : ℝ} (hU : (2:ℝ)^22 ≤ U)
    (hp : 0 < ρ) (h1 : ρ ≤ 1) (hB : 1/ρ ≤ U) (hV : U^100 ≤ (V:ℝ))
    (hlo : (V:ℝ) ≤ 3*(R:ℝ)) (hhi : (R:ℝ) ≤ 2*(V:ℝ))
    (hbig : ρ ≤ ‖QuadShift.avg R V t w x y z k‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ U^7 ∧ Near q t (U^17/(V:ℝ)^2) ∧
      Near q w (U^17/(V:ℝ)^2) ∧ Near q x (U^17/(V:ℝ)^2) ∧
      Near q y (U^21/(V:ℝ)) ∧ Near q z (U^21/(V:ℝ)) := by
  have hu : 1 ≤ U := (by norm_num : (1:ℝ) ≤ 2^22).trans hU
  have hu' := zero_lt_one.trans_le hu
  have hVL : 0 < (V:ℝ) := (pow_pos hu' 100).trans_le hV
  have hsca : 3*(51200/ρ^6) ≤ (V:ℝ) := calc
    _ ≤ 3*(51200*U^6) := mul_le_mul_of_nonneg_left (div_pow_loss (by norm_num) hB hp 6) (by norm_num)
    _ = 153600*U^6 := by ring
    _ ≤ U*U^6 := mul_le_mul_of_nonneg_right ((by norm_num : (153600:ℝ) ≤ 2^22).trans hU) (by positivity)
    _ = U^7 := by ring
    _ ≤ _ := (pow_le_pow_right₀ hu (by decide : 7 ≤ 100)).trans hV
  obtain ⟨⟨a,ha,hac,za,haz⟩, ⟨b,hb,hbc,zb,hbz⟩, e,he,hec,ze,hez⟩ :=
    top hp h1 (by linarith only [hsca,hlo]) (by linarith only [hsca, show 0 ≤ 51200/ρ^6 by positivity]) hbig
  have ha' := hac.trans (div_pow_loss (by norm_num) hB hp 2)
  have hb' := hbc.trans (div_pow_loss (by norm_num) hB hp 2)
  have he' := hec.trans (div_pow_loss (by norm_num) hB hp 2)
  let q := a*b*e
  have hqpos : 0 < q := mul_pos (mul_pos ha hb) he
  have hq : (q:ℝ) ≤ U^7 := calc
    _ = (a:ℝ)*b*e := by simp [q]
    _ ≤ (64*U^2)*(64*U^2)*(8*U^2) :=
      mul_le_mul (mul_le_mul ha' hb' (by positivity) (by positivity)) he' (by positivity) (by positivity)
    _ = 32768*U^6 := by ring
    _ ≤ U*U^6 := mul_le_mul_of_nonneg_right ((by norm_num : (32768:ℝ) ≤ 2^22).trans hU) (by positivity)
    _ = _ := by ring
  have hwidth1 : (V:ℝ)^2 ≤ 9*(R:ℝ)^2 := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg V) hlo 2
    linarith only [hsq]
  have hwidth3 : (V:ℝ)^2 ≤ 3*((R:ℝ)*V) := by
    linarith only [mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg V)]
  have pure_budget : 9*(131072/ρ^7) ≤ U^8 := calc
    _ ≤ 9*(131072*U^7) := mul_le_mul_of_nonneg_left (div_pow_loss (by norm_num) hB hp 7) (by norm_num)
    _ = 1179648*U^7 := by ring
    _ ≤ U*U^7 := mul_le_mul_of_nonneg_right ((by norm_num : (1179648:ℝ) ≤ 2^22).trans hU) (by positivity)
    _ = _ := by ring
  have hz1 : |(a:ℝ)*t-za| *(V:ℝ)^2 ≤ U^8 := by
    linarith only [pure_budget, haz, mul_le_mul_of_nonneg_left hwidth1 (abs_nonneg ((a:ℝ)*t-za))]
  have hz2 : |(b:ℝ)*w-zb| *(V:ℝ)^2 ≤ U^8 := by
    linarith only [pure_budget, hbz, show 0 ≤ 131072/ρ^7 by positivity]
  have hz3 : |(e:ℝ)*x-ze| *(V:ℝ)^2 ≤ U^8 := by
    have hmix := calc
      3*(256/ρ^6) ≤ 3*(256*U^6) := mul_le_mul_of_nonneg_left (div_pow_loss (by norm_num) hB hp 6) (by norm_num)
      _ = 768*U^6 := by ring
      _ ≤ U*U^6 := mul_le_mul_of_nonneg_right ((by norm_num : (768:ℝ) ≤ 2^22).trans hU) (by positivity)
      _ = U^7 := by ring
      _ ≤ U^8 := pow_le_pow_right₀ hu (by decide)
    linarith only [hmix, hez, mul_le_mul_of_nonneg_left hwidth3 (abs_nonneg ((e:ℝ)*x-ze))]
  have small (f g : ℕ) (hf : 0 < f) (heq : q = f*g) : (g:ℝ) ≤ U^7 := by
    apply le_trans _ hq
    exact_mod_cast (heq.symm ▸ Nat.le_mul_of_pos_left g hf : g ≤ q)
  have ht : Near q t (U^17/(V:ℝ)^2) := by
    have eqn : q = a*(b*e) := by dsimp [q]; ring
    exact eqn ▸ common_near hu hVL (small a (b*e) ha eqn) hz1
  have hw : Near q w (U^17/(V:ℝ)^2) := by
    have eqn : q = b*(a*e) := by dsimp [q]; ring
    exact eqn ▸ common_near hu hVL (small b (a*e) hb eqn) hz2
  have hx : Near q x (U^17/(V:ℝ)^2) := by
    have eqn : q = e*(a*b) := by dsimp [q]; ring
    exact eqn ▸ common_near hu hVL (small e (a*b) he eqn) hz3
  obtain ⟨it, hit⟩ := ht
  obtain ⟨iw, hiw⟩ := hw
  obtain ⟨ix, hix⟩ := hx
  have hqL := hq.trans ((pow_le_pow_right₀ hu (by decide : 7 ≤ 100)).trans hV)
  have hδA := QuadShift.detect_A hqpos hp hbig hit hix
  have hδE := QuadShift.detect_E hqpos hp hbig hiw hix
  refine ⟨q, hqpos, hq, ⟨it,hit⟩, ⟨iw,hiw⟩, ⟨ix,hix⟩, ⟨_, hδA.trans ?_⟩, ⟨_, hδE.trans ?_⟩⟩
  · exact linear_loss hU hp hB hVL hlo hhi (by linarith only [hVL]) hq hqL
  · exact linear_loss hU hp hB hVL (by linarith only [hVL]) (by linarith only [hVL]) hhi hq hqL

set_option exponentiation.threshold 2048 in
/-- The inverse on the literal included-endpoint row of the original moving prime-pool mean.
The denominator and all five residuals may be used without any selection of other rows. -/
theorem row_inverse {M m n : ℕ} {c d : Coeff} {U ρ : ℝ} (hU : (2:ℝ)^22 ≤ U)
    (hp : 0 < ρ) (h1 : ρ ≤ 1) (hB : 1/ρ ≤ U) (hM : U^100 ≤ (M:ℝ))
    (hm : M ≤ m) (hm' : m ≤ 2*M) (hn : M ≤ n) (hn' : n ≤ 2*M)
    (hbig : ρ ≤ ‖row (2*M*M^1000/(m*n)) (M^999) m n c d‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ U^7 ∧ Near q (T m n c d) (U^17/((M^999:ℕ):ℝ)^2) ∧
      Near q (W m n c d) (U^17/((M^999:ℕ):ℝ)^2) ∧ Near q (X m n c d) (U^17/((M^999:ℕ):ℝ)^2) ∧
      Near q (Y m n c d) (U^21/((M^999:ℕ):ℝ)) ∧ Near q (Z m n c d) (U^21/((M^999:ℕ):ℝ)) := by
  have hu : 1 ≤ U := (by norm_num : (1:ℝ) ≤ 2^22).trans hU
  have hm3 : 3 ≤ M := by
    exact_mod_cast ((by norm_num : (3:ℝ) ≤ 2^22).trans (hU.trans ((le_self_pow₀ hu (by decide : 100 ≠ 0)).trans hM)))
  have hL : M ≤ M^999 := Nat.le_self_pow (by decide) _
  obtain ⟨hlo,hhi⟩ := radius_bounds (show 0 < M by omega) (hm3.trans hL) hm hm' hn hn'
  have heqn := pow_succ' M 999
  change M^1000 = M*M^999 at heqn
  rw [← heqn] at hlo hhi
  rw [row_eq_avg] at hbig
  exact inverse hU hp h1 hB (hM.trans (by exact_mod_cast hL)) (by exact_mod_cast hlo) (by exact_mod_cast hhi) hbig

end Erdos773.QuadRow
