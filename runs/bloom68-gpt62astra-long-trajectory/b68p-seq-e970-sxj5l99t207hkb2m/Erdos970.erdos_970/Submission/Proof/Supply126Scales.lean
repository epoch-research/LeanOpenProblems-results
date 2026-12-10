import Submission.Proof.Supply126Dyad
import Submission.Proof.Supply126Names
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Log-power prime banks and uniform dyadic rounding errors -/
namespace Erdos970.Research.Supply126
open Finset Real Filter Brun.Edge
open scoped Topology
noncomputable section

/-- Raw real cuts, and then just the primes in complete `[2^k,2^(k+1))` dyads. -/
def band (L a b : ℝ) := Nat.primesLE ⌊L^b⌋₊ \ Nat.primesLE ⌊L^a⌋₊
def fullBank (L a b : ℝ) := (band L a b).filter fun p =>
  L^a ≤ ((2^p.log2:ℕ):ℝ) ∧ (2:ℝ)*((2^p.log2:ℕ):ℝ) ≤ L^b

theorem mem_band {L a b : ℝ} {p : ℕ} : p ∈ band L a b ↔ p.Prime ∧ L^a < (p:ℝ) ∧ (p:ℝ) ≤ L^b :=
  mem_primesLE_sdiff_floor

theorem band_margin {a b ε : ℝ} (ha : 0<a) (hab : a ≤ b) (hε : 0<ε) :
    ∀ᶠ L : ℝ in atTop, |recip (band L a b) - log (b/a)| ≤ ε := by
  filter_upwards [(tendsto_rpow_atTop ha).eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_ge_atTop (primeReciprocalConst/(a*ε)),eventually_gt_atTop (1:ℝ)] with L h₂ hM hL
  have h := prime_reciprocal_interval_bound h₂ (rpow_le_rpow_of_exponent_le hL.le hab)
  simp only [log_rpow (zero_lt_one.trans hL)] at h
  rw [mul_div_mul_right _ _ (log_pos hL).ne'] at h
  apply h.trans
  apply (div_le_iff₀ (mul_pos ha (log_pos hL))).mpr
  have := (div_le_iff₀ (mul_pos ha hε)).mp hM; linarith only [this]

theorem recip_mono {A B : Finset ℕ} (h : A ⊆ B) : recip A ≤ recip B :=
  sum_le_sum_of_subset_of_nonneg h fun n _ _ => by positivity

/-- A fixed interior log-exponent interval survives both endpoint dyads.
This form supplies explicit slack also when the allowed primes are masked. -/
theorem inner_subset_full {a a' b' b : ℝ} (ha : a<a') (hb : b'<b) :
    ∀ᶠ L : ℝ in atTop, band L a' b' ⊆ fullBank L a b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr ha)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (sub_pos.mpr hb)).eventually_ge_atTop 2,eventually_gt_atTop (1:ℝ)] with L h₁ h₂ hL
  have hL₀ := zero_lt_one.trans hL
  have hl : 2*L^a ≤ L^a' := by
    rw [← sub_add_cancel a' a, rpow_add hL₀]; exact mul_le_mul_of_nonneg_right h₁ (rpow_nonneg hL₀.le _)
  have hu : 2*L^b' ≤ L^b := by
    rw [← sub_add_cancel b b',rpow_add hL₀]; exact mul_le_mul_of_nonneg_right h₂ (rpow_nonneg hL₀.le _)
  intro p hp; obtain ⟨pp,lo,hi⟩ := mem_band.mp hp
  have hbase : (2^p.log2:ℝ) ≤ p := by exact_mod_cast Nat.log2_self_le pp.ne_zero
  have hend : (p:ℝ) < 2*(2^p.log2:ℝ) := by exact_mod_cast (show p < 2*2^p.log2 by simpa [pow_succ,mul_comm] using Nat.lt_log2_self (n:=p))
  have := rpow_nonneg hL₀.le a; have := rpow_nonneg hL₀.le b'
  apply mem_filter.mpr
  refine ⟨mem_band.mpr ⟨pp,by linarith only [lo,hl,‹0 ≤ L^a›],by linarith only [hi,hu,‹0 ≤ L^b'›]⟩,?_⟩
  push_cast; constructor <;> linarith only [hl,lo,hi,hend,hbase,hu]

/-- Full target mass is between 3/5 and .70; arbitrary target masks use
only a lower mass for the mask, never a smaller cofactor exclusion. -/
theorem target_bank {M : ℝ} (hM : 0<M) : ∀ᶠ L : ℝ in atTop,
    3/5 ≤ recip (fullBank L M (2*M)) ∧ recip (fullBank L M (2*M)) ≤ 7/10 ∧
    ∀ p ∈ fullBank L M (2*M), p.Coprime 4 := by
  filter_upwards [band_margin hM (show M ≤ 2*M by linarith) (show (0:ℝ)<1/1000 by norm_num),
    inner_subset_full (show M<101/100*M by linarith) (show 199/100*M<2*M by linarith),
    band_margin (show 0<101/100*M by linarith) (show 101/100*M ≤ 199/100*M by linarith) (show (0:ℝ)<1/100 by norm_num),
    (tendsto_rpow_atTop hM).eventually_ge_atTop 2] with L h hi hs hL
  have hu := (recip_mono (filter_subset _ _ : fullBank L M (2*M) ⊆ _)).trans (sub_le_iff_le_add.mp (abs_le.mp h).2)
  rw [mul_div_cancel_right₀ _ hM.ne'] at hu
  change recip (fullBank L M (2*M)) ≤ _ at hu
  have he : log ((199/100*M)/(101/100*M)) = log 2 - log (202/199) := by
    rw [← log_div (by norm_num) (by norm_num)]; congr 1; field_simp; ring
  rw [he] at hs
  have hl := recip_mono hi
  refine ⟨by linarith only [(abs_le.mp hs).1,hl,log_two_gt_d9,log_le_sub_one_of_pos (by norm_num : 0 < (202/199:ℝ))],
    by linarith only [hu,log_two_lt_d9],?_⟩
  intro p hp; obtain ⟨pp,hp',_⟩ := mem_band.mp (mem_filter.mp hp).1
  have hne : p ≠ 2 := by rintro rfl; norm_num at hp'; linarith
  exact ((Nat.coprime_primes pp Nat.prime_two).mpr hne).pow_right 2

/-- Slots with log-width at least `40r`: enough room for an arbitrary
masked loss of up to `6r` as well as the trimming of endpoint dyads. -/
theorem slot_bank {α B : ℝ} {r : ℕ} (ha : 0<α) (hr : 1 ≤ r) (hB : 40*(r:ℝ) ≤ log B) (hB₀ : 0<B) :
    ∀ᶠ L : ℝ in atTop, 38*(r:ℝ) ≤ recip (fullBank L α (α*B)) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hB₄ : 4 < B := by
    by_contra! h
    have := log_le_log hB₀ h; rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)] at this
    linarith only [this,hB,hr',log_two_lt_d9]
  filter_upwards [inner_subset_full (show α<2*α by linarith) (show α*B/2 < α*B by linarith only [mul_pos ha hB₀]),
    band_margin (show 0<2*α by positivity) (show 2*α ≤ α*B/2 by nlinarith only [mul_le_mul_of_nonneg_left hB₄.le ha.le])
      (show (0:ℝ)<1/10 by norm_num)] with L hi hs
  have he : log ((α*B/2)/(2*α)) = log B - 2*log 2 := by
    rw [show α*B/2/(2*α)=B/(2*2) by field_simp,log_div hB₀.ne' (by norm_num), log_mul (by norm_num) (by norm_num)]; ring
  rw [he] at hs; linarith only [(abs_le.mp hs).1, recip_mono hi, hB,hr',log_two_lt_d9]

/-- Polylogarithmically many rounding errors are harmless *uniformly* in
all cofactor dyads `V ≥ N^η`, even after dividing by the defect pole. -/
theorem eventually_rounding (k : ℝ) {η : ℝ} (hη : 0<η) :
    ∀ᶠ N : ℝ in atTop, ∀ (T S : Finset ℕ) (V : ℕ), N^η ≤ V →
      (T.card:ℝ) ≤ (log N)^k → (S.card:ℝ) ≤ (log N)^k →
      3*(S.card:ℝ)^2 ≤ V ∧ 1+2*(Nat.sqrt (2*V):ℝ)+2*T.card ≤ V/200 := by
  have small (e : ℝ) := (isLittleO_log_rpow_rpow_atTop e hη).bound (by norm_num : (0:ℝ)<1/2000)
  filter_upwards [small k,small (k+k), (tendsto_rpow_atTop hη).eventually_ge_atTop 8000000,
    eventually_gt_atTop (1:ℝ)] with N hk hkk hlarge hN
  intro T S V hV hT hS
  have hN₀ := zero_lt_one.trans hN
  have hL := log_pos hN
  simp only [Real.norm_of_nonneg (rpow_nonneg hL.le _),Real.norm_of_nonneg (rpow_nonneg hN₀.le _)] at hk hkk
  rw [rpow_add hL] at hkk
  have hS₂ := mul_self_le_mul_self (Nat.cast_nonneg (α:=ℝ) S.card) hS
  have hs : (Nat.sqrt (2*V):ℝ)^2 ≤ 2*V := by exact_mod_cast Nat.sqrt_le' (2*V)
  have hv : (8000000:ℝ) ≤ V := hlarge.trans hV
  have hs' : (Nat.sqrt (2*V):ℝ) ≤ V/2000 := by
    by_contra! hh
    have h := mul_self_lt_mul_self (show (0:ℝ)≤ V/2000 by positivity) hh
    nlinarith only [h,hs,mul_nonneg (sub_nonneg.mpr hv) (Nat.cast_nonneg (α:=ℝ) V)]
  constructor <;> linarith only [hk,hkk,hV,hT,hS₂,hs',hv]

end
end Erdos970.Research.Supply126
