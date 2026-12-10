import Submission.Proof.Deep18

/-! An absolute upper sieve for short cofactor intervals. The only sieve input is
`Brun18.Deep.exponential` at depth zero. No distribution hypothesis is imposed on
interval starts, signed prime residues, or endpoints. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.TinyRows19
open Finset
noncomputable section

def volume (W : ℕ) : ℝ := ∏ p ∈ W.primesLE, (1 - (p:ℝ)⁻¹)

theorem volume_pos (W : ℕ) : 0 < volume W := by
  apply prod_pos
  intro p hp
  have h : 1 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

theorem volume_le_one (W : ℕ) : volume W ≤ 1 := by
  apply prod_le_one
  · intro p hp
    have h : 1 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ h)).le
  · intro p hp
    have : (0:ℝ) ≤ (p:ℝ)⁻¹ := by positivity
    linarith

theorem volume_mul_log_le_one (W : ℕ) : volume W * Real.log W ≤ 1 := by
  classical
  let f : ℕ →* ℝ := invMonoidHom.comp (Nat.castRingHom ℝ).toMonoidHom
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf (W+1)).2
  let I := (Icc 1 W).subtype (· ∈ (W+1).smoothNumbers)
  have h10 (i : ℕ) (hi : i ∈ Icc 1 W) : i ∈ (W+1).smoothNumbers :=
    Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hi).1 (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
  have h := sum_le_hasSum I (fun i _ ↦ show 0 ≤ ((i:ℕ):ℝ)⁻¹ by positivity) hs
  have hsum : (∑ i ∈ Icc 1 W, (i:ℝ)⁻¹) ≤ (volume W)⁻¹ := by
    rw [← sum_subtype_of_mem (fun i : ℕ ↦ (i:ℝ)⁻¹) h10]
    simpa [volume, prod_inv_distrib, I, f, Nat.primesLE] using h
  have hl := log_le_harmonic_floor (W:ℝ) (Nat.cast_nonneg W)
  simp only [Nat.floor_natCast, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hl
  have hh := hl.trans hsum
  calc volume W * Real.log W ≤ volume W * (volume W)⁻¹ := mul_le_mul_of_nonneg_left hh (volume_pos W).le
       _ = _ := mul_inv_cancel₀ (volume_pos W).ne'

/-- Surviving indices in a signed interval, with one arbitrary forbidden class per prime. -/
abbrev slots (a : ℤ) (H z : ℕ) (r : ℕ → ℤ) : Finset ℤ :=
  Brun18.Deep.avoid a H z.primesLE r

theorem slots_subset {a : ℤ} {H J z b : ℕ} (r : ℕ → ℤ) (hH : H ≤ J) (hb : b ≤ z) :
    slots a H z r ⊆ slots a J b r := by
  intro x hx
  obtain ⟨hi,hs⟩ := mem_filter.mp hx
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h1, by omega⟩, fun p hp ↦ hs p (Nat.primesLE_mono hb hp)⟩

theorem card_slots_le_length (a : ℤ) (H z : ℕ) (r : ℕ → ℤ) : (slots a H z r).card ≤ H := by
  exact (card_le_card (filter_subset ..)).trans_eq (by simp [Int.card_Ico])

/-- The input upper sieve at one fixed power; no lower-sieve estimate is needed. -/
theorem card_slots_le_double_volume (a : ℤ) (H b : ℕ) (r : ℕ → ℤ)
    (hb : 2 ≤ b) (hH : b^256 ≤ H) :
    ((slots a H b r).card : ℝ) ≤ 2 * H * volume b := by
  have h := Brun18.Deep.exponential a H b 0 b.primesLE r hb
    (fun p hp ↦ ⟨Nat.prime_of_mem_primesLE hp, (Nat.mem_primesLE.mp hp).1⟩) hH
  have hu := (abs_le.mp h).2
  change _ - (H:ℝ) * volume b ≤ H * volume b / (2:ℝ)^0 at hu
  simp only [pow_zero, div_one] at hu
  change ((Brun18.Deep.avoid a H b.primesLE r).card:ℝ) ≤ _
  linarith

/-- At a dyadic row scale `k` it suffices to retain cutoff `2^(k/256)`. -/
theorem volume_le_dyadic (k w : ℕ) (hw : 2^(k/256) ≤ w) :
    volume w ≤ 1024 / (1 + (k:ℝ)) := by
  rw [le_div_iff₀ (by positivity)]
  by_cases hk : k < 256
  · have hkr : (k:ℝ) < 256 := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_right (volume_le_one w) (show 0 ≤ 1+(k:ℝ) by positivity)]
  · let j := k / 256
    have hkey : k + 1 ≤ 512*j := by dsimp [j]; omega
    have hkey' : (k:ℝ) + 1 ≤ 512*(j:ℝ) := by exact_mod_cast hkey
    have hpow : (2:ℝ)^j ≤ w := by exact_mod_cast hw
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h' : 1+(k:ℝ) ≤ 1024*Real.log w := by
      linarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg j)]
    calc _ ≤ volume w * (1024*Real.log w) := mul_le_mul_of_nonneg_left h' (volume_pos w).le
         _ ≤ _ := by linarith only [volume_mul_log_le_one w]

/-- An upper bound for the literal finite set, with *only an upper cap* on the slot count:
shorter intervals can be padded on the right. -/
theorem card_slots_dyadic (k H z : ℕ) (a : ℤ) (r : ℕ → ℤ) (hz : 2^(k/256) ≤ z) :
    ((slots a H z r).card : ℝ) ≤ 2048 * (max H (2^k) : ℕ) / (1+(k:ℝ)) := by
  let J := max H (2^k)
  let b := 2^(k/256)
  have hHJ : H ≤ J := le_max_left ..
  have hc : ((slots a H z r).card:ℝ) ≤ (slots a J b r).card := by
    exact_mod_cast card_le_card (slots_subset r hHJ hz)
  by_cases hk : k < 256
  · have hc' : ((slots a H z r).card:ℝ) ≤ J := by exact_mod_cast (card_slots_le_length a H z r).trans hHJ
    rw [le_div_iff₀ (by positivity)]
    have hk' : 1+(k:ℝ) ≤ 2048 := by
      have : (k:ℝ)<256 := by exact_mod_cast hk
      linarith
    calc _ ≤ (J:ℝ)*(1+(k:ℝ)) := mul_le_mul_of_nonneg_right hc' (by positivity)
         _ ≤ (J:ℝ)*2048 := mul_le_mul_of_nonneg_left hk' (by positivity)
         _ = _ := mul_comm ..
  · have hb : 2 ≤ b := le_self_pow₀ (by decide) (by dsimp [b]; omega : k / 256 ≠ 0)
    have hJ : b^256 ≤ J := calc
      _ = 2 ^ ((k/256)*256) := (pow_mul ..).symm
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)
      _ ≤ _ := le_max_right ..
    have hu := card_slots_le_double_volume a J b r hb hJ
    have hv := volume_le_dyadic k b le_rfl
    calc _ ≤ 2 * J * volume b := hc.trans hu
         _ ≤ 2 * J * (1024 / (1+(k:ℝ))) := mul_le_mul_of_nonneg_left hv (by positivity)
         _ = _ := by change _ = 2048*(J:ℝ)/(1+(k:ℝ)); ring

/-- The discrepancy specialization. The observed sieve and the model cutoff may even
be different: both need only dominate `2^(k/256)`. Only the *upper* endpoint error is
needed; in particular no lower bound on the number of slots is assumed. -/
theorem row_error_of_cutoffs (k W H z : ℕ) (a : ℤ) (r : ℕ → ℤ) (n : ℝ)
    (hlo : (2:ℝ)^k ≤ n) (hH : (H:ℝ) ≤ n+1)
    (hz : 2^(k/256) ≤ z) (hW : 2^(k/256) ≤ W) :
    |((slots a H z r).card:ℝ) - n*volume W| ≤ 4096*n/(1+(k:ℝ)) := by
  have hn1 : 1 ≤ n := (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 2^k).trans hlo
  have hn := zero_le_one.trans hn1
  have hmax : (↑(max H (2^k)):ℝ) ≤ 2*n := by
    rw [Nat.cast_max, Nat.cast_pow, Nat.cast_ofNat, max_le_iff]
    constructor <;> linarith
  have hc := card_slots_dyadic k H z a r hz
  have hv := volume_le_dyadic k W hW
  have h0 : (0:ℝ) < 1+k := by positivity
  apply abs_le.mpr
  constructor
  · have he : n*volume W ≤ 4096*n/(1+(k:ℝ)) := calc
      _ ≤ n*(1024/(1+(k:ℝ))) := mul_le_mul_of_nonneg_left hv hn
      _ ≤ _ := by rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) h0.le
    linarith [Nat.cast_nonneg (α := ℝ) (slots a H z r).card]
  · have hc' : ((slots a H z r).card:ℝ) ≤ 4096*n/(1+(k:ℝ)) := hc.trans <|
      div_le_div_of_nonneg_right (by linarith only [hmax]) h0.le
    linarith [mul_nonneg hn (volume_pos W).le]

/-- Exact finite cap, in the usual range `2^k ≤ n < 2^(k+2)` (the upper inequality
is in fact unnecessary). Uniform across **all** signed starts and forbidden residues. -/
theorem row_error (k W H : ℕ) (a : ℤ) (r : ℕ → ℤ) (n : ℝ)
    (hlo : (2:ℝ)^k ≤ n) (hW : n ≤ W) (hround : |(H:ℝ)-n| ≤ 1) :
    |((slots a H W r).card:ℝ) - n*volume W| ≤ 4096*n/(1+(k:ℝ)) := by
  have hb : 2^(k/256) ≤ W := (Nat.pow_le_pow_right (by decide) (Nat.div_le_self ..)).trans
    (by exact_mod_cast (hlo.trans hW) : 2^k ≤ W)
  exact row_error_of_cutoffs k W H W a r n hlo (by linarith [(abs_le.mp hround).2]) hb hb


/-- When the actual sieve cutoff is at least `floor(sqrt H)/q`, an upper cap on
`H` suffices. This includes lengths much smaller than `2^k`, without assuming a
lower bound on `z` in terms of `k`. -/
theorem card_slots_sqrt (q k H z : ℕ) (a : ℤ) (r : ℕ → ℤ) (hz : H.sqrt ≤ q*z) :
    ((slots a H z r).card:ℝ) ≤ 2048*((q:ℝ)+1) * (max H (2^k):ℕ)/(1+(k:ℝ)) := by
  let b := 2^(k/256)
  let J := max H (2^k)
  have hc : ((slots a H z r).card:ℝ) ≤ H := by exact_mod_cast card_slots_le_length a H z r
  have hHJ : (H:ℝ) ≤ J := by exact_mod_cast (le_max_left H (2^k))
  have h0 : (0:ℝ) < 1+k := by positivity
  have hcoef : 2048 ≤ 2048*((q:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) q]
  by_cases hbz : b ≤ z
  · refine (card_slots_dyadic k H z a r hbz).trans (div_le_div_of_nonneg_right ?_ h0.le)
    exact mul_le_mul_of_nonneg_right hcoef (by positivity)
  rw [le_div_iff₀ h0]
  by_cases hk : k < 256*(q+1)
  · have hk' : 1+(k:ℝ) ≤ 256*((q:ℝ)+1) := by exact_mod_cast (show 1+k ≤ 256*(q+1) by omega)
    calc _ ≤ (J:ℝ)*(1+(k:ℝ)) := mul_le_mul_of_nonneg_right (hc.trans hHJ) h0.le
         _ ≤ (J:ℝ)*(2048*((q:ℝ)+1)) := mul_le_mul_of_nonneg_left (by linarith only [hk', Nat.cast_nonneg (α:=ℝ) q]) (by positivity)
         _ = _ := mul_comm ..
  · have hbpos : 0 < b := by dsimp [b]; positivity
    have hq : q ≤ b := calc
      q ≤ k / 256 := by omega
      _ ≤ b := (Nat.lt_two_pow_self).le
    have hroot : H.sqrt < b^2 := calc
      _ ≤ q*z := hz
      _ ≤ b*z := Nat.mul_le_mul_right _ hq
      _ < b*b := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hbz) hbpos
      _ = _ := by ring
    have hsmall := Nat.sqrt_lt'.mp hroot
    have hp : (b^2)^2 = 2^((k/256)*4) := by dsimp [b]; rw [← pow_mul, ← pow_mul]
    rw [hp] at hsmall
    have hkp : 1+k ≤ 2^(k/2+1) := calc
      _ ≤ 2*(k/2+1) := by omega
      _ ≤ 2*(2^(k/2)) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
      _ = _ := by rw [pow_succ, mul_comm]
    have hall : H*(1+k) ≤ J := calc
      _ ≤ (2^((k/256)*4)) * (2^(k/2+1)) := Nat.mul_le_mul hsmall.le hkp
      _ = 2^((k/256)*4+(k/2+1)) := (pow_add ..).symm
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := le_max_right ..
    calc _ ≤ (H:ℝ)*(1+(k:ℝ)) := mul_le_mul_of_nonneg_right hc h0.le
         _ ≤ J := by exact_mod_cast hall
         _ ≤ _ := by change (J:ℝ) ≤ 2048*((q:ℝ)+1)*J; exact le_mul_of_one_le_left (by positivity) (by linarith)

/-- Observed cutoff at a fixed fraction of the square root; expected volume priced
at `W`. No lower bound on the length of the slot window is needed. -/
theorem row_error_sqrt (q k W H z : ℕ) (a : ℤ) (r : ℕ → ℤ) (n : ℝ)
    (hlo : (2:ℝ)^k ≤ n) (hW : 2^k ≤ W) (hH : (H:ℝ) ≤ n+1) (hz : H.sqrt ≤ q*z) :
    |((slots a H z r).card:ℝ) - n*volume W| ≤ 4096*((q:ℝ)+1)*n/(1+(k:ℝ)) := by
  have hn1 : 1 ≤ n := (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 2^k).trans hlo
  have hn := zero_le_one.trans hn1
  have hmax : (↑(max H (2^k)):ℝ) ≤ 2*n := by
    rw [Nat.cast_max, Nat.cast_pow, Nat.cast_ofNat, max_le_iff]
    constructor <;> linarith
  have hc := card_slots_sqrt q k H z a r hz
  have hv := volume_le_dyadic k W ((Nat.pow_le_pow_right (by decide) (Nat.div_le_self ..)).trans hW)
  have h0 : (0:ℝ) < 1+k := by positivity
  apply abs_le.mpr
  constructor
  · have he : n*volume W ≤ 4096*((q:ℝ)+1)*n/(1+(k:ℝ)) := calc
      _ ≤ n*(1024/(1+(k:ℝ))) := mul_le_mul_of_nonneg_left hv hn
      _ ≤ _ := by rw [mul_div_assoc']; apply div_le_div_of_nonneg_right _ h0.le; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hn]
    linarith [Nat.cast_nonneg (α:=ℝ) (slots a H z r).card]
  · have hc' : ((slots a H z r).card:ℝ) ≤ 4096*((q:ℝ)+1)*n/(1+(k:ℝ)) := hc.trans <|
      div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hmax (show 0≤2048*((q:ℝ)+1) by positivity)]) h0.le
    linarith [mul_nonneg hn (volume_pos W).le]


/-- Pull back a single class by any affine map whose signed slope is a unit modulo `p`. -/
theorem affine_class (v q t : ℤ) (p : ℕ) (hq : q.natAbs.Coprime p) :
    ∃ c : ℤ, ∀ j : ℤ, (v+q*j ≡ t [ZMOD p] ↔ j ≡ c [ZMOD p]) := by
  have hcop : IsCoprime q (p:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hq)
  have hpc := hcop.symm
  obtain ⟨u,w,huw⟩ := hcop
  refine ⟨u*(t-v), fun j ↦ ?_⟩
  have hr : v+q*(u*(t-v)) ≡ t [ZMOD p] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨w*(t-v), ?_⟩
    linear_combination -(t-v)*huw
  constructor
  · intro h
    have h' : (p:ℤ) ∣ q*(u*(t-v)-j) := by
      have := (h.trans hr.symm).dvd
      convert! this using 1; ring
    exact Int.modEq_iff_dvd.mpr (hpc.dvd_of_dvd_mul_left h')
  · intro h
    exact ((h.mul_left q).add_left v).trans hr

/-- Indices in the signed affine progression `v+q*j`. -/
def affineSlots (a : ℤ) (H z : ℕ) (v q : ℤ) (r : ℕ → ℤ) : Finset ℤ :=
  (Ico a (a+H)).filter fun j ↦ ∀ p ∈ z.primesLE, ¬ v+q*j ≡ r p [ZMOD p]

theorem affineSlots_eq (z : ℕ) (v q : ℤ) (r : ℕ → ℤ)
    (hq : ∀ p ∈ z.primesLE, q.natAbs.Coprime p) :
    ∃ c : ℕ → ℤ, ∀ (a : ℤ) (H : ℕ), affineSlots a H z v q r = slots a H z c := by
  classical
  let c (p : ℕ) := if hp : p ∈ z.primesLE then (affine_class v q (r p) p (hq p hp)).choose else 0
  refine ⟨c, fun a H ↦ filter_congr fun j _ ↦ ?_⟩
  have hh (p : ℕ) (hp : p ∈ z.primesLE) : v+q*j ≡ r p [ZMOD p] ↔ j ≡ c p [ZMOD p] := by
    simpa only [c, dif_pos hp] using (affine_class v q (r p) p (hq p hp)).choose_spec j
  exact ⟨fun h p hp ↦ mt (hh p hp).2 (h p hp), fun h p hp ↦ mt (hh p hp).1 (h p hp)⟩

theorem affine_row_error (k W H : ℕ) (a v q : ℤ) (r : ℕ → ℤ) (n : ℝ)
    (hq : ∀ p ∈ W.primesLE, q.natAbs.Coprime p)
    (hlo : (2:ℝ)^k ≤ n) (hW : n ≤ W) (hround : |(H:ℝ)-n| ≤ 1) :
    |((affineSlots a H W v q r).card:ℝ) - n*volume W| ≤ 4096*n/(1+(k:ℝ)) := by
  obtain ⟨c,hc⟩ := affineSlots_eq W v q r hq
  rw [hc]
  exact row_error k W H a c n hlo hW hround

/-- Literal row in the ambient integer interval `[A,A+X)`: first restrict to the
class `v mod L`, then exclude the prescribed core classes in the *ambient* variable. -/
def apRow (A v : ℤ) (X L W : ℕ) (r : ℕ → ℤ) : Finset ℤ :=
  ((Ico A (A+X)).filter fun x ↦ x ≡ v [ZMOD L]).filter fun x ↦ ∀ p ∈ W.primesLE, ¬ x ≡ r p [ZMOD p]

/-- A single class window has consecutive affine indices. Its integer length differs
from the exact real prelength `X/L` by at most 1, also across zero. -/
theorem apRow_param (A v : ℤ) (X L W : ℕ) (r : ℕ → ℤ) (hL : 0 < L) :
    ∃ (a : ℤ) (H : ℕ), |(H:ℝ) - (X:ℝ)/L| ≤ 1 ∧
      (apRow A v X L W r).card = (affineSlots a H W v L r).card := by
  let lo : ℚ := ((A:ℚ)-v)/L
  let hi : ℚ := ((A:ℚ)+X-v)/L
  have hdiff : hi-lo = (X:ℚ)/L := by dsimp [lo,hi]; ring
  have hle : lo ≤ hi := by linarith [show (0:ℚ) ≤ (X:ℚ)/L by positivity]
  have hcl := Int.ceil_le_ceil hle
  let H := (⌈hi⌉ - ⌈lo⌉).toNat
  have hH : (H:ℤ) = ⌈hi⌉ - ⌈lo⌉ := Int.toNat_of_nonneg (sub_nonneg.mpr hcl)
  have hHq : (H:ℚ) = (⌈hi⌉:ℚ) - ⌈lo⌉ := by exact_mod_cast hH
  have hH' : ⌈lo⌉ + (H:ℤ) = ⌈hi⌉ := by omega
  refine ⟨⌈lo⌉, H, ?_, ?_⟩
  · have hh : |(H:ℚ) - (X:ℚ)/L| ≤ 1 := by
      rw [hHq, ← hdiff, abs_le]
      constructor <;> linarith [Int.le_ceil hi, Int.le_ceil lo, Int.ceil_lt_add_one hi, Int.ceil_lt_add_one lo]
    simpa using (Rat.cast_le (K := ℝ)).mpr hh
  · have hL' : 0 < (L:ℤ) := by exact_mod_cast hL
    rw [apRow, Int.Ico_filter_modEq_eq, Int.Ico_filter_dvd_eq _ _ hL', filter_map, card_map, filter_map, card_map]
    simp only [affineSlots, hH', lo,hi, Int.cast_sub, Int.cast_add, Int.cast_natCast,
      Function.comp_def, Function.Embedding.coeFn_mk, mul_comm, add_comm]

/-- Actual row specialization with no supplied slot length or rounding hypothesis. -/
theorem ap_row_error (k W X L : ℕ) (A v : ℤ) (r : ℕ → ℤ) (hL : 0 < L)
    (hcop : ∀ p ∈ W.primesLE, L.Coprime p) (hlo : (2:ℝ)^k ≤ (X:ℝ)/L) (hW : (X:ℝ)/L ≤ W) :
    |((apRow A v X L W r).card:ℝ) - ((X:ℝ)/L)*volume W| ≤ 4096*((X:ℝ)/L)/(1+(k:ℝ)) := by
  obtain ⟨a,H,hh,hcard⟩ := apRow_param A v X L W r hL
  rw [hcard]
  exact affine_row_error k W H a v L r _ (by simpa using hcop) hlo hW hh

/-- In particular the modulus can be an lcm of overlapping rough divisors. No
coprimality between `d` and `e` is required. -/
theorem lcm_row_error (k W X d e : ℕ) (A v : ℤ) (r : ℕ → ℤ) (hd : 0 < d) (he : 0 < e)
    (hrough : ∀ p ∈ W.primesLE, ¬ p ∣ d ∧ ¬ p ∣ e)
    (hlo : (2:ℝ)^k ≤ (X:ℝ)/(d.lcm e)) (hW : (X:ℝ)/(d.lcm e) ≤ W) :
    |((apRow A v X (d.lcm e) W r).card:ℝ) - ((X:ℝ)/(d.lcm e))*volume W| ≤
      4096*((X:ℝ)/(d.lcm e))/(1+(k:ℝ)) := by
  apply ap_row_error _ _ _ _ _ _ _ (Nat.lcm_pos hd he) _ hlo hW
  intro p hp
  have hpp := Nat.prime_of_mem_primesLE hp
  exact (hpp.coprime_iff_not_dvd.mpr (by simpa [hpp.dvd_lcm] using hrough p hp)).symm

/-- The two original congruences can be specified directly. Incompatibility gives
an empty row and is harmless for this absolute upper-sieve estimate. -/
def pairRow (A vd ve : ℤ) (X d e W : ℕ) (r : ℕ → ℤ) : Finset ℤ :=
  (Ico A (A+X)).filter fun x ↦ x ≡ vd [ZMOD d] ∧ x ≡ ve [ZMOD e] ∧
    ∀ p ∈ W.primesLE, ¬ x ≡ r p [ZMOD p]

theorem pair_row_error (k W X d e : ℕ) (A vd ve : ℤ) (r : ℕ → ℤ) (hd : 0 < d) (he : 0 < e)
    (hrough : ∀ p ∈ W.primesLE, ¬ p ∣ d ∧ ¬ p ∣ e)
    (hlo : (2:ℝ)^k ≤ (X:ℝ)/(d.lcm e)) (hW : (X:ℝ)/(d.lcm e) ≤ W) :
    |((pairRow A vd ve X d e W r).card:ℝ) - ((X:ℝ)/(d.lcm e))*volume W| ≤
      4096*((X:ℝ)/(d.lcm e))/(1+(k:ℝ)) := by
  by_cases hlift : ∃ v : ℤ, v ≡ vd [ZMOD d] ∧ v ≡ ve [ZMOD e]
  · obtain ⟨v,hvd,hve⟩ := hlift
    have heq : pairRow A vd ve X d e W r = apRow A v X (d.lcm e) W r := by
      ext x; simp only [pairRow, apRow, mem_filter]
      have hiff : x ≡ v [ZMOD d.lcm e] ↔ x ≡ v [ZMOD d] ∧ x ≡ v [ZMOD e] := by
        simpa only [Int.lcm_natCast_natCast] using (Int.modEq_and_modEq_iff_modEq_lcm (a:=x) (b:=v) (m:=(d:ℤ)) (n:=(e:ℤ))).symm
      rw [hiff]
      exact ⟨fun ⟨hx,hd',he',hr⟩ ↦ ⟨⟨hx,hd'.trans hvd.symm,he'.trans hve.symm⟩,hr⟩,
        fun ⟨⟨hx,hd',he'⟩,hr⟩ ↦ ⟨hx,hd'.trans hvd,he'.trans hve,hr⟩⟩
    rw [heq]; exact lcm_row_error k W X d e A v r hd he hrough hlo hW
  · have hempty : pairRow A vd ve X d e W r = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hlift ⟨x, (mem_filter.mp hx).2.1, (mem_filter.mp hx).2.2.1⟩
    have hb : 2^(k/256) ≤ W := (Nat.pow_le_pow_right (by decide) (Nat.div_le_self ..)).trans
      (by exact_mod_cast (hlo.trans hW) : 2^k ≤ W)
    rw [hempty]
    simpa [slots, Brun18.Deep.avoid] using row_error_of_cutoffs k W 0 W A r ((X:ℝ)/(d.lcm e)) hlo (by simp only [Nat.cast_zero]; positivity) hb hb



/-- The nonunit positive integers `d ≤ D` with **every** prime factor greater than `W`. -/
def roughPrefix (W D : ℕ) : Finset ℕ :=
  (Icc 2 D).filter fun d ↦ ∀ p ∈ W.primesLE, ¬ p ∣ d

theorem mem_roughPrefix {d W D : ℕ} : d ∈ roughPrefix W D ↔
    2 ≤ d ∧ d ≤ D ∧ ∀ p ∈ d.primeFactors, W < p := by
  constructor
  · intro h
    obtain ⟨hi,hh⟩ := mem_filter.mp h
    obtain ⟨hd,hD⟩ := mem_Icc.mp hi
    refine ⟨hd,hD,fun p hp ↦ lt_of_not_ge fun hW ↦ ?_⟩
    exact hh p (Nat.mem_primesLE.mpr ⟨hW, Nat.prime_of_mem_primeFactors hp⟩) (Nat.dvd_of_mem_primeFactors hp)
  · rintro ⟨hd,hD,h⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,hD⟩,fun p hp hp' ↦ ?_⟩
    have hh := Nat.mem_primesLE.mp hp
    exact (h p (hh.2.mem_primeFactors hp' (by omega))).not_ge hh.1

theorem roughPrefix_to_slots (W D : ℕ) : (roughPrefix W D).card ≤ (slots 1 D W (fun _ ↦ 0)).card := by
  apply card_le_card_of_injOn (fun d : ℕ ↦ (d:ℤ)) _ Nat.cast_injective.injOn
  intro d hd
  obtain ⟨hi,hh⟩ := mem_filter.mp hd
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_Ico.mpr (by dsimp; constructor <;> omega), fun p hp he ↦
    hh p hp (Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp he))⟩

/-- At and above the `256`th power the depth-zero upper sieve gives constant `2`. -/
theorem rough_prefix_deep (W D : ℕ) (hW : 2 ≤ W) (hD : W^256 ≤ D) :
    ((roughPrefix W D).card : ℝ) ≤ 2*D/Real.log W := by
  have hlog : 0 < Real.log (W:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < W by omega))
  have h := card_slots_le_double_volume 1 D W (fun _ ↦ 0) hW hD
  have hc : ((roughPrefix W D).card : ℝ) ≤ (slots 1 D W (fun _ ↦ 0)).card := by
    exact_mod_cast roughPrefix_to_slots W D
  refine (hc.trans h).trans ((le_div_iff₀ hlog).mpr ?_)
  rw [mul_assoc]
  have hu := mul_le_mul_of_nonneg_left (volume_mul_log_le_one W) (show 0 ≤ 2*(D:ℝ) by positivity)
  simpa using hu

theorem roughPrefix_eq_empty {W D : ℕ} (hD : D ≤ W) : roughPrefix W D = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨h1,h2,hp⟩ := mem_roughPrefix.mp hd
  have hlt := hp d.minFac ((Nat.minFac_prime (by omega : d ≠ 1)).mem_primeFactors (Nat.minFac_dvd _) (by omega))
  have hle := Nat.minFac_le (show 0 < d by omega)
  omega

/-- A coarser absolute constant works for **all** natural prefixes. Below the
cutoff there are no nonunit survivors. -/
theorem rough_prefix (W D : ℕ) (hW : 2 ≤ W) :
    ((roughPrefix W D).card : ℝ) ≤ 2048*D/Real.log W := by
  have hW1 : 1 < (W:ℝ) := by exact_mod_cast (show 1<W by omega)
  have hlog := Real.log_pos hW1
  by_cases hD : D ≤ W
  · rw [roughPrefix_eq_empty hD]; simp only [card_empty, Nat.cast_zero]; positivity
  let k := Nat.log 2 W
  have hk : 2^k ≤ W := Nat.pow_log_le_self _ (by omega)
  have hz : 2^(k/256) ≤ W := (Nat.pow_le_pow_right (by decide) (Nat.div_le_self ..)).trans hk
  have hc := card_slots_dyadic k D W 1 (fun _ ↦ 0) hz
  rw [max_eq_left (by omega)] at hc
  have hlt : (W:ℝ) ≤ (2:ℝ)^(k+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) W).le
  have hcomp := Real.log_le_log (by linarith) hlt
  rw [Real.log_pow, Nat.cast_add_one] at hcomp
  have hk' : Real.log W ≤ 1+(k:ℝ) := calc
    _ ≤ ((k:ℝ)+1)*Real.log 2 := hcomp
    _ ≤ ((k:ℝ)+1)*1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
    _ = _ := by ring
  calc _ ≤ ((slots 1 D W (fun _ ↦ 0)).card:ℝ) := by exact_mod_cast roughPrefix_to_slots W D
       _ ≤ _ := hc.trans (div_le_div_of_nonneg_left (by positivity) hlog hk')

/-- One positive absolute constant simultaneously controls every tiny row and every
natural nonunit prefix. This is stronger than the dyadic statement with the extra
upper cutoff `n < 2^(k+2)` and the prefix statement restricted to `D ≥ W^256`. -/
theorem exists_row_prefix_constant : ∃ C > (0:ℝ),
    (∀ (k W H : ℕ) (a : ℤ) (r : ℕ → ℤ) (n : ℝ),
      (2:ℝ)^k ≤ n → n ≤ W → |(H:ℝ)-n| ≤ 1 →
      |((slots a H W r).card:ℝ)-n*volume W| ≤ C*n/(1+(k:ℝ))) ∧
    (∀ (W D : ℕ), 2 ≤ W → ((roughPrefix W D).card:ℝ) ≤ C*D/Real.log W) := by
  refine ⟨4096, by norm_num, row_error, fun W D hW ↦ ?_⟩
  exact (rough_prefix W D hW).trans (div_le_div_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α:=ℝ) D]) (Real.log_nonneg (by exact_mod_cast (show 1≤W by omega))))

end
end Erdos970.TinyRows19
