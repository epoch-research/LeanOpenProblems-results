import Submission.LadderSetup
import Submission.Primes
import Submission.PrimeCorr

/-!
# Prime shifts with a varying correlation length

Use dyadic blocks `(K*D, 2*K*D]` with `D` doubling and `K` fixed. On each block
round the dilate `p` down to a multiple of `D`. Only the positive excess over
the rounding error needs to be estimated by `prime_corr`, so we can enlarge
the range of shifts to a union of whole blocks.
-/

noncomputable section
namespace ET
open Finset Real Filter
namespace SA

/-- Shortening the summation interval costs at most the missing proportion. -/
lemma corr_cut {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) {f g : ℕ → ℝ}
    (hf : OneBounded f) (hg : OneBounded g) (p : ℕ) :
    |corr m f g p| ≤ |corr n f g p| + ((m:ℝ) - n)/m := by
  let u := fun k ↦ f k * g (k+p)
  have he : |∑ k ∈ Ioc n m, u k| ≤ (m:ℝ) - n := by
    calc
      _ ≤ ∑ _k ∈ Ioc n m, (1:ℝ) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
        dsimp only [u]
        rw [abs_mul]
        exact mul_le_one₀ (hf k) (abs_nonneg _) (hg _)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.cast_sub hnm]
  unfold corr avg
  rw [abs_div, abs_div, Nat.abs_cast, Nat.abs_cast,
    ← sum_Ioc_consecutive u (Nat.zero_le n) hnm]
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl he))
    (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) (Nat.cast_pos.mpr hn)
    (Nat.cast_le.mpr hnm)) le_rfl

def block (P : ℕ) := (Ioc P (2*P)).filter Nat.Prime

def excess (t : ℝ) (X : ℕ) (f g : ℕ → ℝ) (p : ℕ) := max (|corr (p*X) f g p| - t) 0

/-- At least one of the fixed dilates captures the excess at `p`. -/
lemma excess_le {K D X p : ℕ} {t : ℝ} (ht : 0 < t) (hK : 0 < K) (htK : 1 ≤ t*K)
    (hD : 0 < D) (hX : 0 < X) {f g : ℕ → ℝ} (hf : OneBounded f) (hg : OneBounded g)
    (hp : p ∈ block (K*D)) :
    excess t X f g p ≤ ∑ i ∈ Ioc 0 (2*K), |corr (i*D*X) f g p| := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  let i := p/D
  have hi : 0 < i := Nat.div_pos ((Nat.le_mul_of_pos_left D hK).trans hl.le) hD
  have hi' : i ≤ 2*K := Nat.div_le_of_le_mul (by rw [mul_comm D, mul_assoc]; exact hu)
  have hip : i*D ≤ p := Nat.div_mul_le_self _ _
  have hpi : p ≤ i*D + D := by
    rw [mul_comm i]
    exact (Nat.div_add_mod p D).symm.le.trans (Nat.add_le_add_left (Nat.mod_lt p hD).le _)
  have hgap : (p:ℝ) - ↑(i*D) ≤ t*p := by
    calc
      _ ≤ (D:ℝ) := sub_le_iff_le_add'.mpr (by exact_mod_cast hpi)
      _ ≤ (t*K)*D := le_mul_of_one_le_left (Nat.cast_nonneg _) htK
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl.le) ht.le
  have hp₀ : 0 < p := (Nat.zero_le _).trans_lt hl
  have he : ((p*X:ℕ) - (i*D*X:ℕ) : ℝ) / (p*X:ℕ) ≤ t := by
    rw [div_le_iff₀ (by positivity), Nat.cast_mul p, Nat.cast_mul (i*D), ← sub_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg _)
  have hc := corr_cut (by positivity) (Nat.mul_le_mul_right X hip) hf hg p
  refine le_trans ?_ (single_le_sum (fun _ _ ↦ abs_nonneg _) (mem_Ioc.mpr ⟨hi, hi'⟩))
  exact max_le (sub_le_iff_le_add.mpr (hc.trans (add_le_add le_rfl he))) (abs_nonneg _)

/-- Sum the estimates for the `2*K` fixed dilates, paying the weight `1/P`
throughout the block with lower endpoint `P = K*D`. -/
lemma block_le {K D X : ℕ} {t b : ℝ} (ht : 0 < t) (hK : 0 < K) (htK : 1 ≤ t*K)
    (hD : 0 < D) (hX : 0 < X) {f g : ℕ → ℝ} (hf : OneBounded f) (hg : OneBounded g)
    (h : ∀ i ∈ Ioc 0 (2*K), log (K*D:ℕ) *
      (∑ p ∈ block (K*D), |corr (i*D*X) f g p|) ≤ b/(4*K) * (K*D:ℕ)) :
    log (K*D:ℕ) * (∑ p ∈ block (K*D), (1/(p:ℝ)) * excess t X f g p) ≤ b/2 := by
  let P := K*D
  have hP : 0 < P := Nat.mul_pos hK hD
  calc
    _ ≤ log P * (1/(P:ℝ) * (∑ p ∈ block P, ∑ i ∈ Ioc 0 (2*K), |corr (i*D*X) f g p|)) := by
      refine mul_le_mul_of_nonneg_left ?_ (log_nonneg (Nat.one_le_cast.mpr hP))
      rw [mul_sum]
      refine sum_le_sum fun p hp ↦ mul_le_mul ?_ (excess_le ht hK htK hD hX hf hg hp)
        (le_max_right _ _) (by positivity)
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hP)
        (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
    _ = 1/(P:ℝ) * ∑ i ∈ Ioc 0 (2*K), log P * (∑ p ∈ block P, |corr (i*D*X) f g p|) := by
      rw [sum_comm, ← mul_sum, mul_left_comm]
    _ ≤ 1/(P:ℝ) * ∑ _i ∈ Ioc 0 (2*K), b/(4*K) * P :=
      mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)
    _ = b/2 := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, Nat.cast_mul 2 K, Nat.cast_ofNat]
      field_simp
      ring

lemma log_two : 1/2 ≤ log 2 := by
  linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

lemma from_log {P j : ℕ} {s b : ℝ} (hj : 0 < j) (hP : 2^j ≤ P)
    (hs : 0 ≤ s) (h : log P * s ≤ b/2) : s ≤ b * (1/(j:ℝ)) := by
  have hl : (j:ℝ)/2 ≤ log P := by
    calc
      _ = (j:ℝ) * (1/2) := by ring
      _ ≤ (j:ℝ) * log 2 := mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg _)
      _ = log (2^j) := (log_pow _ _).symm
      _ ≤ log P := log_le_log (by positivity) (by exact_mod_cast hP)
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  linarith only [(mul_le_mul_of_nonneg_right hl hs).trans h]

/-- The block scale `B` is chosen after the uniformity tolerance. For any
fixed block all its dilates are tested simultaneously for large enough `X`. -/
lemma eventually_block (ht : SmoothTones) {a t b : ℝ} (ha : 0 < a) (ht' : 0 < t) (hb : 0 < b) :
    ∃ B : ℕ, 0 < B ∧ ∀ j : ℕ, 0 < j → ∀ᶠ X : ℕ in atTop,
    ∀ y : ℕ, (X:ℝ)^a ≤ y → OneBounded (centered X y) → ∀ g : ℕ → ℝ, OneBounded g →
      (∑ p ∈ block (B*2^j), (1/(p:ℝ)) * excess t X (centered X y) g p) ≤ b * (1/(j:ℝ)) := by
  obtain ⟨K, hK'⟩ := exists_nat_gt (1/t)
  have hK : 0 < K := Nat.cast_pos.mp ((by positivity : (0:ℝ) < 1/t).trans hK')
  have htK : 1 ≤ t*K := (div_le_iff₀' ht').mp hK'.le
  obtain ⟨δ, hδ, hp⟩ := prime_corr (b/(4*K)) (by positivity)
  obtain ⟨τ, hτ, hno⟩ := ht a δ ha hδ
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hp τ hτ)
  refine ⟨K*(R+1), by positivity, ?_⟩
  intro j hj
  let D := (R+1)*2^j
  have hD : 0 < D := by unfold D; positivity
  have hRD : R ≤ D := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hP : 2^j ≤ K*D := (Nat.le_mul_of_pos_left _ (Nat.succ_pos R)).trans
    (Nat.le_mul_of_pos_left _ hK)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hR (K*D) (hRD.trans (Nat.le_mul_of_pos_left D hK)))
  have hC (i : ℕ) (hi : i ∈ Ioc 0 (2*K)) : 0 < i*D := Nat.mul_pos (mem_Ioc.mp hi).1 hD
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_ge_atTop M,
    (eventually_all_finset (Ioc 0 (2*K))).mpr fun i hi ↦ hno (i*D) (hC i hi)] with X hX hMX hn
  intro y hy hf g hg
  rw [Nat.mul_assoc K]
  refine from_log hj hP (sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (le_max_right _ _))
    (block_le ht' hK htK hD hX hf hg ?_)
  intro i hi
  exact hM _ (hMX.trans (Nat.le_mul_of_pos_left X (hC i hi))) _ _ hf hg (hn i hi y hy)

lemma split_blocks (B N : ℕ) (w : ℕ → ℝ) :
    (∑ p ∈ Ioc (B*2) (B*2^(N+1)) with p.Prime, w p) =
      ∑ j ∈ Icc 1 N, ∑ p ∈ block (B*2^j), w p := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hl : B*2 ≤ B*2^(N+1) :=
      Nat.mul_le_mul_left _ (le_self_pow₀ (by norm_num) (by positivity))
    have hu : B*2^(N+1) ≤ 2*(B*2^(N+1)) := Nat.le_mul_of_pos_left _ (by norm_num)
    have he : B*2^(N+1+1) = 2*(B*2^(N+1)) := by rw [pow_succ', mul_left_comm]
    rw [sum_Icc_succ_top (Nat.succ_pos N), ← ih, he]
    simp only [block, sum_filter]
    rw [sum_Ioc_consecutive _ hl hu]

def lastBlock (v : ℝ) := ⌊2*v^3⌋₊

/-- All the shifts are covered once the fixed initial endpoint is small
compared to `exp (v^2)`. -/
lemma cover {B : ℕ} (hB : 0 < B) : ∀ᶠ v : ℝ in atTop, ∀ w : ℕ → ℝ, (∀ p, 0 ≤ w p) →
    (∑ p ∈ shifts v, w p) ≤ ∑ j ∈ Icc 1 (lastBlock v), ∑ p ∈ block (B*2^j), w p := by
  have ht := tendsto_exp_atTop.comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  filter_upwards [ht.eventually_ge_atTop ((B*2:ℕ):ℝ)] with v hv
  have hpow : exp (v^3) ≤ (2:ℝ)^(lastBlock v + 1) := by
    rw [← le_log_iff_exp_le (by positivity), log_pow, Nat.cast_add_one]
    have hfloor : 2*v^3 < (lastBlock v:ℝ) + 1 := Nat.lt_floor_add_one _
    exact le_trans (by linarith only [hfloor])
      (mul_le_mul_of_nonneg_left log_two (by positivity))
  intro w hw
  rw [← split_blocks]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ hw p)
  intro p hp
  obtain ⟨⟨hx, hy⟩, hpr⟩ := (mem_primes (exp_pos _).le).mp hp
  have hl : B*2 < p := Nat.cast_lt.mp (hv.trans_lt hx)
  have hu : p ≤ 2^(lastBlock v + 1) := by exact_mod_cast hy.trans hpow
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hu.trans (Nat.le_mul_of_pos_left _ hB)⟩, hpr⟩

/-- Even summing the harmonic cost starting at the first block costs only
`O(log v)`, and Mertens gives this much mass in the shift interval itself. -/
lemma harmonic_bound : ∀ᶠ v : ℝ in atTop,
    (∑ j ∈ Icc 1 (lastBlock v), 1/(j:ℝ)) ≤ 4 * mass (shifts v) := by
  obtain ⟨C, _, hm⟩ := mertens
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop (4*C+2)]
    with v hv hlog
  have hv₀ := zero_lt_one.trans_le hv
  have hl : 2 ≤ exp (v^2) := by linarith only [add_one_le_exp (v^2), one_le_pow₀ (n := 2) hv]
  have hu : exp (v^2) ≤ exp (v^3) := exp_le_exp.mpr (pow_le_pow_right₀ hv (by decide))
  have hm' := hm _ _ hl hu
  rw [log_exp, log_exp, log_pow, log_pow, Nat.cast_ofNat, Nat.cast_ofNat, abs_le] at hm'
  calc
    _ = (harmonic ⌊2*v^3⌋₊ : ℝ) := by
      simp only [lastBlock, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        one_div]
    _ ≤ 1 + log (2*v^3) := harmonic_floor_le_one_add_log _
      (by linarith only [one_le_pow₀ (n := 3) hv])
    _ ≤ _ := by
      rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat, shifts]
      linarith only [hm'.1, hlog, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end SA

open SA in
/-- Average absolute correlation along the prime shifts, with the length
`p*X` varying with the shift and a common test function `g`. -/
theorem shift_average (ht : SmoothTones) (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ v : ℝ in Filter.atTop, ∀ᶠ X : ℕ in Filter.atTop, ∀ y : ℕ, (X:ℝ)^a ≤ y →
    OneBounded (centered X y) → ∀ g : ℕ → ℝ, OneBounded g →
    (∑ p ∈ shifts v, (1/(p:ℝ)) * |corr (p*X) (centered X y) g p|) ≤ ε * mass (shifts v) := by
  obtain ⟨B, hB, h⟩ := eventually_block ht ha (half_pos hε) (show 0 < ε/8 by positivity)
  filter_upwards [cover hB, harmonic_bound] with v hcov hsum
  filter_upwards [(eventually_all_finset (Icc 1 (lastBlock v))).mpr
    (fun j hj ↦ h j (mem_Icc.mp hj).1)] with X hX
  intro y hy hf g hg
  let w := fun p : ℕ ↦ (1/(p:ℝ)) * excess (ε/2) X (centered X y) g p
  have hw (p : ℕ) : 0 ≤ w p := mul_nonneg (by positivity) (le_max_right _ _)
  have he : (∑ p ∈ shifts v, w p) ≤ ε/2 * mass (shifts v) := by
    calc
      _ ≤ ∑ j ∈ Icc 1 (lastBlock v), ∑ p ∈ block (B*2^j), w p := hcov w hw
      _ ≤ ∑ j ∈ Icc 1 (lastBlock v), ε/8 * (1/(j:ℝ)) :=
        sum_le_sum fun j hj ↦ hX j hj y hy hf g hg
      _ ≤ ε/8 * (4 * mass (shifts v)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ shifts v, (w p + ε/2 * (1/(p:ℝ))) := by
      refine sum_le_sum fun p _ ↦ ?_
      dsimp only [w]
      rw [mul_comm (ε/2), ← mul_add]
      exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (le_max_left _ _)) (by positivity)
    _ = (∑ p ∈ shifts v, w p) + ε/2 * mass (shifts v) := by
      rw [sum_add_distrib, ← mul_sum, mass]
    _ ≤ _ := by linarith only [he]

end ET
