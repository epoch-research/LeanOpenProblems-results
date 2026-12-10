import FormalConjecturesUtil
import Submission.GraphAux.CoreDegree
import Submission.GraphAux.CircumferenceSeparator

/-!
# Dyadic scales for the hierarchical Erdős 184 argument

`rankNat` orders the dyadic bands and, within each band, the bins of width `binW`.
Its strict descent results do not require an asymptotic hypothesis. In the version
with truncated subtraction the parent must be positive: at `t = t' = 0` the claimed
strict inequality would be false. The additive version has no such side condition.

`rankNat_le_retireMin` and `sparseCharge_le` work from the same explicit `cutoff`.
`P_half_split` and `P_pays_sparse` turn the charge estimate into a real potential
inequality for any finite family of children. Finally `exists_sparse_split` connects
the arithmetic to the core-degree and balanced-separator theorems on actual graphs.
-/

namespace Erdos184.EG.Scales

/-- Index of the dyadic band containing `t` (with `l 0 = 0`). -/
def l (t : ℕ) : ℕ := Nat.log 2 t

/-- Logarithm of the band index. -/
def j (t : ℕ) : ℕ := Nat.log 2 (l t)

/-- Compatibility with the binary-logarithm convention used by the router parameters. -/
theorem l_eq_log2 (t : ℕ) : l t = t.log2 := Nat.log2_eq_log_two.symm

theorem j_eq_log2 (t : ℕ) : j t = t.log2.log2 := by rw [j, l_eq_log2, ← Nat.log2_eq_log_two]

/-- Width of a rank bin; it is one when the exponent truncates. -/
def binW (t : ℕ) : ℕ := 2 ^ (l t - 16 * (j t + 1))

/-- The number of slots reserved for band `k`, before moving to band `k+1`. -/
private def stride (k : ℕ) : ℕ := 2 ^ (16 * (Nat.log 2 k + 1) + 1)

/-- Band-major, bin-minor rank. `stride` is nondecreasing, so even at a change
of `j` the slots of earlier bands lie strictly below those of later bands. -/
def rankNat (t : ℕ) : ℕ := l t * stride (l t) + t / binW t

theorem rankNat_eq (t : ℕ) : rankNat t = l t * 2 ^ (16 * (j t + 1) + 1) + t / binW t := rfl

/-- Minimum retirement needed for the dense step. -/
def retireMin (t : ℕ) : ℕ := 2 ^ (l t - 11 * j t - 2)

/-- Core minimum-degree threshold. -/
def delta (t : ℕ) : ℕ := 2 ^ (l t - 10 * j t)

/-- Peel cycles strictly longer than this cutoff. -/
def cycleL (t : ℕ) : ℕ := 2 ^ (l t - 6 * j t)

/-- One explicit starting point for all eventual estimates in this file. -/
def cutoff : ℕ := 2 ^ 256

theorem cutoff_pos : 0 < cutoff := pow_pos (by decide) _

theorem two_le_cutoff : 2 ≤ cutoff := by decide

theorem l_mono : Monotone l := Nat.log_monotone

theorem band_succ_le_pow (t : ℕ) : l t + 1 ≤ 2 ^ (j t + 1) :=
  Nat.lt_pow_succ_log_self (by decide) _

@[simp] theorem rankNat_zero : rankNat 0 = 0 := by simp [rankNat, l]

@[simp] theorem rankNat_one : rankNat 1 = 1 := by simp [rankNat, binW, l]

theorem binW_pos (t : ℕ) : 0 < binW t := pow_pos (by decide) _

theorem retireMin_pos (t : ℕ) : 0 < retireMin t := pow_pos (by decide) _

theorem delta_pos (t : ℕ) : 0 < delta t := pow_pos (by decide) _

theorem cycleL_pos (t : ℕ) : 0 < cycleL t := pow_pos (by decide) _

theorem binW_le_retireMin (t : ℕ) : binW t ≤ retireMin t := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  omega

theorem retireMin_le {t : ℕ} (ht : 0 < t) : retireMin t ≤ t :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (show l t - 11 * j t - 2 ≤ l t by omega)).trans
    (Nat.pow_log_le_self 2 ht.ne')

private theorem stride_mono : Monotone stride := by
  intro a b h
  have h' := Nat.log_mono_right (b := 2) h
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem binIndex_lt_stride (t : ℕ) : t / binW t < stride (l t) := by
  apply (Nat.div_lt_iff_lt_mul (binW_pos t)).2
  calc
    t < 2 ^ (l t + 1) := Nat.lt_pow_succ_log_self (by decide) t
    _ ≤ stride (l t) * binW t := by
      rw [stride, binW, ← pow_add]
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      unfold j
      omega

private theorem rankNat_lt_bandEnd (t : ℕ) : rankNat t < (l t + 1) * stride (l t) := by
  rw [rankNat, Nat.add_mul, Nat.one_mul]
  exact Nat.add_lt_add_left (binIndex_lt_stride t) _

theorem rankNat_lt_of_l_lt {u t : ℕ} (h : l u < l t) : rankNat u < rankNat t :=
  (rankNat_lt_bandEnd u).trans_le <| (Nat.mul_le_mul h (stride_mono h.le)).trans
    (Nat.le_add_right _ _)

private theorem binW_eq_of_l_eq {u t : ℕ} (h : l u = l t) : binW u = binW t := by
  simp only [binW, j, h]

theorem rankNat_mono : Monotone rankNat := by
  intro u t hut
  rcases (l_mono hut).lt_or_eq with h | h
  · exact (rankNat_lt_of_l_lt h).le
  · simp only [rankNat, binW_eq_of_l_eq h, h]
    exact Nat.add_le_add_left (Nat.div_le_div_right hut) _

/-- Removing one parent-bin width suffices, even when crossing a band boundary. -/
theorem rankNat_lt_of_add_binW_le {u t : ℕ} (h : u + binW t ≤ t) : rankNat u < rankNat t := by
  rcases (l_mono (show u ≤ t by omega)).lt_or_eq with hlt | heq
  · exact rankNat_lt_of_l_lt hlt
  · simp only [rankNat, binW_eq_of_l_eq heq, heq]
    apply Nat.add_lt_add_left
    apply Nat.lt_of_succ_le
    simpa only [Nat.add_div_right _ (binW_pos t)] using
      (Nat.div_le_div_right (c := binW t) h)

/-- Dense descent, stated without truncated subtraction or a positivity hypothesis. -/
theorem rankNat_lt_of_retire {u t : ℕ} (h : u + retireMin t ≤ t) : rankNat u < rankNat t :=
  rankNat_lt_of_add_binW_le ((Nat.add_le_add_left (binW_le_retireMin t) u).trans h)

/-- Dense descent at every positive size, not just above `cutoff`. -/
theorem rankNat_lt_of_sub {u t : ℕ} (ht : 0 < t) (h : u ≤ t - retireMin t) :
    rankNat u < rankNat t := by
  have := retireMin_le ht
  apply rankNat_lt_of_retire
  omega

/-- A positive half-size child is in a strictly earlier dyadic band. -/
theorem l_lt_of_half {u t : ℕ} (hu : 0 < u) (h : 2 * u ≤ t) : l u < l t := by
  have hstep : l (u * 2) = l u + 1 := Nat.log_mul_base (by decide) hu.ne'
  have hm := l_mono (show u * 2 ≤ t by rwa [Nat.mul_comm])
  omega

/-- Sparse descent; includes the empty child of every positive parent. -/
theorem rankNat_lt_of_half {u t : ℕ} (ht : 0 < t) (h : 2 * u ≤ t) : rankNat u < rankNat t := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · exact rankNat_lt_of_retire (by simpa using retireMin_le ht)
  · exact rankNat_lt_of_l_lt (l_lt_of_half hu h)

/-- Once `j ≥ 8` the exponential `2^j` dominates all the exponents we need. -/
private theorem linear_le_pow {q : ℕ} (hq : 8 ≤ q) : 28 * q + 20 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih => rw [pow_succ]; omega

theorem large_band {t : ℕ} (ht : cutoff ≤ t) : 256 ≤ l t := Nat.le_log_of_pow_le (by decide) ht

theorem eight_le_j {t : ℕ} (ht : cutoff ≤ t) : 8 ≤ j t :=
  Nat.le_log_of_pow_le (by decide) (large_band ht)

/-- A large logarithmic scale can be used directly, without expanding the cutoff. -/
theorem cutoff_le_iff {t : ℕ} : cutoff ≤ t ↔ 8 ≤ j t := by
  refine ⟨eight_le_j, fun hj ↦ ?_⟩
  have hjk : j t ≤ l t := Nat.log_le_self _ _
  have hkt : l t ≤ t := Nat.log_le_self _ _
  have hk : 256 ≤ l t := Nat.pow_le_of_le_log (by omega) hj
  exact Nat.pow_le_of_le_log (by omega) hk

theorem exponent_room {t : ℕ} (ht : cutoff ≤ t) : 28 * j t + 20 ≤ l t := by
  have hk := large_band ht
  exact (linear_le_pow (eight_le_j ht)).trans (Nat.pow_log_le_self 2 (by omega))

/-- A uniform (including small bands) bound on the bits occupied by the rank. -/
theorem rankNat_lt_pow (t : ℕ) : rankNat t < 2 ^ (17 * j t + 18) := by
  calc
    rankNat t < (l t + 1) * stride (l t) := rankNat_lt_bandEnd t
    _ ≤ 2 ^ (j t + 1) * stride (l t) := Nat.mul_le_mul_right _ (band_succ_le_pow t)
    _ = _ := by rw [stride, ← pow_add]; congr 1; unfold j; omega

/-- For large parents the bank level itself can be charged to the retired vertices. -/
theorem rankNat_le_retireMin {t : ℕ} (ht : cutoff ≤ t) : rankNat t ≤ retireMin t := by
  have hroom := exponent_room ht
  exact (rankNat_lt_pow t).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem eventually_rankNat_le : ∃ t₀ : ℕ, ∀ t ≥ t₀, rankNat t ≤ 2 ^ (l t - 11 * j t - 2) :=
  ⟨cutoff, fun _ ht ↦ rankNat_le_retireMin ht⟩

/-- Joint bound for a dense step retiring `n` vertices. -/
theorem dense_step {t u n : ℕ} (ht : cutoff ≤ t) (hn : retireMin t ≤ n) (hu : u ≤ t - n) :
    rankNat t ≤ n ∧ rankNat u < rankNat t :=
  ⟨(rankNat_le_retireMin ht).trans hn,
    rankNat_lt_of_sub (cutoff_pos.trans_le ht) (by omega)⟩

/-- At the dense scale `delta / retireMin` is exactly `2^(j+2)`. -/
theorem retireMin_mul_pow {t : ℕ} (hk : 11 * j t + 2 ≤ l t) :
    retireMin t * 2 ^ (j t + 2) = delta t := by
  rw [retireMin, delta, ← pow_add]
  congr 1
  omega

/-- Retiring a `1/(2*(l+1))` fraction of the degree threshold is sufficient. -/
theorem retireMin_le_delta_div {t : ℕ} (ht : cutoff ≤ t) :
    retireMin t ≤ delta t / (2 * (l t + 1)) := by
  have hroom := exponent_room ht
  have hfactor : 2 * (l t + 1) ≤ 2 ^ (j t + 2) :=
    (Nat.mul_le_mul_left 2 (band_succ_le_pow t)).trans_eq (pow_succ' 2 (j t + 1)).symm
  exact (Nat.le_div_iff_mul_le (by positivity)).2
    ((Nat.mul_le_mul_left _ hfactor).trans_eq (retireMin_mul_pow (by omega)))

/- The sparse charge.

There is no rounding loss in the ratio of the peeling cutoff to the degree threshold:
it is exactly `2^(4*j t)`. We reserve a factor of four from this denominator, enough
to pay for the peeling, the separator's `cycleL t` term, and its extra vertex.
-/

/-- The degree threshold times the peeling savings factor is exactly the cycle cutoff. -/
theorem delta_mul_pow {t : ℕ} (hk : 10 * j t ≤ l t) :
    delta t * 2 ^ (4 * j t) = cycleL t := by
  rw [delta, cycleL, ← pow_add]
  congr 1
  omega

theorem cycleL_mul_pow {t : ℕ} (hk : 6 * j t ≤ l t) :
    cycleL t * 2 ^ (6 * j t) = 2 ^ l t := by
  rw [cycleL, ← pow_add, Nat.sub_add_cancel hk]

/-- The integer budget for peeling, with no factors lost to rounding. -/
theorem peeling_div_le {t m : ℕ} (ht : cutoff ≤ t) (hm : m ≤ t * delta t) :
    m / cycleL t ≤ t / 2 ^ (4 * j t) := by
  have hroom := exponent_room ht
  calc
    m / cycleL t ≤ (t * delta t) / cycleL t := Nat.div_le_div_right hm
    _ = t / 2 ^ (4 * j t) := by
      rw [← delta_mul_pow (by omega : 10 * j t ≤ l t), Nat.mul_comm (delta t),
        Nat.mul_div_mul_right _ _ (delta_pos t)]

/-- Count any packing for which at least `cycleL t` edges per piece have been accounted for. -/
theorem pieces_le_of_mul_le {t m p : ℕ} (ht : cutoff ≤ t) (hm : m ≤ t * delta t)
    (hp : p * cycleL t ≤ m) : p ≤ t / 2 ^ (4 * j t) :=
  ((Nat.le_div_iff_mul_le (cycleL_pos t)).2 hp).trans (peeling_div_le ht hm)

/-- A small separator on the same scale as the peeling savings (actually two more powers of `2^j`
are available for the separator). -/
theorem cycleL_mul_four_le {t : ℕ} (ht : cutoff ≤ t) : cycleL t * 2 ^ (4 * j t) ≤ t := by
  have hroom := exponent_room ht
  calc
    cycleL t * 2 ^ (4 * j t) ≤ cycleL t * 2 ^ (6 * j t) := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2 ^ l t := cycleL_mul_pow (by omega)
    _ ≤ t := Nat.pow_log_le_self 2 (cutoff_pos.trans_le ht).ne'

/-- Convert dyadic savings to a square-log budget. -/
theorem four_mul_sq_le_pow {t : ℕ} (hj : 2 ≤ j t) : 4 * (l t + 1) ^ 2 ≤ 2 ^ (4 * j t) := by
  calc
    4 * (l t + 1) ^ 2 ≤ 2 ^ 2 * (2 ^ (j t + 1)) ^ 2 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (band_succ_le_pow t) _)
    _ = 2 ^ (2 + (j t + 1) * 2) := by rw [pow_add 2 2, pow_mul]
    _ ≤ 2 ^ (4 * j t) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Strong integer sparse charge, in a form without division on the right. -/
theorem sparseCharge_mul_le {t m : ℕ} (ht : cutoff ≤ t) (hm : m ≤ t * delta t) :
    (m / cycleL t + cycleL t + 1) * (l t + 1) ^ 2 ≤ t := by
  let b := 2 ^ (4 * j t)
  have hL : cycleL t ≤ t / b :=
    (Nat.le_div_iff_mul_le (pow_pos (by decide) _)).2 (cycleL_mul_four_le ht)
  have hp : m / cycleL t ≤ t / b := peeling_div_le ht hm
  have hpos := cycleL_pos t
  have hj := eight_le_j ht
  calc
    _ ≤ (4 * (t / b)) * (l t + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = (t / b) * (4 * (l t + 1) ^ 2) := by ring
    _ ≤ (t / b) * b := Nat.mul_le_mul_left _ (four_mul_sq_le_pow (by omega))
    _ ≤ t := Nat.div_mul_le_self ..

/-- The sum of the two sparse charges satisfies the requested bound with constant **one**. -/
theorem sparseCharge_le {t m : ℕ} (ht : cutoff ≤ t) (hm : m ≤ t * delta t) :
    m / cycleL t + cycleL t + 1 ≤ t / (l t + 1) ^ 2 :=
  (Nat.le_div_iff_mul_le (by positivity)).2 (sparseCharge_mul_le ht hm)

theorem eventually_sparseCharge_le : ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ m ≤ t * delta t,
    m / cycleL t + cycleL t + 1 ≤ 4 * t / (l t + 1) ^ 2 :=
  ⟨cutoff, fun _ ht _ hm ↦ (sparseCharge_le ht hm).trans (Nat.div_le_div_right (by omega))⟩

/-- The same strong bound for *real* division, not just for the floored peeling cost. -/
theorem sparseCharge_le_real {t m : ℕ} (ht : cutoff ≤ t) (hm : m ≤ t * delta t) :
    (m : ℝ) / cycleL t + cycleL t + 1 ≤ (t : ℝ) / ((l t : ℝ) + 1) ^ 2 := by
  let b := 2 ^ (4 * j t)
  have hb : 0 < (b : ℝ) := by dsimp [b]; positivity
  have hL : 0 < (cycleL t : ℝ) := by exact_mod_cast cycleL_pos t
  have hden : 0 < ((l t : ℝ) + 1) ^ 2 := by positivity
  have hroom := exponent_room ht
  have hmul : m * b ≤ t * cycleL t := by
    rw [← delta_mul_pow (by omega : 10 * j t ≤ l t), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right b hm
  have hp : (m : ℝ) / cycleL t ≤ t / (b : ℝ) :=
    (div_le_div_iff₀ hL hb).2 (by exact_mod_cast hmul)
  have hs : (cycleL t : ℝ) ≤ t / (b : ℝ) :=
    (le_div_iff₀ hb).2 (by exact_mod_cast cycleL_mul_four_le ht)
  have h1 : (1 : ℝ) ≤ cycleL t := by exact_mod_cast cycleL_pos t
  have hj := eight_le_j ht
  have h4 : 4 * ((l t : ℝ) + 1) ^ 2 ≤ b := by
    exact_mod_cast four_mul_sq_le_pow (show 2 ≤ j t by omega)
  apply (le_div_iff₀ hden).2
  calc
    _ ≤ (4 * ((t : ℝ) / b)) * ((l t : ℝ) + 1) ^ 2 := by gcongr; linarith
    _ = ((t : ℝ) / b) * (4 * ((l t : ℝ) + 1) ^ 2) := by ring
    _ ≤ ((t : ℝ) / b) * b := by gcongr
    _ = t := div_mul_cancel₀ _ hb.ne'

/- Potential inequalities for finite splits. -/

/-- Real potential used to pay for sparse splitting; division here is real. -/
noncomputable def P (t : ℕ) : ℝ := (t : ℝ) - t / ((l t : ℝ) + 1)

private noncomputable def rate (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 1)

private theorem P_eq_mul_rate (t : ℕ) : P t = (t : ℝ) * rate (l t) := by
  unfold P rate
  ring

private theorem rate_nonneg (k : ℕ) : 0 ≤ rate k := by
  unfold rate
  rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem rate_mono : Monotone rate := by
  intro k q h
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right h 1

theorem P_nonneg (t : ℕ) : 0 ≤ P t :=
  P_eq_mul_rate t ▸ mul_nonneg (Nat.cast_nonneg _) (rate_nonneg _)

theorem P_le_self (t : ℕ) : P t ≤ t := sub_le_self _ (by positivity)

@[simp] theorem P_zero : P 0 = 0 := by simp [P]

@[simp] theorem P_one : P 1 = 0 := by simp [P, l]

theorem P_mono : Monotone P := by
  intro u t hut
  rw [P_eq_mul_rate, P_eq_mul_rate]
  exact mul_le_mul (by exact_mod_cast hut) (rate_mono (l_mono hut)) (rate_nonneg _) (Nat.cast_nonneg _)

/-- Even without halving, the potential releases at least half of the removed mass
as soon as the parent has at least two vertices. -/
theorem P_dense {u t : ℕ} (ht : 2 ≤ t) (hu : u ≤ t) : P u + ((t : ℝ) - u) / 2 ≤ P t := by
  have hk : 1 ≤ l t := Nat.le_log_of_pow_le (by decide) ht
  have hhalf : 1 / 2 ≤ rate (l t) := by
    calc
      _ = rate 1 := by norm_num [rate]
      _ ≤ _ := rate_mono hk
  have hu' : (u : ℝ) ≤ t := by exact_mod_cast hu
  have hpay := mul_le_mul_of_nonneg_left hhalf (sub_nonneg.mpr hu')
  have hsub := mul_le_mul_of_nonneg_left (rate_mono (l_mono hu)) (Nat.cast_nonneg (α := ℝ) u)
  rw [P_eq_mul_rate, P_eq_mul_rate]
  linarith only [hpay, hsub]

private theorem sum_P_le_rate {ι : Type*} (I : Finset ι) (s : ι → ℕ) {k t : ℕ}
    (hband : ∀ i ∈ I, 0 < s i → l (s i) ≤ k) (htotal : ∑ i ∈ I, s i ≤ t) :
    ∑ i ∈ I, P (s i) ≤ (t : ℝ) * rate k := by
  have hper (i) (hi : i ∈ I) : P (s i) ≤ (s i : ℝ) * rate k := by
    rw [P_eq_mul_rate]
    rcases Nat.eq_zero_or_pos (s i) with h0 | hpos
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (rate_mono (hband i hi hpos)) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i ∈ I, (s i : ℝ) * rate k := Finset.sum_le_sum hper
    _ = (∑ i ∈ I, (s i : ℝ)) * rate k := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast htotal) (rate_nonneg _)

/-- Aggregating children cannot lower the potential. -/
theorem sum_P_le_P_sum {ι : Type*} (I : Finset ι) (s : ι → ℕ) :
    ∑ i ∈ I, P (s i) ≤ P (∑ i ∈ I, s i) := by
  rw [P_eq_mul_rate]
  apply sum_P_le_rate I s _ le_rfl
  exact fun i hi _ ↦ l_mono (Finset.single_le_sum (fun a _ ↦ Nat.zero_le (s a)) hi)

/-- Dense retirement with any number of children, not necessarily balanced. -/
theorem P_dense_split {ι : Type*} (I : Finset ι) (s : ι → ℕ) {t : ℕ} (ht : 2 ≤ t)
    (htotal : ∑ i ∈ I, s i ≤ t) :
    (∑ i ∈ I, P (s i)) + ((t : ℝ) - (∑ i ∈ I, s i : ℕ)) / 2 ≤ P t :=
  (add_le_add (sum_P_le_P_sum I s) le_rfl).trans (P_dense ht htotal)

private theorem rate_step (k : ℕ) : rate k + 1 / ((k : ℝ) + 1 + 1) ^ 2 ≤ rate (k + 1) := by
  unfold rate
  push_cast
  field_simp
  linarith

/-- Summing the child potentials of a half-size split releases at least one full
square-log charge, even if no vertices at all are removed. -/
theorem P_half_split {ι : Type*} (I : Finset ι) (s : ι → ℕ) {t : ℕ} (ht : 2 ≤ t)
    (hhalf : ∀ i ∈ I, 2 * s i ≤ t) (htotal : ∑ i ∈ I, s i ≤ t) :
    (∑ i ∈ I, P (s i)) + (t : ℝ) / ((l t : ℝ) + 1) ^ 2 ≤ P t := by
  have hk : 1 ≤ l t := Nat.le_log_of_pow_le (by decide) ht
  let k := l t - 1
  have hsucc : k + 1 = l t := by dsimp [k]; omega
  have hsum := sum_P_le_rate I s (k := k) (fun i hi hpos ↦ by
    have hlt := l_lt_of_half hpos (hhalf i hi)
    omega) htotal
  have hrate : rate k + 1 / ((l t : ℝ) + 1) ^ 2 ≤ rate (l t) := by
    rw [← hsucc, Nat.cast_add, Nat.cast_one]
    exact rate_step k
  have hgain := mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg (α := ℝ) t)
  rw [P_eq_mul_rate]
  rw [mul_add, ← mul_div_assoc, mul_one] at hgain
  exact (add_le_add hsum le_rfl).trans hgain

/-- The half-size split pays the entire sparse bill, with the actual real peeling cost. -/
theorem P_pays_sparse {ι : Type*} (I : Finset ι) (s : ι → ℕ) {t m : ℕ}
    (ht : cutoff ≤ t) (hm : m ≤ t * delta t) (hhalf : ∀ i ∈ I, 2 * s i ≤ t)
    (htotal : ∑ i ∈ I, s i ≤ t) :
    (∑ i ∈ I, P (s i)) + ((m : ℝ) / cycleL t + cycleL t + 1) ≤ P t :=
  (add_le_add le_rfl (sparseCharge_le_real ht hm)).trans
    (P_half_split I s (two_le_cutoff.trans ht) hhalf htotal)

/- Application to actual long cycles and the separator of the residual graph. -/

section Graph

open SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- An edge finset represented by one simple cycle strictly longer than `L`. -/
def IsLongCycle (G : SimpleGraph V) (L : ℕ) (e : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ L < p.length ∧ p.edges.toFinset = e

theorem IsLongCycle.lt_card {G : SimpleGraph V} {L : ℕ} {e : Finset (Sym2 V)}
    (h : IsLongCycle G L e) : L < e.card := by
  obtain ⟨_, p, hp, hlen, rfl⟩ := h
  rwa [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]

/-- Residual graph after deleting the union of all the peeled edge sets. -/
def remainder (G : SimpleGraph V) (D : Finset (Finset (Sym2 V))) : SimpleGraph V :=
  G.deleteEdges (D.biUnion id : Finset (Sym2 V))

/-- An exhaustive peeling. The pieces are disjoint as edge sets (not as vertex sets). -/
structure CyclePeeling (G : SimpleGraph V) (L : ℕ) (D : Finset (Finset (Sym2 V))) : Prop where
  long : ∀ e ∈ D, IsLongCycle G L e
  disj : (D : Set (Finset (Sym2 V))).PairwiseDisjoint id
  short : ∀ (v : V) (p : (remainder G D).Walk v v), p.IsCycle → p.length ≤ L

variable [Fintype V]

/-- A nonempty induced subgraph of minimum degree at least `d`. -/
def HasDegreeCore (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ S : Set V, S.Nonempty ∧ ∀ v : S, d ≤ (G.induce S).degree v

/-- The no-core edge budget; no large-size assumption is needed here. -/
theorem card_edges_le_of_noCore (G : SimpleGraph V) {d : ℕ} (hno : ¬ HasDegreeCore G d) :
    G.edgeFinset.card ≤ Fintype.card V * d := by
  rw [Nat.mul_comm]
  exact le_of_not_gt (fun h ↦ hno (E184Aux.exists_induce_high_degree G h))

/-- A largest edge-disjoint packing of long cycles leaves only short cycles. -/
theorem exists_cyclePeeling (G : SimpleGraph V) (L : ℕ) : ∃ D, CyclePeeling G L D := by
  classical
  let Valid (D : Finset (Finset (Sym2 V))) : Prop :=
    (∀ e ∈ D, IsLongCycle G L e) ∧ (D : Set (Finset (Sym2 V))).PairwiseDisjoint id
  let choices := Finset.univ.filter Valid
  have mem (D) : D ∈ choices ↔ Valid D := by simp [choices]
  obtain ⟨D, hD, hmax⟩ := choices.exists_max_image Finset.card
    ⟨∅, (mem _).2 ⟨by simp, by simp⟩⟩
  obtain ⟨hlong, hd⟩ := (mem D).1 hD
  refine ⟨D, hlong, hd, fun v p hp ↦ ?_⟩
  by_contra! hlen
  let e := p.edges.toFinset
  have hle : remainder G D ≤ G := G.deleteEdges_le _
  have he : IsLongCycle G L e :=
    ⟨v, p.mapLe hle, hp.mapLe hle, by simpa using hlen, by simp [e]⟩
  have hsep : Disjoint e (D.biUnion id) := by
    refine Finset.disjoint_left.mpr fun x hx ↦ ?_
    have hmem := p.edges_subset_edgeSet (List.mem_toFinset.mp hx)
    rw [remainder, edgeSet_deleteEdges] at hmem
    exact hmem.2
  have hnot : e ∉ D := by
    intro heD
    obtain ⟨x, hx⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt he.lt_card)
    exact Finset.disjoint_left.mp hsep hx (Finset.mem_biUnion.mpr ⟨e, heD, hx⟩)
  have hins : Valid (insert e D) := by
    refine ⟨by simpa only [Finset.forall_mem_insert] using And.intro he hlong, ?_⟩
    rw [Finset.coe_insert]
    apply hd.insert
    intro f hf _
    exact hsep.mono_right (Finset.subset_biUnion_of_mem id hf)
  have := hmax (insert e D) ((mem _).2 hins)
  rw [Finset.card_insert_of_notMem hnot] at this
  omega

/-- Count the peeled pieces by disjointness of their actual cycle edges. -/
theorem CyclePeeling.card_mul_le {G : SimpleGraph V} {L : ℕ} {D : Finset (Finset (Sym2 V))}
    (h : CyclePeeling G L D) : D.card * L ≤ G.edgeFinset.card := by
  calc
    D.card * L = ∑ _e ∈ D, L := by simp
    _ ≤ ∑ e ∈ D, e.card := Finset.sum_le_sum fun e he ↦ (h.long e he).lt_card.le
    _ = (D.biUnion id).card := (Finset.card_biUnion h.disj).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨_, p, _, _, rfl⟩ := h.long e he
      exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp hxe))

/-- Sparse graph step as one interface: no core, exhaustive long-cycle peeling, balanced
separator in the residual graph, and a joint integer budget for the pieces and separator. -/
theorem exists_sparse_split (G : SimpleGraph V) (ht : cutoff ≤ Fintype.card V)
    (hno : ¬ HasDegreeCore G (delta (Fintype.card V))) :
    let t := Fintype.card V
    ∃ (D : Finset (Finset (Sym2 V))) (R : Finset V), CyclePeeling G (cycleL t) D ∧
      D.card ≤ t / 2 ^ (4 * j t) ∧ R.card ≤ cycleL t + 1 ∧ D.card + R.card ≤ t / (l t + 1) ^ 2 ∧
      ∀ C : ((remainder G D).induce (R : Set V)ᶜ).ConnectedComponent, 2 * C.supp.ncard ≤ t := by
  let t := Fintype.card V
  obtain ⟨D, hD⟩ := exists_cyclePeeling G (cycleL t)
  obtain ⟨R, hR, hcomp⟩ := E184Aux.exists_balanced_separator_of_cycle_length_le
    (remainder G D) (cycleL_pos t) hD.short
  have hm := card_edges_le_of_noCore G hno
  have hp := (Nat.le_div_iff_mul_le (cycleL_pos t)).2 hD.card_mul_le
  have hbudget := sparseCharge_le ht hm
  have hcharge : D.card + R.card ≤ t / (l t + 1) ^ 2 :=
    (Nat.add_le_add hp hR).trans (by simpa only [Nat.add_assoc] using hbudget)
  exact ⟨D, R, hD, pieces_le_of_mul_le ht hm hD.card_mul_le, hR, hcharge, hcomp⟩

end Graph

end Erdos184.EG.Scales
