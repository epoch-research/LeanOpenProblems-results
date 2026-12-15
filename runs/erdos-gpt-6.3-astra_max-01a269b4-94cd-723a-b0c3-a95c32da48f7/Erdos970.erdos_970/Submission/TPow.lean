import Submission.TDef
import Submission.PrEst

/-!
# Prime mass and power weights on the sieve tree

Fixed positive-width intervals in `log p / t` carry a positive reciprocal
prime mass. In contrast, a sufficiently high power of `log p / log z`
has small total reciprocal mass below `z`, uniformly in the cutoff. This
second estimate is useful when `log z / t` is small, as then the change
from `t` to `t - log p` affects the power weight by a bounded factor.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter Topology

/-- The main term in the reciprocal prime sum is `log b - log a`,
independent of the scale. Take half this amount to allow for the error. -/
theorem prime_mass : PrimeMass := by
  intro a b ha hab
  obtain ⟨C, _, hm⟩ := PrEst.reciprocal_pr
  let d := (log b - log a) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr (log_lt_log ha hab))
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (C / (d*a))] with t ht htC
  have hat := mul_pos ha ht
  have h := (abs_le.mp (hm (exp (a*t)) (exp (b*t)) (one_lt_exp_iff.mpr hat)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab.le ht.le)))).1
  rw [log_exp, log_exp, log_mul (ha.trans hab).ne' ht.ne', log_mul ha.ne' ht.ne'] at h
  have hc : C / (a*t) ≤ d := by
    rw [div_le_iff₀ hat, ← mul_assoc, mul_comm _ t]
    exact (div_le_iff₀ (mul_pos hd ha)).mp htC
  dsimp only [d] at hc ⊢
  linarith only [h, hc]

/-- A summand of the normalized logarithmic moment; `u` will be `log z`. -/
private def moment (u : ℝ) (k p : ℕ) : ℝ := (log p / u)^k / p

private lemma moment_nonneg {u : ℝ} {k p : ℕ} (hu : 0 ≤ u) (hp : p.Prime) :
    0 ≤ moment u k p := by
  have hl : 0 ≤ log p := log_nonneg (Nat.one_le_cast.mpr hp.one_le)
  unfold moment
  positivity

/-- Reserve one power of the logarithm for Mertens; the remaining powers
are bounded by their value at the upper endpoint. -/
private lemma scaled_moment_le {u r c a : ℝ} {n : ℕ} (hu : 0 < u) (hc : r^n ≤ c) :
    u * (∑ p ∈ pr a (exp (r*u)), moment u (n+1) p) ≤
      c * (∑ p ∈ pr a (exp (r*u)), log p / (p:ℝ)) := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hpp, _, hpu⟩ := mem_pr.mp hp
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hpp.pos
  have hl : 0 ≤ log p := log_nonneg (Nat.one_le_cast.mpr hpp.one_le)
  have hr : log p / u ≤ r := (div_le_iff₀ hu).mpr ((log_le_iff_le_exp hp0).mpr hpu)
  calc
    _ = (log p / u)^n * (log p / p) := by
      unfold moment
      rw [pow_succ]
      field_simp
    _ ≤ c * (log p / p) := mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (div_nonneg hl hu.le) hr n).trans hc) (div_nonneg hl hp0.le)

/-- For large cutoffs we may include the endpoint. Split at `31u/32` on
the log scale. The last slice has little Mertens mass, and in the initial
slice the extra `n` powers save a factor of at least 32. -/
private lemma large_moment : ∃ U : ℝ, ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, U ≤ u →
    (∑ p ∈ pr 0 (exp u), moment u (n+1) p) ≤ 1/8 := by
  obtain ⟨C, hC, hm⟩ := mert
  refine ⟨64*C, ?_⟩
  have hq : Tendsto (fun n : ℕ ↦ (31/32 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [hq.eventually_lt_const (show (0:ℝ) < 1/32 by norm_num)] with n hn
  intro u hu
  have hu0 : 0 < u := by linarith only [hC, hu]
  let v := 31/32 * u
  have hv : 0 ≤ v := by unfold v; positivity
  have hvu : exp v ≤ exp u := exp_le_exp.mpr (by unfold v; linarith only [hu0])
  have hlo : u * (∑ p ∈ pr 0 (exp v), moment u (n+1) p) ≤
      (1/32) * (∑ p ∈ pr 0 (exp v), log p / (p:ℝ)) := scaled_moment_le hu0 hn.le
  have hhi := scaled_moment_le (r := 1) (n := n) (a := exp v) (c := 1) hu0 (by simp)
  simp only [one_mul] at hhi
  have hs := PrEst.sum_pr_split (fun p ↦ log p / (p:ℝ)) (exp_pos _).le hvu
  rw [← PrEst.sum_pr_split (moment u (n+1)) (exp_pos _).le hvu,
    ← mul_le_mul_iff_right₀ hu0, mul_add]
  linarith only [hlo, hhi, hs, (abs_le.mp (hm v hv)).1, (abs_le.mp (hm u hu0.le)).2,
    show v = 31/32 * u from rfl, hu, hu0]

/-- The strict inequality `p < z` is essential for bounded cutoffs:
now each term is geometric with ratio strictly less than one. -/
private lemma fixed_moment (z : ℕ) (hz : 2 ≤ z) : ∀ᶠ n : ℕ in atTop,
    (∑ p ∈ Nat.primesBelow z, moment (log z) (n+1) p) ≤ 1/8 := by
  have hu : 0 < log z := log_pos (Nat.one_lt_cast.mpr hz)
  have h : Tendsto (fun n : ℕ ↦ ∑ p ∈ Nat.primesBelow z, moment (log z) (n+1) p)
      atTop (𝓝 0) := by
    have hp : ∀ p ∈ Nat.primesBelow z, Tendsto (fun n : ℕ ↦ moment (log z) (n+1) p)
        atTop (𝓝 0) := by
      intro p hp
      obtain ⟨hpz, hpp⟩ := Nat.mem_primesBelow.mp hp
      have hl : 0 ≤ log p := log_nonneg (Nat.one_le_cast.mpr hpp.one_le)
      have hlt : log p < log z := log_lt_log (Nat.cast_pos.mpr hpp.pos) (Nat.cast_lt.mpr hpz)
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hl hu.le)
        ((div_lt_one hu).mpr hlt)
      simpa only [moment, pow_succ, zero_mul, zero_div] using
        (hpow.mul_const (log p / log z)).div_const (p:ℝ)
    simpa only [sum_const_zero] using tendsto_finsetSum (Nat.primesBelow z) hp
  exact (h.eventually_lt_const (by norm_num : (0:ℝ) < 1/8)).mono fun _ hn ↦ hn.le

/-- Take a common exponent for the large range and the finitely many
remaining integer cutoffs. -/
private lemma small_moment : ∃ k : ℕ, 1 ≤ k ∧ ∀ z : ℕ, 2 ≤ z →
    (∑ p ∈ Nat.primesBelow z, moment (log z) k p) ≤ 1/8 := by
  obtain ⟨U, hU⟩ := large_moment
  let S : Finset ℕ := Ico 2 ⌈exp U⌉₊
  have hS : ∀ᶠ n : ℕ in atTop, ∀ z ∈ S,
      (∑ p ∈ Nat.primesBelow z, moment (log z) (n+1) p) ≤ 1/8 :=
    (eventually_all_finset S).mpr fun z hz ↦ fixed_moment z (mem_Ico.mp hz).1
  obtain ⟨n, hn, hn'⟩ := (hU.and hS).exists
  refine ⟨n+1, Nat.succ_pos n, ?_⟩
  intro z hz
  have hz0 : 0 < (z:ℝ) := Nat.cast_pos.mpr (by omega)
  rcases lt_or_ge (log z) U with h | h
  · have hzU : z < ⌈exp U⌉₊ := Nat.lt_ceil.mpr ((log_lt_iff_lt_exp hz0).mp h)
    exact hn' z (mem_Ico.mpr ⟨hz, hzU⟩)
  · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (hn (log z) h)
    · intro p hp
      obtain ⟨hpz, hpp⟩ := Nat.mem_primesBelow.mp hp
      rw [exp_log hz0]
      exact mem_pr.mpr ⟨hpp, Nat.cast_pos.mpr hpp.pos, Nat.cast_le.mpr hpz.le⟩
    · intro p hp _
      exact moment_nonneg (log_pos (Nat.one_lt_cast.mpr hz)).le (mem_pr.mp hp).1

/-- Factor each term into the parent weight, the prime moment, and the
cost of shortening the residual interval. The child filter can only
decrease the moment sum. -/
private lemma up_pow_bound {k : ℕ} {b : Bool} {t E : ℝ} {z : ℕ}
    (h : Live b t z)
    (hm : (∑ p ∈ Nat.primesBelow z, moment (log z) k p) ≤ 1/8)
    (hE : 0 ≤ E) (hscale : ∀ p ∈ kids b t z, (t / (t-log p))^(k+2) ≤ E) :
    up (powW k) b t z ≤ E * powW k b t z / 8 := by
  have ht := h.pos
  have hu := h.log_pos
  have hW : 0 ≤ powW k b t z := by unfold powW; positivity
  have hkids : (∑ p ∈ kids b t z, moment (log z) k p) ≤ 1/8 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) hm
    intro p hp _
    exact moment_nonneg hu.le (Nat.mem_primesBelow.mp hp).2
  calc
    _ ≤ E * powW k b t z * (∑ p ∈ kids b t z, moment (log z) k p) := by
      rw [up, mul_sum]
      refine sum_le_sum fun p hp ↦ ?_
      have hp' := (mem_kids.mp hp).2.1
      have ht' : 0 < t - log p := (half_pos ht).trans_le (h.child_half hp)
      calc
        _ = (t / (t-log p))^(k+2) * powW k b t z * moment (log z) k p := by
          unfold powW moment
          rw [pow_add]
          simp only [div_pow]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hscale p hp) hW) (moment_nonneg hu.le hp')
    _ ≤ E * powW k b t z * (1/8) := mul_le_mul_of_nonneg_left hkids (mul_nonneg hE hW)
    _ = E * powW k b t z / 8 := by ring

/-- After fixing the power, choose the small-ratio range so that the
cost of shortening the interval is at most two. -/
private lemma exists_scale (k : ℕ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 0.1 ∧ (1 / (1-a))^(k+2) ≤ 2 := by
  have hc : ContinuousAt (fun x : ℝ ↦ (1 / (1-x))^(k+2)) 0 := by
    fun_prop (disch := norm_num)
  have ev : ∀ᶠ x : ℝ in 𝓝 0, (1 / (1-x))^(k+2) < 2 :=
    hc.tendsto.eventually_lt_const (by norm_num)
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hb := eventually_lt_nhds (show (0:ℝ) < 0.1 by norm_num)
  obtain ⟨a, ha, ha', he⟩ := (hp.and (eventually_nhdsWithin_of_eventually_nhds (hb.and ev))).exists
  exact ⟨a, ha, ha'.le, he.le⟩

/-- Every child has at least half the parent's logarithmic length, giving
a global bound. When `log z ≤ a*t` the length loss is much smaller, so
the moment estimate gives a contraction. -/
theorem pow_small : PowSmall := by
  obtain ⟨k, hk, hm⟩ := small_moment
  obtain ⟨a, ha, ha1, ha2⟩ := exists_scale k
  have hK : 1 ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num)
  refine ⟨k, hk, a, (2:ℝ)^(k+2), ha, ha1, hK, ?_⟩
  intro b t z h
  have ht := h.pos
  have hs : ∀ p ∈ kids b t z, 0 < t - log p :=
    fun _ hp ↦ (half_pos ht).trans_le (h.child_half hp)
  constructor
  · have hu := h.log_pos
    have hW : 0 ≤ powW k b t z := by unfold powW; positivity
    have hK0 := zero_le_one.trans hK
    refine le_trans (up_pow_bound h (hm z h.hz) hK0 ?_)
      (div_le_self (mul_nonneg hK0 hW) (by norm_num))
    intro p hp
    apply pow_le_pow_left₀ (div_nonneg ht.le (hs p hp).le)
    rw [div_le_iff₀ (hs p hp)]
    linarith only [h.child_half hp]
  · intro hsmall
    have hscale : ∀ p ∈ kids b t z, (t / (t-log p))^(k+2) ≤ 2 := by
      intro p hp
      obtain ⟨hpz, hpp, _⟩ := mem_kids.mp hp
      have hl : log p < log z := log_lt_log (Nat.cast_pos.mpr hpp.pos) (Nat.cast_lt.mpr hpz)
      refine (pow_le_pow_left₀ (div_nonneg ht.le (hs p hp).le) ?_ (k+2)).trans ha2
      rw [div_le_div_iff₀ (hs p hp) (show 0 < 1-a by linarith only [ha1])]
      linarith only [hl, hsmall]
    exact (up_pow_bound h (hm z h.hz) (by norm_num) hscale).trans_eq (by ring)

end E970.Tree
