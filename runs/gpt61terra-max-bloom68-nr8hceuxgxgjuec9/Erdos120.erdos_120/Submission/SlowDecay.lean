import Mathlib
import Submission.Spec

/-!
# A slow-decay case of Erdős 120

For `pⱼ = q/2^j`, choose a tail index `Nⱼ ≥ j` after which each
relative gap is smaller than `pⱼ/100`.  Choose periods `Tⱼ = 1/Mⱼ` with
`2Tⱼ < f(Nⱼ)/(2(j+1))`, strictly decreasing to zero.  Remove the finitely many holes
`(k/Mⱼ, (k+pⱼ)/Mⱼ)` needed near `[0,1]`, and their reflections `x ↦ 1-x`.
At level `j` their total measure is at most `6pⱼ`, hence the whole open set
has measure at most `12q`.

At every nonzero dilation and anchor in `[0,1]`, a late point of the pattern
falls inside one of these holes: the first point below the far endpoint cannot
jump across it.  Reflections treat negative dilations.  The tail can be made
arbitrarily late, and the complement of the holes inside `[0,1]` is a compact
witness of arbitrarily nearly full measure.  In fact, monotonicity is not
needed: only positivity, convergence to zero, and the ratio limit are used.

This file proves a known special case, not the general conjecture.  It uses the
definition `Erdos120For`, but not either unproved statement in `Submission.Spec`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory Filter Topology
open scoped ENNReal BigOperators

namespace Erdos120.SlowDecay

noncomputable section

/-- Convergence of the ratio to one makes all sufficiently late relative
successive gaps small. -/
theorem eventually_small_relative_gaps (f : ℕ → ℝ) (hpos : ∀ n, 0 < f n)
    (hratio : Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, f n - f (n + 1) < δ * f n := by
  have hlt : 1 - δ < (1 : ℝ) := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hratio).1 _ hlt)
  refine ⟨N, fun n hn => ?_⟩
  have hn' := (lt_div_iff₀ (hpos n)).mp (hN n hn)
  nlinarith

/-- A relative gap below `p/10` is narrower than a hole of width `p*T`
when the later point is below `2*T` and `p ≤ 1`. -/
theorem gap_lt_hole_width {p T X Y : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hXY : Y ≤ X) (hgap : X - Y < (p / 10) * X)
    (hY : Y < 2 * T) : X - Y < p * T := by
  have hgap0 : 0 ≤ X - Y := sub_nonneg.mpr hXY
  have hpGap : p * (X - Y) ≤ X - Y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) hgap0]
  have hpY : p * Y < 2 * p * T := by
    have h := mul_lt_mul_of_pos_left hY hp
    nlinarith
  nlinarith

/-- An eventually relatively fine null sequence cannot jump across
an interval whose width is `p*T`, provided its upper endpoint is below `2*T`.
The index can be chosen in the tail beginning at `N`. -/
theorem sequence_hits_interval (f : ℕ → ℝ)
    (hzero : Tendsto f atTop (𝓝 0))
    {N : ℕ} {p T a u v : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hT : 0 < T) (ha : 0 < a)
    (hu : 0 ≤ u) (hwidth : v - u = p * T) (hv : v < 2 * T)
    (hstart : v ≤ a * f N)
    (hgap : ∀ n ≥ N, f n - f (n + 1) < (p / 10) * f n) :
    ∃ n ≥ N, u < a * f n ∧ a * f n < v := by
  classical
  have hvpos : 0 < v := by nlinarith [mul_pos hp hT]
  have hscaled : Tendsto (fun n => a * f n) atTop (𝓝 0) := by
    simpa using hzero.const_mul a
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hscaled).2 v hvpos)
  have hex : ∃ m : ℕ, a * f (N + m) < v := by
    refine ⟨M, hM (N + M) ?_⟩
    omega
  have hmval : a * f (N + Nat.find hex) < v := Nat.find_spec hex
  have hmne : Nat.find hex ≠ 0 := by
    intro h
    rw [h, Nat.add_zero] at hmval
    linarith
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hmne
  have hrlt : r < Nat.find hex := by omega
  have hprev : v ≤ a * f (N + r) := le_of_not_gt (Nat.find_min hex hrlt)
  have hnext : a * f (N + r + 1) < v := by simpa [hr, Nat.succ_eq_add_one, Nat.add_assoc] using hmval
  have hle : a * f (N + r + 1) ≤ a * f (N + r) :=
    le_of_lt (lt_of_lt_of_le hnext hprev)
  have hgap' : a * f (N + r) - a * f (N + r + 1) <
      (p / 10) * (a * f (N + r)) := by
    have h := mul_lt_mul_of_pos_left (hgap (N + r) (by omega)) ha
    nlinarith
  have hsmall := gap_lt_hole_width hp hp1 hle hgap' (lt_trans hnext hv)
  refine ⟨N + r + 1, by omega, ?_, hnext⟩
  linarith

/-- Left endpoint of a periodic hole for the reciprocal lattice `1/M`. -/
def leftEnd (M k : ℕ) : ℝ := (k : ℝ) / (M : ℝ)

/-- Right endpoint of the same hole, of relative width `p`. -/
def rightEnd (M : ℕ) (p : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + p) / (M : ℝ)

/-- A hole and its reflection about the centre of `[0,1]`. -/
def holePair (M : ℕ) (p : ℝ) (k : ℕ) : Set ℝ :=
  Ioo (leftEnd M k) (rightEnd M p k) ∪
    Ioo (1 - rightEnd M p k) (1 - leftEnd M k)

/-- The finitely many holes needed to trap anchors in `[0,1]`. -/
def holes (M : ℕ) (p : ℝ) : Set ℝ :=
  ⋃ k ∈ Finset.range (M + 2), holePair M p k

theorem holes_isOpen (M : ℕ) (p : ℝ) : IsOpen (holes M p) := by
  unfold holes holePair
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo.union isOpen_Ioo

/-- The two reflected intervals at a lattice point each have length `p/M`. -/
theorem volume_holePair_le (M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp : 0 ≤ p) (k : ℕ) :
    volume (holePair M p k) ≤ ENNReal.ofReal (2 * (p / (M : ℝ))) := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hwidth : rightEnd M p k - leftEnd M k = p / (M : ℝ) := by
    simp only [leftEnd, rightEnd, div_eq_mul_inv]
    ring
  have hreflect : (1 - leftEnd M k) - (1 - rightEnd M p k) = p / (M : ℝ) := by
    linarith [hwidth]
  calc
    volume (holePair M p k) ≤ volume (Ioo (leftEnd M k) (rightEnd M p k)) +
        volume (Ioo (1 - rightEnd M p k) (1 - leftEnd M k)) := measure_union_le _ _
    _ = ENNReal.ofReal (p / (M : ℝ)) + ENNReal.ofReal (p / (M : ℝ)) := by
      rw [Real.volume_Ioo, Real.volume_Ioo, hwidth, hreflect]
    _ = ENNReal.ofReal (2 * (p / (M : ℝ))) := by
      rw [show 2 * (p / (M : ℝ)) = p / (M : ℝ) + p / (M : ℝ) by ring,
        ENNReal.ofReal_add (div_nonneg hp hMr.le) (div_nonneg hp hMr.le)]

/-- The measure bound is uniform in the period: there are at most `M+2`
interval pairs and each pair has total length `2p/M`. -/
theorem volume_holes_le (M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp : 0 ≤ p) :
    volume (holes M p) ≤ ENNReal.ofReal (6 * p) := by
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : 0 < (M : ℝ) := lt_of_lt_of_le zero_lt_one hMr
  have hpdiv : p / (M : ℝ) ≤ p := div_le_self hp hMr
  have hmul : (M : ℝ) * (p / (M : ℝ)) = p := by field_simp
  have hbound : ((M + 2 : ℕ) : ℝ) * (2 * (p / (M : ℝ))) ≤ 6 * p := by
    push_cast
    nlinarith
  calc
    volume (holes M p) ≤ ∑ k ∈ Finset.range (M + 2), volume (holePair M p k) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range (M + 2), ENNReal.ofReal (2 * (p / (M : ℝ))) :=
      Finset.sum_le_sum fun k _ => volume_holePair_le M p hM hp k
    _ = ENNReal.ofReal (((M + 2 : ℕ) : ℝ) * (2 * (p / (M : ℝ)))) := by
      symm
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (6 * p) := ENNReal.ofReal_le_ofReal hbound

/-- Every anchor in `[0,1]` has a complete forward hole less than `2/M`
away, with the prescribed width. -/
theorem exists_near_hole (M : ℕ) (p b : ℝ) (hM : 1 ≤ M)
    (hp1 : p < 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∃ k ∈ Finset.range (M + 2),
      b < leftEnd M k ∧ rightEnd M p k - b < 2 / (M : ℝ) ∧
      rightEnd M p k - leftEnd M k = p / (M : ℝ) := by
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : 0 < (M : ℝ) := lt_of_lt_of_le zero_lt_one hMr
  let k : ℕ := ⌊b * (M : ℝ)⌋₊ + 1
  have hfloor := Nat.floor_le (mul_nonneg hb.1 hMpos.le)
  have hceil := Nat.lt_floor_add_one (b * (M : ℝ))
  have hbM : b * (M : ℝ) ≤ (M : ℝ) := by nlinarith [hb.2]
  have hfloorM : ⌊b * (M : ℝ)⌋₊ ≤ M := by
    exact_mod_cast (hfloor.trans hbM)
  have hk : k ∈ Finset.range (M + 2) := by
    simp only [Finset.mem_range, k]
    omega
  have hleft : b < leftEnd M k := by
    rw [leftEnd, lt_div_iff₀ hMpos]
    dsimp [k]
    push_cast
    exact hceil
  have hmul : (b + 2 / (M : ℝ)) * (M : ℝ) = b * (M : ℝ) + 2 := by
    field_simp
  have hright : rightEnd M p k < b + 2 / (M : ℝ) := by
    rw [rightEnd, div_lt_iff₀ hMpos, hmul]
    dsimp [k]
    push_cast
    linarith
  have hwidth : rightEnd M p k - leftEnd M k = p / (M : ℝ) := by
    simp only [rightEnd, leftEnd, div_eq_mul_inv]
    ring
  exact ⟨k, hk, hleft, by linarith, hwidth⟩

/-- The family of holes is invariant under reflection about `1/2`. -/
theorem holes_reflect {M : ℕ} {p x : ℝ} (hx : x ∈ holes M p) :
    1 - x ∈ holes M p := by
  simp only [holes, holePair, mem_iUnion, mem_union, mem_Ioo] at hx ⊢
  obtain ⟨k, hk, hx | hx⟩ := hx
  · refine ⟨k, hk, Or.inr ⟨?_, ?_⟩⟩ <;> linarith
  · refine ⟨k, hk, Or.inl ⟨?_, ?_⟩⟩ <;> linarith

/-- At a scale where the first tail point exceeds `2/M`, the forward
periodic holes trap every positive dilation and every anchor in `[0,1]`. -/
theorem positive_scale_hits (f : ℕ → ℝ)
    (hzero : Tendsto f atTop (𝓝 0))
    {N M : ℕ} {p a b : ℝ} (hM : 1 ≤ M) (hp : 0 < p) (hp1 : p < 1)
    (ha : 0 < a) (hb : b ∈ Icc (0 : ℝ) 1)
    (hstart : 2 / (M : ℝ) ≤ a * f N)
    (hgap : ∀ n ≥ N, f n - f (n + 1) < (p / 10) * f n) :
    ∃ n ≥ N, b + a * f n ∈ holes M p := by
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  obtain ⟨k, hk, hleft, hright, hwidth⟩ := exists_near_hole M p b hM hp1 hb
  have hT : 0 < 1 / (M : ℝ) := by positivity
  have hu : 0 ≤ leftEnd M k - b := by linarith
  have hwidth' : (rightEnd M p k - b) - (leftEnd M k - b) = p * (1 / (M : ℝ)) := by
    calc
      _ = rightEnd M p k - leftEnd M k := by ring
      _ = p / (M : ℝ) := hwidth
      _ = p * (1 / (M : ℝ)) := by ring
  have hv : rightEnd M p k - b < 2 * (1 / (M : ℝ)) := by
    convert hright using 1; ring
  have hstart' : rightEnd M p k - b ≤ a * f N := by linarith
  obtain ⟨n, hn, hnl, hnr⟩ := sequence_hits_interval f hzero
    hp hp1.le hT ha hu hwidth' hv hstart' hgap
  refine ⟨n, hn, ?_⟩
  simp only [holes, mem_iUnion, holePair, mem_union, mem_Ioo]
  refine ⟨k, hk, Or.inl ⟨?_, ?_⟩⟩ <;> linarith

/-- The same holes trap both signs of the scale. -/
theorem signed_scale_hits (f : ℕ → ℝ)
    (hzero : Tendsto f atTop (𝓝 0))
    {N M : ℕ} {p a b : ℝ} (hM : 1 ≤ M) (hp : 0 < p) (hp1 : p < 1)
    (ha : a ≠ 0) (hb : b ∈ Icc (0 : ℝ) 1)
    (hstart : 2 / (M : ℝ) ≤ |a| * f N)
    (hgap : ∀ n ≥ N, f n - f (n + 1) < (p / 10) * f n) :
    ∃ n ≥ N, b + a * f n ∈ holes M p := by
  rcases lt_or_gt_of_ne ha with haneg | hapos
  · have hb' : 1 - b ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hb.1, hb.2]
    have hstart' : 2 / (M : ℝ) ≤ (-a) * f N := by simpa [abs_of_neg haneg] using hstart
    obtain ⟨n, hn, hh⟩ := positive_scale_hits f hzero hM hp hp1
      (neg_pos.mpr haneg) hb' hstart' hgap
    refine ⟨n, hn, ?_⟩
    have href := holes_reflect hh
    have heq : 1 - (1 - b + -a * f n) = b + a * f n := by ring
    rwa [heq] at href
  · have hstart' : 2 / (M : ℝ) ≤ a * f N := by simpa [abs_of_pos hapos] using hstart
    exact positive_scale_hits f hzero hM hp hp1 hapos hb hstart' hgap

/-- The geometric budget used by the periodic construction. -/
theorem geometric_budget {q : ℝ} (hq : 0 ≤ q) :
    (∑' j : ℕ, ENNReal.ofReal (6 * (q * (1 / 2 : ℝ) ^ j))) =
      ENNReal.ofReal (12 * q) := by
  have hterm (j : ℕ) : ENNReal.ofReal (6 * (q * (1 / 2 : ℝ) ^ j)) =
      ENNReal.ofReal (6 * q) * (2⁻¹ : ℝ≥0∞) ^ j := by
    rw [show 6 * (q * (1 / 2 : ℝ) ^ j) = (6 * q) * (1 / 2 : ℝ) ^ j by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    congr 1
    norm_num [ENNReal.ofReal_div_of_pos]
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  conv_rhs =>
    rw [show 12 * q = (6 * q) * 2 by ring, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_ofNat]

/-- Choose an explicit schedule of relative widths and decreasing periods.
The widths are `q/2^j`, the gaps are below one hundredth of the width,
and the periods tend strictly down to zero. -/
theorem exists_periodic_schedule (f : ℕ → ℝ)
    (hpos : ∀ n, 0 < f n)
    (hratio : Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 1))
    {q : ℝ} (hq : 0 < q) :
    ∃ N M : ℕ → ℕ,
      (∀ j, j ≤ N j) ∧
      (∀ j, ∀ n ≥ N j,
        f n - f (n + 1) < (q * (1 / 2 : ℝ) ^ j / 100) * f n) ∧
      (∀ j, 1 ≤ M j) ∧
      StrictAnti (fun j => 1 / (M j : ℝ)) ∧
      Tendsto (fun j => 1 / (M j : ℝ)) atTop (𝓝 0) ∧
      (∀ j, 2 / (M j : ℝ) < (1 / (2 * ((j : ℝ) + 1))) * f (N j)) := by
  classical
  let p : ℕ → ℝ := fun j => q * (1 / 2 : ℝ) ^ j
  have hp (j : ℕ) : 0 < p j := by dsimp [p]; positivity
  have hNexist : ∀ j, ∃ N : ℕ, ∀ n ≥ N,
      f n - f (n + 1) < (p j / 100) * f n := by
    intro j
    exact eventually_small_relative_gaps f hpos hratio (by have := hp j; positivity)
  choose N₀ hN₀ using hNexist
  let N : ℕ → ℕ := fun j => max j (N₀ j)
  have hN (j : ℕ) : ∀ n ≥ N j,
      f n - f (n + 1) < (p j / 100) * f n := by
    intro n hn
    exact hN₀ j n ((Nat.le_max_right _ _).trans hn)
  have hMexist : ∀ j : ℕ, ∃ M : ℕ, 1 ≤ M ∧
      2 / (M : ℝ) < (1 / (2 * ((j : ℝ) + 1))) * f (N j) := by
    intro j
    let d : ℝ := (1 / (2 * ((j : ℝ) + 1))) * f (N j)
    have hd : 0 < d := by
      have hfpos := hpos (N j)
      dsimp [d]
      positivity
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hd)
    refine ⟨m + 1, by omega, ?_⟩
    have hm' : 2 * (1 / ((m : ℝ) + 1)) < d := by linarith
    push_cast
    change 2 / ((m : ℝ) + 1) < d
    convert hm' using 1; ring
  choose M₀ hM₀ using hMexist
  -- Cumulative sums retain every scale bound while making periods strictly decrease.
  let M : ℕ → ℕ := fun j => ∑ i ∈ Finset.range (j + 1), M₀ i
  have hMge (j : ℕ) : M₀ j ≤ M j := by
    dsimp [M]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self j))
  have hMpos (j : ℕ) : 1 ≤ M j := (hM₀ j).1.trans (hMge j)
  have hMstep (j : ℕ) : M j < M (j + 1) := by
    change (∑ i ∈ Finset.range (j + 1), M₀ i) <
      (∑ i ∈ Finset.range ((j + 1) + 1), M₀ i)
    conv_rhs => rw [Finset.sum_range_succ]
    have hh := (hM₀ (j + 1)).1
    omega
  have hMmono : StrictMono M := strictMono_nat_of_lt_succ hMstep
  have hTanti : StrictAnti (fun j => 1 / (M j : ℝ)) := by
    intro i j hij
    apply one_div_lt_one_div_of_lt
    · exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hMpos i))
    · exact_mod_cast hMmono hij
  have hTlim : Tendsto (fun j => 1 / (M j : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hMmono.tendsto_atTop
  have hsize (j : ℕ) :
      2 / (M j : ℝ) < (1 / (2 * ((j : ℝ) + 1))) * f (N j) := by
    apply lt_of_le_of_lt _ (hM₀ j).2
    apply div_le_div_of_nonneg_left (by norm_num)
    · exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hM₀ j).1)
    · exact_mod_cast hMge j
  exact ⟨N, M, fun j => Nat.le_max_left _ _, hN, hMpos, hTanti, hTlim, hsize⟩

/-- For any small `q`, there is an open family of symmetric periodic holes
of measure at most `12q`.  It traps every nonzero scale, every anchor in the
unit interval, and arbitrarily late terms of the sequence. -/
theorem exists_open_periodic_trap (f : ℕ → ℝ)
    (hpos : ∀ n, 0 < f n) (hzero : Tendsto f atTop (𝓝 0))
    (hratio : Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 1))
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∃ G : Set ℝ, IsOpen G ∧ volume G ≤ ENNReal.ofReal (12 * q) ∧
      ∀ a b : ℝ, a ≠ 0 → b ∈ Icc (0 : ℝ) 1 →
        ∀ m : ℕ, ∃ n ≥ m, b + a * f n ∈ G := by
  classical
  let p : ℕ → ℝ := fun j => q * (1 / 2 : ℝ) ^ j
  have hp (j : ℕ) : 0 < p j := by dsimp [p]; positivity
  have hp1 (j : ℕ) : p j < 1 := by
    have hpow : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hle : p j ≤ q := by
      dsimp [p]
      nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hpow)]
    exact lt_of_le_of_lt hle hq1
  obtain ⟨N, M, hNge, hN, hMpos, _, _, hMsize⟩ :=
    exists_periodic_schedule f hpos hratio hq
  have hN10 (j : ℕ) : ∀ n ≥ N j,
      f n - f (n + 1) < (p j / 10) * f n := by
    intro n hn
    apply lt_of_lt_of_le (hN j n hn)
    exact mul_le_mul_of_nonneg_right (by have := hp j; linarith) (hpos n).le
  let G : Set ℝ := ⋃ j, holes (M j) (p j)
  have hGopen : IsOpen G := isOpen_iUnion fun j => holes_isOpen (M j) (p j)
  have hGvol : volume G ≤ ENNReal.ofReal (12 * q) := by
    calc
      volume G ≤ ∑' j, volume (holes (M j) (p j)) := measure_iUnion_le _
      _ ≤ ∑' j, ENNReal.ofReal (6 * p j) :=
        ENNReal.tsum_le_tsum fun j => volume_holes_le (M j) (p j) (hMpos j) (hp j).le
      _ = ENNReal.ofReal (12 * q) := geometric_budget hq.le
  refine ⟨G, hGopen, hGvol, ?_⟩
  intro a b ha hb m
  have habs : 0 < |a| := abs_pos.mpr ha
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt habs
  let j : ℕ := max m r
  have hjr : r ≤ j := Nat.le_max_right _ _
  have hjm : m ≤ j := Nat.le_max_left _ _
  have hden : ((r : ℝ) + 1) ≤ ((j : ℝ) + 1) := by exact_mod_cast (Nat.add_le_add_right hjr 1)
  have hrec : 1 / ((j : ℝ) + 1) ≤ 1 / ((r : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hden
  have hreclt : 1 / ((j : ℝ) + 1) < |a| := lt_of_le_of_lt hrec hr
  have hstart : 2 / (M j : ℝ) ≤ |a| * f (N j) := by
    apply le_of_lt
    apply lt_trans (hMsize j)
    have hrec2 : 1 / (2 * ((j : ℝ) + 1)) < |a| := by
      apply lt_of_le_of_lt _ hreclt
      apply one_div_le_one_div_of_le (by positivity)
      have hjnonneg : 0 ≤ (j : ℝ) := by positivity
      nlinarith
    have hs := mul_lt_mul_of_pos_right hrec2 (hpos (N j))
    simpa [mul_comm] using hs
  obtain ⟨n, hn, hh⟩ := signed_scale_hits f hzero
    (hMpos j) (hp j) (hp1 j) ha hb hstart (hN10 j)
  refine ⟨n, hjm.trans ((hNge j).trans hn), ?_⟩
  exact mem_iUnion.mpr ⟨j, hh⟩

/-- A quantitative compact witness: the removed subset of `[0,1]` can have
arbitrarily small measure.  No monotonicity assumption is needed. -/
theorem exists_compact_witness (f : ℕ → ℝ)
    (hpos : ∀ n, 0 < f n) (hzero : Tendsto f atTop (𝓝 0))
    (hratio : Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Icc (0 : ℝ) 1 ∧
      volume (Icc (0 : ℝ) 1 \ K) < ENNReal.ofReal ε ∧ 0 < volume K ∧
      ∀ a b : ℝ, a ≠ 0 → ¬ (fun x => a * x + b) '' range f ⊆ K := by
  let q : ℝ := min (1 / 48) (ε / 48)
  have hq : 0 < q := by dsimp [q]; exact lt_min (by norm_num) (by positivity)
  have hq48 : q ≤ 1 / 48 := min_le_left _ _
  have hqε : q ≤ ε / 48 := min_le_right _ _
  have hq1 : q < 1 := by linarith
  have hbudget1 : 12 * q < 1 := by linarith
  have hbudgetε : 12 * q < ε := by linarith
  obtain ⟨G, hGopen, hGvol, hGtrap⟩ := exists_open_periodic_trap f hpos hzero hratio hq hq1
  have hGε : volume G < ENNReal.ofReal ε :=
    hGvol.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 hbudgetε)
  have hunit : volume (Icc (0 : ℝ) 1) = 1 := by rw [Real.volume_Icc]; norm_num
  have hGunit : volume G < volume (Icc (0 : ℝ) 1) := by
    rw [hunit]
    apply hGvol.trans_lt
    simpa only [ENNReal.ofReal_one] using
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 hbudget1)
  let K : Set ℝ := Icc (0 : ℝ) 1 \ G
  have hKcompact : IsCompact K := isCompact_Icc.diff hGopen
  have hKpos : 0 < volume K := by
    exact lt_of_lt_of_le (tsub_pos_iff_lt.mpr hGunit) le_measure_sdiff
  have hremoved : Icc (0 : ℝ) 1 \ K ⊆ G := by
    intro x hx
    by_contra hnot
    exact hx.2 ⟨hx.1, hnot⟩
  refine ⟨K, hKcompact, sdiff_subset, (measure_mono hremoved).trans_lt hGε, hKpos, ?_⟩
  intro a b ha hcopy
  have hseq (n : ℕ) : a * f n + b ∈ K :=
    hcopy (mem_image_of_mem _ (mem_range_self n))
  have htend : Tendsto (fun n => a * f n + b) atTop (𝓝 b) := by
    simpa using (hzero.const_mul a).add_const b
  have hb : b ∈ Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto htend (Eventually.of_forall fun n => sdiff_subset (hseq n))
  obtain ⟨n, _, hnG⟩ := hGtrap a b ha hb 0
  have hnnot : a * f n + b ∉ G := (hseq n).2
  exact hnnot (by simpa only [add_comm] using hnG)

/-- Erdős 120 for every positive null sequence whose ratio of consecutive
terms tends to one.  This is stronger than the decreasing case: the sequence
may fluctuate, provided the stated ratio limit holds. -/
theorem erdos120_for_slow_decay (f : ℕ → ℝ)
    (hpos : ∀ n, 0 < f n) (hzero : Tendsto f atTop (𝓝 0))
    (hratio : Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 1)) :
    Erdos120For (range f) := by
  obtain ⟨K, hK, _, _, hKpos, havoid⟩ := exists_compact_witness f hpos hzero hratio 1 (by norm_num)
  exact ⟨K, hK.measurableSet, hKpos, havoid⟩

/-- A concrete instance: the range `{1/(n+1) : n ∈ ℕ}` is avoidable. -/
theorem harmonic_avoidable :
    Erdos120For (range (fun n : ℕ => 1 / ((n : ℝ) + 1))) := by
  apply erdos120_for_slow_decay
  · intro n
    positivity
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · have hsmall : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      convert h using 1
      funext n
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    have ht : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hsmall)
    convert ht using 1
    funext n
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring

end
end Erdos120.SlowDecay

#print axioms Erdos120.SlowDecay.sequence_hits_interval
#print axioms Erdos120.SlowDecay.exists_periodic_schedule
#print axioms Erdos120.SlowDecay.exists_open_periodic_trap
#print axioms Erdos120.SlowDecay.exists_compact_witness
#print axioms Erdos120.SlowDecay.erdos120_for_slow_decay
#print axioms Erdos120.SlowDecay.harmonic_avoidable
