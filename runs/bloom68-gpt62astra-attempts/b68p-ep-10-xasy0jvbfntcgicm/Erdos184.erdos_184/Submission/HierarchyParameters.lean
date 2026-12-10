import Submission.HierarchyRank

/-! # Scales for the dense hierarchy

The ceiling is a ceiling of the fourth power of the natural logarithm.
The largest rank degree, even multiplied by any fixed power of `Q`, is
subpolynomial in the physical order. Inequalities below are stated on
naturals (including the two floors) whenever possible.
-/

open Filter Asymptotics

namespace EGSolve.Hierarchy

/-- Density denominator; the maximum only changes the small-order convention. -/
noncomputable def Q (n : ℕ) : ℕ := max 2 ⌈(Real.log (n : ℝ))^4⌉₊

/-- Vertex-fault threshold, with integer division. -/
noncomputable def K (n : ℕ) : ℕ := n / (Q n)^4

/-- A common envelope for every rank, independent of the graph and marks. -/
noncomputable def topDegree (n : ℕ) : ℕ := rankDegree (Q n) (rankCount (Q n))

theorem two_le_Q (n : ℕ) : 2 ≤ Q n := le_max_left ..

theorem log_pow_le_Q (n : ℕ) : (Real.log (n : ℝ))^4 ≤ (Q n : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))

theorem Q_le_topDegree (n : ℕ) : Q n ≤ topDegree n :=
  Nat.le_pow (by omega : 0 < 20*(rankCount (Q n)+1))

private theorem tendsto_log_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_Q : Tendsto Q atTop atTop := by
  apply tendsto_atTop.2
  intro c
  have ht := (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp tendsto_log_nat
  filter_upwards [tendsto_atTop.1 ht (c : ℝ)] with n hn
  exact Nat.cast_le.mp (hn.trans (log_pow_le_Q n))

/-- A quantitative version of `log D_L = O((log log n)^2)`. -/
private theorem log_topDegree_bound {n : ℕ} (hz : 2 ≤ Real.log (n : ℝ))
    (hw : 1 ≤ Real.log (Real.log (n : ℝ))) :
    Real.log (topDegree n : ℝ) ≤ 6000 * (Real.log (Real.log (n : ℝ)))^2 := by
  let z := Real.log (n : ℝ)
  let q := Q n
  have hz' : 2 ≤ z := hz
  have hw' : 1 ≤ Real.log z := hw
  have hq : 2 ≤ (q : ℝ) := by exact_mod_cast two_le_Q n
  have hz0 : 0 < z := by linarith
  have hz2 : (4 : ℝ) ≤ z^2 := by nlinarith [sq_nonneg (z-2)]
  have hz4 : (1 : ℝ) ≤ z^4 := one_le_pow₀ (by linarith : 1 ≤ z)
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ z^4)
  have hqle : (q : ℝ) ≤ 2*z^4 := by
    change ((max 2 ⌈z^4⌉₊ : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max,Nat.cast_ofNat]
    exact max_le (by linarith) (by linarith)
  have harg : (2 : ℝ)*q ≤ z^6 := calc
    _ ≤ 4*z^4 := by linarith
    _ ≤ z^2*z^4 := by gcongr
    _ = z^6 := by ring
  have hlog : Real.log (2*(q : ℝ)) ≤ 6*Real.log z := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) harg
  have hlogq : Real.log (q : ℝ) ≤ 6*Real.log z :=
    (Real.log_le_log (by linarith) (by linarith : (q:ℝ) ≤ 2*q)).trans hlog
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnat := Real.natLog_le_logb (2*q) 2
  simp only [Real.logb,Nat.cast_ofNat,Nat.cast_mul] at hnat
  have hmul := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mp hnat
  have hidx : (Nat.log 2 (2*q) : ℝ) ≤ 12*Real.log z := by
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (2*q)))]
  have he : (20*(rankCount q+1) : ℕ) ≤ (1000 : ℝ)*Real.log z := by
    unfold rankCount
    push_cast
    linarith
  change Real.log ((q^(20*(rankCount q+1)) : ℕ) : ℝ) ≤ 6000 * (Real.log z)^2
  rw [Nat.cast_pow,Real.log_pow]
  calc _ ≤ (1000*Real.log z)*(6*Real.log z) := by
         exact mul_le_mul he hlogq (Real.log_natCast_nonneg q) (by positivity)
       _ = _ := by ring

private theorem eventually_topDegree_pow (m : ℕ) : ∀ᶠ n : ℕ in atTop, (topDegree n)^m ≤ n := by
  let c := (6000 : ℝ)*m + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp tendsto_log_nat
  filter_upwards [ht.eventually_lt_const (one_div_pos.mpr hc), tendsto_atTop.1 tendsto_log_nat 2,
    tendsto_atTop.1 (Real.tendsto_log_atTop.comp tendsto_log_nat) 1,
    eventually_gt_atTop (0 : ℕ)] with n hr hz hw hn
  let z := Real.log (n : ℝ)
  have hz' : 2 ≤ z := hz
  have hp : 0 < z := by linarith
  have hratio : (Real.log z)^2/z < 1/c := by simpa [z,Function.comp_def] using hr
  have htiny := (div_lt_div_iff₀ hp hc).mp hratio
  have hM := (Q_le_topDegree n).trans' (two_le_Q n)
  have hm : 0 < (topDegree n : ℝ) := by exact_mod_cast (show 0 < topDegree n by omega)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog := log_topDegree_bound hz hw
  change Real.log (topDegree n : ℝ) ≤ 6000*(Real.log z)^2 at hlog
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow, ← Real.log_le_log_iff (pow_pos hm _) hn',Real.log_pow]
  calc (m : ℝ) * Real.log (topDegree n : ℝ) ≤ m * (6000*(Real.log z)^2) := by gcongr
       _ ≤ z := by dsimp [c] at htiny; nlinarith [sq_nonneg (Real.log z)]

/-- Subpolynomial headroom, simultaneously uniform over all ranks for each
fixed triple of constants. Covers arbitrary fixed powers required by assembly. -/
theorem eventually_subpolynomial (c a b : ℕ) :
    ∀ᶠ n : ℕ in atTop, c*(Q n)^a*(topDegree n)^b ≤ n := by
  filter_upwards [tendsto_atTop.1 tendsto_Q c, eventually_topDegree_pow (1+a+b)] with n hc hn
  have hq := Q_le_topDegree n
  calc _ ≤ topDegree n * (topDegree n)^a * (topDegree n)^b := by gcongr; exact hc.trans hq
       _ = (topDegree n)^(1+a+b) := by rw [pow_add _ (1+a),pow_add,pow_one]
       _ ≤ n := hn

/-- Uniform little-o, including rank sequences depending on the graph. -/
theorem isLittleO_sqrt_of_le_topDegree {f : ℕ → ℕ} (h : ∀ᶠ n in atTop, f n ≤ topDegree n) :
    (fun n => (f n : ℝ)) =o[atTop] (fun n : ℕ => Real.sqrt n) := by
  apply isLittleO_iff_nat_mul_le.mpr
  intro c
  filter_upwards [h,eventually_subpolynomial (c^2) 0 2] with n hn ht
  rw [Real.norm_natCast,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  exact_mod_cast (show c^2 * (f n)^2 ≤ n by
    simpa using (Nat.mul_le_mul_left (c^2) (Nat.pow_le_pow_left hn 2)).trans (by simpa using ht))

/-- Facts available at one sufficiently large order, uniformly in the graph. -/
structure Scales (n : ℕ) : Prop where
  n_pos : 0 < n
  q_large : 10^9 ≤ Q n
  /-- The worst possible cumulative degree loss is at most half of `n/Q`. -/
  split_slack : Q n * (2*(2*Q n*(K n + topDegree n))) ≤ n
  /-- Discarding vertices costs at most one quarter of even the smallest allowed mark set. -/
  mark_slack : 6*(4*(2*Q n*K n)) ≤ n
  /-- The floor in `K` loses at most a factor of two. -/
  k_lower : n ≤ 2*(Q n)^4*K n
  /-- In particular all union-bound exponents can absorb polynomial factors in `Q`. -/
  k_large : 10^9 * (Q n)^12 * topDegree n ≤ K n
  /-- Explicit, rank-uniform strengthening of `D_big = o(sqrt n)`. -/
  tiny : ((Q n)^12 * topDegree n)^4 ≤ n

theorem k_upper (n : ℕ) : K n * (Q n)^4 ≤ n := Nat.div_mul_le_self ..

private lemma le_twice_div_mul {n r : ℕ} (hr : 0 < r) (h : r ≤ n) : n ≤ 2*r*(n/r) := by
  have h1 := Nat.lt_div_mul_add (a := n) hr
  have h2 := Nat.le_mul_of_pos_left r (Nat.div_pos h hr)
  nlinarith

/-- All the displayed arithmetic hypotheses hold under one cutoff. -/
theorem eventually_scales : ∀ᶠ n : ℕ in atTop, Scales n := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), tendsto_atTop.1 tendsto_Q (10^9),
    eventually_subpolynomial (10^9) 16 1, eventually_subpolynomial 1 48 4] with n hn hq hk htiny
  let q := Q n
  let k := K n
  let M := topDegree n
  change 10^9 ≤ q at hq
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := hq0
  have hq4 : 0 < q^4 := pow_pos hq0 _
  have hqM : q ≤ M := Q_le_topDegree n
  have hbig : 10^9*q^12*M ≤ k := by
    apply (Nat.le_div_iff_mul_le hq4).mpr
    calc _ = 10^9*(Q n)^16*(topDegree n)^1 := by dsimp [q,M]; ring
         _ ≤ n := hk
  have hMk : M ≤ k := (Nat.le_mul_of_pos_left M (by positivity : 0 < 10^9*q^12)).trans hbig
  have hkpos : 0 < k := hq0.trans_le (hqM.trans hMk)
  have h4 : q^4*k ≤ n := by simpa [mul_comm,q,k] using k_upper n
  have h8q : 8*q^2 ≤ q^4 := calc
    _ ≤ q^2*q^2 := Nat.mul_le_mul_right _ ((by omega : 8 ≤ q).trans (Nat.le_pow (by decide)))
    _ = _ := by ring
  have h48q : 48*q ≤ q^4 := calc
    _ ≤ q*q := Nat.mul_le_mul_right _ (by omega)
    _ = q^2 := (sq q).symm
    _ ≤ q^4 := pow_right_mono₀ hq1 (by decide : 2 ≤ 4)
  refine ⟨hn,hq,?_,?_,?_,hbig,?_⟩
  · change q*(2*(2*q*(k+M))) ≤ n
    calc _ ≤ q*(2*(2*q*(k+k))) := by gcongr
         _ = (8*q^2)*k := by ring
         _ ≤ q^4*k := by gcongr
         _ ≤ n := h4
  · calc 6*(4*(2*q*k)) = (48*q)*k := by ring
         _ ≤ q^4*k := by gcongr
         _ ≤ n := h4
  · exact le_twice_div_mul hq4 ((Nat.le_mul_of_pos_right _ hkpos).trans h4)
  · calc ((Q n)^12 * topDegree n)^4 = 1*(Q n)^48*(topDegree n)^4 := by ring
         _ ≤ n := htiny

/-- Facts concerning just the two chosen edge-fault thresholds. -/
structure RankBounds (n old big : ℕ) : Prop where
  ranks : ∃ i < rankCount (Q n), old = rankDegree (Q n) i ∧ big = rankDegree (Q n) (i+1)
  old_ge : (Q n)^20 ≤ old
  gap : big = (Q n)^20*old
  big_le : big ≤ topDegree n

theorem rankBounds_of_index {n i : ℕ} (hi : i < rankCount (Q n)) :
    RankBounds n (rankDegree (Q n) i) (rankDegree (Q n) (i+1)) := by
  have hq : 1 ≤ Q n := (by decide : 1 ≤ 2).trans (two_le_Q n)
  refine ⟨⟨i,hi,rfl,rfl⟩,?_,rankDegree_succ _ _,?_⟩
  · simpa only [rankDegree,zero_add,mul_one] using rankDegree_mono hq (Nat.zero_le i)
  · exact rankDegree_mono hq (show i+1 ≤ rankCount (Q n) from hi)

/-- Capacity of one class of simultaneous requests in the pooling step. -/
noncomputable def classSize (n : ℕ) : ℕ := K n / (10^6*Q n)

theorem Scales.capacity_bounds {n : ℕ} (h : Scales n) :
    0 < classSize n ∧ (classSize n)*(10^6*Q n) ≤ K n ∧ n ≤ (4000000*(Q n)^5)*classSize n := by
  let q := Q n
  let k := K n
  let u := classSize n
  have hq : 0 < q := (by decide : 0 < 2).trans_le (two_le_Q n)
  have hM : 0 < topDegree n := hq.trans_le (Q_le_topDegree n)
  have hb : 0 < 10^6*q := by positivity
  have hbk : 10^6*q ≤ k := calc
    _ ≤ 10^9*q^12 := Nat.mul_le_mul (by decide) (Nat.le_pow (by decide))
    _ ≤ 10^9*q^12 * topDegree n := Nat.le_mul_of_pos_right _ hM
    _ ≤ k := h.k_large
  refine ⟨Nat.div_pos hbk hb,Nat.div_mul_le_self ..,?_⟩
  have hk : k ≤ 2*(10^6*q)*u := le_twice_div_mul hb hbk
  calc n ≤ 2*q^4*k := h.k_lower
       _ ≤ 2*q^4*(2*(10^6*q)*u) := by gcongr
       _ = _ := by change _ = (4000000*q^5)*u; ring

/-- Using at most `40*Q+1` returns per link in a class spends strictly less
than `K/1000` (expressed without integer rounding). -/
theorem Scales.class_vertices {n : ℕ} (h : Scales n) :
    1000*(40*Q n+1)*classSize n < K n := by
  have hb := h.capacity_bounds
  have hq := two_le_Q n
  calc _ < (10^6*Q n)*classSize n := Nat.mul_lt_mul_of_pos_right (by omega) hb.1
       _ ≤ K n := by simpa [mul_comm] using hb.2.1

/-- Bounds for both kinds of request classes and for their combined edge
fault, with the constants used in the pooling argument. -/
theorem Scales.class_counts {n old big : ℕ} (h : Scales n) (r : RankBounds n old big) :
    4*Q n*old + n*Q n*old/classSize n ≤ (Q n)^8*old ∧
    11 + 2*n/classSize n ≤ (Q n)^6 ∧
    200*((Q n)^8*old + (Q n)^6) < big := by
  let q := Q n
  let u := classSize n
  have hq : 10^9 ≤ q := h.q_large
  have hq0 : 0 < q := by omega
  have ho : 0 < old := (pow_pos hq0 20).trans_le r.old_ge
  have hn : n ≤ (4000000*q^5)*u := h.capacity_bounds.2.2
  have he : n*q*old/u ≤ 4000000*q^6*old := by
    apply Nat.div_le_of_le_mul
    calc _ ≤ ((4000000*q^5)*u)*q*old := by gcongr
         _ = _ := by ring
  have hp : 2*n/u ≤ 8000000*q^5 := by
    apply Nat.div_le_of_le_mul
    calc _ ≤ 2*((4000000*q^5)*u) := by gcongr
         _ = _ := by ring
  have hi : 4*q + 4000000*q^6 ≤ q^8 := calc
    _ ≤ 4000004*q^6 := by have := Nat.le_pow (a := q) (by decide : 0 < 6); omega
    _ ≤ q^2*q^6 := Nat.mul_le_mul_right _ ((show 4000004 ≤ q by omega).trans (Nat.le_pow (by decide)))
    _ = _ := by ring
  have hj : 11 + 8000000*q^5 ≤ q^6 := calc
    _ ≤ 8000011*q^5 := by have := Nat.one_le_pow 5 q hq0; omega
    _ ≤ q*q^5 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  constructor
  · calc 4*q*old + n*q*old/u ≤ 4*q*old + 4000000*q^6*old := by gcongr
         _ = (4*q+4000000*q^6)*old := by ring
         _ ≤ q^8*old := by gcongr
  constructor
  · exact (Nat.add_le_add_left hp _).trans hj
  · have h6 : q^6 ≤ q^8*old := (pow_right_mono₀ (a := q) hq0 (by decide : 6 ≤ 8)).trans
        (Nat.le_mul_of_pos_right _ ho)
    rw [r.gap]
    calc 200*(q^8*old + q^6) ≤ 400*q^8*old := by nlinarith
         _ < q^12*q^8*old := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
           ((by omega : 400 < q).trans_le (Nat.le_pow (by decide))) (pow_pos hq0 _)) ho
         _ = q^20*old := by ring

end EGSolve.Hierarchy
