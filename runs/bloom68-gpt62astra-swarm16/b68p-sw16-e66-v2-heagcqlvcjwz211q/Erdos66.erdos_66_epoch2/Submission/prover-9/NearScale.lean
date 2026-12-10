import Submission.Schedule
import Submission.NearBands

/-! # The near cutoff on the slab `[N,2N]`

`A` is the floor of the requested power, not a free asymptotic parameter.
`Q` is the maximum top period over **all** epochs up to `2N`, not just the
eligible epochs. Only the radix and high-cut identities of the layout matter.
The budget is the one returned by `Schedule.exists_geometry`.
-/

noncomputable section
namespace Erdos66.NearScale

open Filter Finset Schedule Window
open scoped Topology

variable {C : ℝ} (G : Geometry C) (S : Layout)

abbrev J (N : ℕ) := G.site (2*N)
abbrev target (N : ℕ) : ℝ := (N:ℝ) ^ (1 - G.κ (J G N))
def A (N : ℕ) := ⌊target G N⌋₊
def Q (N : ℕ) := (NearBands.eras S (2*N)).sup S.U
abbrev k (N : ℕ) := G.e (J G N) + 2
def z (N : ℕ) : ℝ := Q S N / (A G N : ℝ)
abbrev Budget : Prop := ∀ᶠ i in atTop, G.growthBudget i ≤ i

/-- Structural identities, with no numerical or eventual bound on the layout. -/
structure Aligned : Prop where
  period (i : ℕ) : S.radix.period i = Schedule.period G.p i
  high (i : ℕ) : S.lo i + S.len i = G.hi i

variable {G S} in
lemma Aligned.of_base (base : ∀ i, S.radix.base i = G.p i ^ 2)
    (high : ∀ i, S.lo i + S.len i = G.hi i) : Aligned G S :=
  ⟨fun i ↦ by simp [Radix.period, Radix.width, base, Schedule.period], high⟩

variable {G S} in
lemma Aligned.era (h : Aligned G S) {x : ℕ} (hx : 0 < x) : S.radix.era S.big x = G.site x :=
  S.radix.era_eq_of_mem S.big (by rw [h.period]; exact G.site_spec hx)
    (by rw [h.period]; exact G.site_lt_next _)

variable {G S} in
lemma Aligned.upper_period (h : Aligned G S) (i : ℕ) : S.U i = Schedule.period G.p (G.hi i) := by
  rw [Layout.U, h.high, h.period]

lemma Q_pos (N : ℕ) : 0 < Q S N :=
  (S.radix.width_pos 0 (S.lo 0+S.len 0)).trans_le (Finset.le_sup (s := NearBands.eras S (2*N))
    (f := S.U) (b := 0) (mem_range.mpr (Nat.zero_lt_succ _)))

private lemma log_site_le {x : ℕ} (hx : 0 < x) : G.L (G.site x) ≤ Real.log x :=
  Real.log_le_log (by exact_mod_cast period_pos (fun i ↦ (G.prime i).two_le) _)
    (by exact_mod_cast G.site_spec hx)

/-- No finite exceptions from early blocks: each cut lies below its own target
and all those targets lie below the target at the top site. -/
lemma Q_le_exp (h : Aligned G S) {N : ℕ} (hN : 0 < N) :
    (Q S N : ℝ) ≤ Real.exp ((1-G.β (J G N))*Real.log (2*N:ℕ)) := by
  have hM : 0 < 2*N := by omega
  obtain ⟨i,hi,he⟩ := (NearBands.eras S (2*N)).exists_mem_eq_sup
    ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩ S.U
  have hiJ : i ≤ J G N := by simpa [NearBands.eras, h.era hM, J] using hi
  have hcut : G.L (G.hi i) ≤ (1-G.β i)*G.L i := cut_spec (by
    simpa only [Geometry.L, period_zero, Nat.cast_one, Real.log_one] using mul_nonneg (sub_nonneg.mpr (G.rate_le_one (by norm_num : (0:ℝ) ≤ 1/2) i)) (G.L_nonneg i))
  rw [Q,he,h.upper_period,← Real.log_le_iff_le_exp (by exact_mod_cast period_pos (fun j ↦ (G.prime j).two_le) (G.hi i))]
  refine hcut.trans (mul_le_mul ?_ ?_ (G.L_nonneg _) (sub_nonneg.mpr (G.rate_le_one (by norm_num) _)))
  · exact sub_le_sub_left (G.rate_antitone (by norm_num : (0:ℝ) ≤ 1/2) hiJ) _
  · exact (G.strictMono_L.monotone hiJ).trans (log_site_le G hM)

lemma J_tendsto : Tendsto (J G) atTop atTop :=
  G.site_tendsto.comp (tendsto_atTop_mono (f := id) (fun n : ℕ ↦ show n ≤ 2*n by omega) tendsto_id)

lemma k_tendsto : Tendsto (k G) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ Nat.le_add_right _ 2) (G.grow_e.comp (J_tendsto G))

private lemma log_tendsto : Tendsto (fun N : ℕ ↦ Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma target_tendsto : Tendsto (target G) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1, ((G.rate_tendsto (s:=3/4) (by norm_num)).comp
    (J_tendsto G)).eventually_le_const (by norm_num : (0:ℝ)<1/2)] with N hN hh
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by change G.κ (J G N) ≤ 1/2 at hh; linarith)

lemma A_tendsto : Tendsto (A G) atTop atTop := tendsto_nat_floor_atTop.comp (target_tendsto G)

private lemma target_exp {N : ℕ} (hN : 0 < N) :
    target G N = Real.exp ((1-G.κ (J G N))*Real.log N) := by
  rw [target,Real.rpow_def_of_pos (Nat.cast_pos.mpr hN),mul_comm]

/-- Explicit real inequality including the floor error and the upper endpoint `2N`. -/
lemma z_le_exp (h : Aligned G S) {N : ℕ} (hN : 0 < N) (ht : 2 ≤ target G N) :
    z G S N ≤ 4 * Real.exp ((G.κ (J G N)-G.β (J G N))*Real.log N) := by
  have ha : target G N / 2 ≤ (A G N:ℝ) := by
    change target G N / 2 ≤ (⌊target G N⌋₊:ℝ); linarith [Nat.lt_floor_add_one (target G N)]
  have hQ := Q_le_exp G S h hN
  rw [Nat.cast_mul,Nat.cast_two,Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hN.ne'),mul_add,Real.exp_add] at hQ
  have htwo : Real.exp ((1-G.β (J G N))*Real.log 2) ≤ 2 := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by norm_num : (0:ℝ)<2),Real.log_exp]
    nlinarith [mul_nonneg (G.rate_pos (1/2) (J G N)).le (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]
  apply (div_le_iff₀ (by linarith : 0 < (A G N : ℝ))).mpr
  calc (Q S N:ℝ) ≤ 2 * Real.exp ((1-G.β (J G N))*Real.log N) := hQ.trans (by gcongr)
       _ = 4*Real.exp ((G.κ (J G N)-G.β (J G N))*Real.log N)*(target G N / 2) := by
         rw [target_exp G hN,show ∀ x y : ℝ, 4*x*(y/2) = 2*(x*y) by intros; ring,← Real.exp_add]; congr 2; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

private lemma J_le {N : ℕ} (hN : 2 ≤ N) : (J G N : ℝ) ≤ 2 * Real.log N := by
  have H := (G.le_L (J G N)).trans (log_site_le G (by omega : 0 < 2*N))
  rw [Nat.cast_mul,Nat.cast_two,Real.log_mul (by norm_num) (by positivity)] at H
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hN : (2:ℝ)≤N)]

/-- The weak bound `κ log N ≥ √log N` already beats every polynomial in the
number of epochs. It needs only the standard budget and `J ≤ log(2N)`. -/
lemma sqrt_le_kappa_log (hB : Budget G) : ∀ᶠ N : ℕ in atTop,
    Real.sqrt (Real.log N) ≤ G.κ (J G N) * Real.log N := by
  filter_upwards [(J_tendsto G).eventually hB,eventually_ge_atTop 2] with N h hN
  let m := (G.e (J G N):ℝ)+1
  have hm : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α:=ℝ) (G.e (J G N))]
  have hbudget : 2*m^4 ≤ J G N := by dsimp only [m]; exact_mod_cast (h : 2*(G.e (J G N)+1)^4 ≤ J G N)
  have hm' : m ≤ Real.sqrt (Real.log N) := Real.le_sqrt_of_sq_le (by
    linarith [pow_le_pow_right₀ hm (by decide : 2 ≤ 4), J_le G hN])
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ)≤N)
  have hr := G.rate_antitone_exp (by norm_num : (3/4:ℝ) ≤ 1) (J G N)
  rw [G.e_rate_one] at hr
  calc Real.sqrt (Real.log N) ≤ Real.log N / m := (le_div_iff₀ (by linarith)).mpr (by
         simpa only [Real.mul_self_sqrt hl] using mul_le_mul_of_nonneg_left hm' (Real.sqrt_nonneg (Real.log N)))
       _ = 1/m * Real.log N := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hr hl

private lemma twice_kappa : ∀ᶠ N in atTop, 2*G.κ (J G N) ≤ G.β (J G N) := by
  filter_upwards [((G.rate_tendsto (s:=3/4-1/2) (by norm_num)).comp
    (J_tendsto G)).eventually_le_const (by norm_num : (0:ℝ)<1/2)] with N h
  change G.rate (3/4-1/2) (J G N) ≤ 1/2 at h
  rw [← G.rate_ratio] at h
  linarith [(div_le_iff₀ (G.rate_pos (1/2) (J G N))).mp h]

private abbrev charge (N : ℕ) : ℝ := ((J G N + 1:ℕ):ℝ)^2 * Real.exp (-(G.κ (J G N)*Real.log N))

private lemma charge_tendsto (hB : Budget G) : Tendsto (charge G) atTop (𝓝 0) := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp (Real.tendsto_sqrt_atTop.comp log_tendsto)
  refine squeeze_zero' (.of_forall fun N ↦ by dsimp [charge]; positivity) ?_
    (show Tendsto (fun N : ℕ ↦ 9*((Real.sqrt (Real.log N))^4 * Real.exp (-(Real.sqrt (Real.log N))))) _ _ by
      simpa using ht.const_mul 9)
  filter_upwards [sqrt_le_kappa_log G hB,eventually_ge_atTop 2,log_tendsto.eventually_ge_atTop 1] with N hk hN ht
  have hJ : ((J G N + 1:ℕ):ℝ) ≤ 3*Real.log N := by push_cast; linarith [J_le G hN]
  calc charge G N ≤ (3*Real.log N)^2 * Real.exp (-(Real.sqrt (Real.log N))) :=
         mul_le_mul (pow_le_pow_left₀ (by positivity) hJ _) (Real.exp_le_exp.mpr (neg_le_neg hk)) (by positivity) (sq_nonneg _)
       _ = _ := by rw [show Real.sqrt (Real.log N)^4 = Real.log N ^ 2 by
                         rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by linarith)]]; ring

/-- The error charged once per pair of eras in `NearBands.near_mean` tends to zero. -/
lemma weighted_z (h : Aligned G S) (hB : Budget G) :
    Tendsto (fun N ↦ ((J G N + 1:ℕ):ℝ)^2 * z G S N) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun N ↦ by dsimp [z]; positivity) ?_
    (show Tendsto (fun N ↦ 4*charge G N) _ _ by simpa using (charge_tendsto G hB).const_mul 4)
  filter_upwards [twice_kappa G,(target_tendsto G).eventually_ge_atTop 2,eventually_ge_atTop 1] with N hk ht hN
  have he : (G.κ (J G N)-G.β (J G N))*Real.log N ≤ -(G.κ (J G N)*Real.log N) := by
    rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by exact_mod_cast hN))
  have hz := (z_le_exp G S h hN ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num))
  calc _ ≤ ((J G N + 1:ℕ):ℝ)^2 * (4*Real.exp (-(G.κ (J G N)*Real.log N))) :=
         mul_le_mul_of_nonneg_left hz (sq_nonneg _)
       _ = 4*charge G N := by dsimp [charge]; ring

lemma z_tendsto (h : Aligned G S) (hB : Budget G) : Tendsto (z G S) atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun N ↦ by dsimp [z]; positivity) (.of_forall fun N ↦ by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by exact_mod_cast Nat.succ_pos _ : (1:ℝ) ≤ ((J G N+1:ℕ):ℝ)) (n:=2))
      (show 0 ≤ z G S N by dsimp [z]; positivity)) (weighted_z G S h hB)

private lemma tail_room (hB : Budget G) : ∀ᶠ N in atTop, 3*A G N*k G N ≤ N := by
  filter_upwards [(charge_tendsto G hB).eventually_le_const (by norm_num : (0:ℝ)<1/3),
    (J_tendsto G).eventually hB,eventually_ge_atTop 1] with N hc hb hN
  have hk : k G N ≤ (J G N+1)^2 := by
    have h1 := Nat.le_self_pow (by decide : 4≠0) (G.e (J G N)+1)
    change 2*(G.e (J G N)+1)^4 ≤ J G N at hb
    exact (show k G N ≤ J G N+1 by dsimp only [k]; omega).trans (Nat.le_self_pow (by decide) _)
  have ha : (A G N:ℝ) ≤ (N:ℝ)*Real.exp (-(G.κ (J G N)*Real.log N)) := by
    calc (A G N:ℝ) ≤ target G N := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
         _ = _ := by rw [target_exp G hN,sub_mul,one_mul,Real.exp_sub,Real.exp_neg,Real.exp_log (Nat.cast_pos.mpr hN),div_eq_mul_inv]
  suffices (3:ℝ)*A G N*k G N ≤ N by exact_mod_cast this
  calc (3:ℝ)*A G N*k G N ≤ 3*((N:ℝ)*Real.exp (-(G.κ (J G N)*Real.log N)))*((J G N+1:ℕ):ℝ)^2 := by
         gcongr; exact_mod_cast hk
       _ = (3*charge G N)*N := by dsimp [charge]; ring
       _ ≤ 1*(N:ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
       _ = _ := one_mul _

/-- Uniform finite parameters, including the integer-division tail bound. -/
theorem params (h : Aligned G S) (hB : Budget G) : ∀ᶠ N in atTop, ∀ n, N ≤ n → n ≤ 2*N →
    NearBands.Params S n (2*N) (A G N) (Q S N) (k G N) (z G S N) := by
  filter_upwards [(A_tendsto G).eventually_ge_atTop 3,tail_room G hB,
    (z_tendsto G S h hB).eventually_le_const zero_lt_one] with N ha ht hz n hn hm
  have ha' : 0 < (A G N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : Q S N ≤ A G N := by exact_mod_cast (div_le_one ha').mp hz
  have hk : 2 ≤ k G N := Nat.le_add_left ..
  exact ⟨hm,hk,(Nat.le_mul_of_pos_left _ (by omega : 0 < 3*A G N)).trans (ht.trans hn),
    (Nat.le_div_iff_mul_le (by omega)).mpr ((Nat.mul_le_mul_right _ (by omega : A G N+2*Q S N ≤ 3*A G N)).trans (ht.trans hn)),
    ha,fun _ hi ↦ Finset.le_sup hi,(div_mul_cancel₀ (Q S N:ℝ) ha'.ne').ge,
    div_nonneg (Nat.cast_nonneg _) ha'.le,hz⟩

/-- The rounded whole-tile gate really implies the *unrounded* operand cutoff
of `Schedule.Geometry.dyadic_site_locate` in `Submission.ScheduleLocate`. -/
lemma target_lt_of_near {N x : ℕ} (hx : NearBands.near S (A G N+Q S N) x) : target G N < x := by
  have h := hx.2.trans (Nat.div_mul_le_self x (S.U (S.ctx x).era))
  have := Q_pos S N
  exact (Nat.lt_floor_add_one (target G N)).trans_le (by exact_mod_cast (show A G N+1 ≤ x by omega))

/-- The era of each retained operand belongs to the input range for the uniform
near-geometry lemmas, without any monotonicity assumption on the low cuts. -/
lemma eligible (h : Aligned G S) {N x : ℕ} (hx : NearBands.near S (A G N+Q S N) x) (hxM : x ≤ 2*N) :
    Schedule.period G.p (S.ctx x).era ≤ 2*N ∧ target G N ≤ Schedule.period G.p ((S.ctx x).era+1) := by
  rw [← h.period,← h.period]
  exact ⟨(S.radix.left_era S.big hx.1).trans hxM,
    (target_lt_of_near G S hx).le.trans (by exact_mod_cast (S.radix.right_era S.big x).le)⟩

/-- Conversely, at distance two maximum periods above `A`, the whole tile
containing `x` passes the gate. -/
lemma near_of_cutoff {N x : ℕ} (hxM : x ≤ 2*N) (hcut : A G N+2*Q S N ≤ x) :
    NearBands.near S (A G N+Q S N) x := by
  have hx : 0 < x := by have := Q_pos S N; omega
  let i := (S.ctx x).era
  have hq : S.U i ≤ Q S N := Finset.le_sup (s := NearBands.eras S (2*N))
    (mem_range.mpr (Nat.lt_succ_of_le (NearBands.era_mono S hx hxM)))
  have hr := Nat.lt_div_mul_add (a:=x) (show 0 < S.U i from S.radix.width_pos ..)
  exact ⟨hx,show A G N+Q S N ≤ x / S.U i * S.U i by omega⟩

/-- Neither the floor nor a fixed number of padding periods changes the leading
cutoff size. Take `c=1` for the gate, `c=2` for guaranteed coverage. -/
lemma cutoff_div_target (h : Aligned G S) (hB : Budget G) (c : ℕ) :
    Tendsto (fun N ↦ ((A G N+c*Q S N:ℕ):ℝ) / target G N) atTop (𝓝 1) := by
  have hr : Tendsto (fun N ↦ (A G N:ℝ) / target G N) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp (target_tendsto G)
  have hm := (((z_tendsto G S h hB).const_mul (c:ℝ)).const_add 1).mul hr
  refine (show Tendsto (fun N ↦ (1+(c:ℝ)*z G S N)*((A G N:ℝ)/target G N)) _ (𝓝 1) by simpa using hm).congr' ?_
  filter_upwards [(A_tendsto G).eventually_ge_atTop 1] with N ha
  simp only [z, Nat.cast_add, Nat.cast_mul, ← mul_div_assoc, add_mul, one_mul,
    div_mul_cancel₀ ((c:ℝ)*Q S N) (Nat.cast_ne_zero.mpr (by omega : A G N ≠ 0))]

lemma not_near_lt_two_target (h : Aligned G S) (hB : Budget G) : ∀ᶠ N in atTop, ∀ x ≤ 2*N,
    ¬ NearBands.near S (A G N+Q S N) x → (x:ℝ) < 2*target G N := by
  filter_upwards [(cutoff_div_target G S h hB 2).eventually_lt_const one_lt_two,
    (target_tendsto G).eventually_gt_atTop 0] with N hh ht x hx hn
  have hn' : x < A G N+2*Q S N := lt_of_not_ge (fun ha ↦ hn (near_of_cutoff G S hx ha))
  exact (show (x:ℝ) < ((A G N+2*Q S N:ℕ):ℝ) by exact_mod_cast hn').trans ((div_lt_iff₀ ht).mp hh)

lemma error_tendsto (h : Aligned G S) (hB : Budget G) : Tendsto (fun N ↦
    8 / Real.sqrt (k G N) + 16*z G S N + ((J G N+1:ℕ):ℝ)^2*(18*z G S N)) atTop (𝓝 0) := by
  have ht := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (k_tendsto G))).const_div_atTop (8:ℝ)
  convert (ht.add ((z_tendsto G S h hB).const_mul 16)).add ((weighted_z G S h hB).const_mul 18) using 1
  · ext N; dsimp only [Function.comp_apply]; ring
  · norm_num

lemma dyadic_atTop : Tendsto (fun b : ℕ ↦ 2^b : ℕ → ℕ) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))

/-- Main slab projection. In `near_mean` only the period-table error `d`
remains beside `ε`; in `rare_mean` the multiplier of `η` is at most `2+ε`.
Everything is uniform in the target, including both dyadic endpoints. -/
theorem dyadic (h : Aligned G S) (hB : Budget G) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b : ℕ in atTop,
    let N := 2^b; ∀ n, N ≤ n → n ≤ 2*N →
    NearBands.Params S n (2*N) (A G N) (Q S N) (k G N) (z G S N) ∧
    |Density.conv n / Real.log n - 1| + 8 / Real.sqrt (k G N) + 16*z G S N +
      ((S.radix.era S.big (2*N)+1:ℕ):ℝ)^2*(18*z G S N) < ε := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp Density.tendsto_conv_log (ε/2) (half_pos hε))
  filter_upwards [dyadic_atTop.eventually (params G S h hB), dyadic_atTop.eventually_ge_atTop m,
    dyadic_atTop.eventually ((error_tendsto G S h hB).eventually_lt_const (half_pos hε))] with b hp hbm he
  dsimp only at *
  intro n hn htop
  refine ⟨hp _ hn htop,?_⟩
  rw [h.era (by positivity : 0 < 2*2^b)]
  have hn' := hm n (hbm.trans hn)
  rw [Real.dist_eq] at hn'
  change |Density.conv n / Real.log n - 1| + _ + _ + ((J G (2^b)+1:ℕ):ℝ)^2*_ < ε
  linarith

end Erdos66.NearScale
