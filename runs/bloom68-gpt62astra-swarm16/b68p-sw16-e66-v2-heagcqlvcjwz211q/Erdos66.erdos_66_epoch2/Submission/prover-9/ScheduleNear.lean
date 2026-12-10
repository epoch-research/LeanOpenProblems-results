import Submission.ScheduleRates
import Submission.NearBox

/-!
# Slab projection for the near raw contexts

`N` is the left endpoint of the slab, `J = site (2*N)`, `F = f(J) log N`.
Eligibility tests the **two endpoints of the era**, not a chosen representative point.
All bounds are simultaneous; the low modulus is an actual schedule period dividing
all eligible low periods. `tops` includes the `+1` needed for the inclusive last tile.
Use `dyadic_near_eras` for geometry and `dyadic_master` for a clipping certificate.
-/

namespace Erdos66.ScheduleNear
open Filter Finset Real Schedule
open scoped Topology
noncomputable section

variable {C : ℝ} (G : Geometry C)

abbrev J (N : ℕ) := G.site (2*N)
abbrev F (N : ℕ) := G.f (J G N) * log N
abbrev lowP (i : ℕ) := period G.p (G.lo i)
abbrev highP (i : ℕ) := period G.p (G.hi i)
abbrev tops (N i : ℕ) := 2*N / highP G i + 1

def Eligible (N i : ℕ) : Prop :=
  period G.p i ≤ 2*N ∧ (N:ℝ)^(1-G.κ (J G N)) ≤ (period G.p (i+1):ℝ)

private lemma Qpos (i : ℕ) : 0 < period G.p i :=
  period_pos (fun k ↦ (G.prime k).two_le) _

private lemma QposR (i : ℕ) : 0 < (period G.p i:ℝ) := by exact_mod_cast Qpos G i

theorem period_dvd {p : ℕ → ℕ} {i j : ℕ} (h : i ≤ j) : period p i ∣ period p j :=
  prod_dvd_prod_of_subset _ _ _ (fun _ hk ↦ mem_range.mpr ((mem_range.mp hk).trans_le h))

private lemma Qmono : Monotone (period G.p) :=
  fun _ j h ↦ Nat.le_of_dvd (Qpos G j) (period_dvd h)

lemma Eligible.le_J {N i : ℕ} (h : Eligible G N i) : i ≤ J G N := by
  by_contra! h'
  exact (G.site_lt_next (2*N)).not_ge ((Qmono G h').trans h.1)

lemma eligible_J {N : ℕ} (hN : 1 ≤ N) : Eligible G N (J G N) := by
  refine ⟨G.site_spec (by omega), ?_⟩
  calc (N:ℝ)^(1-G.κ (J G N)) ≤ (N:ℝ)^((1:ℝ)) :=
         rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (sub_le_self _ (G.rate_pos _ _).le)
       _ ≤ (period G.p (J G N + 1):ℝ) := by
         rw [rpow_one]; exact_mod_cast (show N ≤ period G.p (J G N + 1) by
           have := G.site_lt_next (2*N); change 2*N < period G.p (J G N + 1) at this; omega)

/-- Inserting the anchor gives total, nonempty extrema even at `N=0`. For positive
slabs this is exactly the set of eligible eras (`mem_eras`). -/
def eras (N : ℕ) : Finset ℕ := by
  classical exact insert (J G N) ((range (J G N+1)).filter (Eligible G N))

lemma eras_nonempty (N : ℕ) : (eras G N).Nonempty := insert_nonempty ..

@[simp] lemma mem_eras {N i : ℕ} (hN : 1 ≤ N) : i ∈ eras G N ↔ Eligible G N i := by
  classical
  simp only [eras, mem_insert, mem_filter, mem_range]
  exact ⟨fun h ↦ h.elim (fun e ↦ e ▸ eligible_J G hN) And.right,
    fun h ↦ Or.inr ⟨Nat.lt_succ_of_le (h.le_J G), h⟩⟩

abbrev D (N : ℕ) := period G.p ((eras G N).inf' (eras_nonempty G N) G.lo)
abbrev Lmax (N : ℕ) := (eras G N).sup' (eras_nonempty G N) (lowP G)
abbrev Hmax (N : ℕ) := (eras G N).sup' (eras_nonempty G N) (tops G N)

lemma D_dvd {N i : ℕ} (hN : 1 ≤ N) (h : Eligible G N i) : D G N ∣ lowP G i :=
  period_dvd (inf'_le _ ((mem_eras G hN).2 h))

/-- The bounds actually used by the clipping and profile projections. The logarithmic
upper-tile cost includes the floor and one extra tile, uniformly up to `2*N`. -/
structure Envelope (N : ℕ) : Prop where
  pos : 1 ≤ N
  large : 64 ≤ F G N
  era : log (J G N + 1 : ℕ) ≤ F G N / 100
  low : ∀ i, Eligible G N i → |G.L (G.lo i) - F G N| ≤ F G N / 100
  top : ∀ i, Eligible G N i → log (tops G N i) ≤ F G N / 100

/-- For the real-valued top count there is no loss from the endpoint convention. -/
lemma Envelope.log_div_high {N : ℕ} (h : Envelope G N) {i : ℕ} (hi : Eligible G N i) :
    log ((2*N:ℝ) / highP G i) ≤ F G N / 100 := by
  have hu := Qpos G (G.hi i)
  have hp := h.pos
  have ht := Nat.lt_mul_div_succ (2*N) hu
  have hh : (2*N:ℝ) / highP G i ≤ (tops G N i:ℝ) := by
    rw [div_le_iff₀ (QposR G _)]
    exact_mod_cast (show 2*N ≤ tops G N i * highP G i by simpa only [tops, highP, Nat.mul_comm (period G.p (G.hi i))] using ht.le)
  exact (log_le_log (by positivity) hh).trans (h.top i hi)

lemma Envelope.budget {N : ℕ} (h : Envelope G N) :
    NearBox.Budget (J G N+1) (Lmax G N) (Hmax G N) (D G N) (F G N) := by
  have hF := h.large
  refine ⟨hF, ?_, ?_, ?_, ?_⟩
  · apply (log_le_iff_le_exp (by positivity)).mp
    linarith [h.era]
  · obtain ⟨i,hi,e⟩ := exists_mem_eq_sup' (eras_nonempty G N) (lowP G)
    dsimp only [Lmax]; rw [e]
    apply (log_le_iff_le_exp (QposR G _)).mp
    linarith [(abs_le.mp (h.low i ((mem_eras G h.pos).mp hi))).2]
  · obtain ⟨i,hi,e⟩ := exists_mem_eq_sup' (eras_nonempty G N) (tops G N)
    dsimp only [Hmax]; rw [e]
    apply (log_le_iff_le_exp (by dsimp only [tops]; positivity)).mp
    linarith [h.top i ((mem_eras G h.pos).mp hi)]
  · obtain ⟨i,hi,e⟩ := exists_mem_eq_inf' (eras_nonempty G N) G.lo
    dsimp only [D]; rw [e]
    apply (le_log_iff_exp_le (QposR G _)).mp
    linarith [(abs_le.mp (h.low i ((mem_eras G h.pos).mp hi))).1]

/-- Raw projections only need the tests the global frame actually satisfies: an
eligible era, low residue in range, and left endpoint of the top tile at most `2*N`. -/
structure FrameIn (N i l t : ℕ) : Prop where
  eligible : Eligible G N i
  low_lt : l < lowP G i
  base_le : t * highP G i ≤ 2*N

lemma FrameIn.box {N i l t : ℕ} (h : FrameIn G N i l t) (hN : 1 ≤ N) :
    i < J G N+1 ∧ l < Lmax G N ∧ t < Hmax G N := by
  have hi := (mem_eras G hN).mpr h.eligible
  exact ⟨Nat.lt_succ_of_le (h.eligible.le_J G), h.low_lt.trans_le (le_sup' _ hi),
    (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Qpos G _)).mpr h.base_le)).trans_le (le_sup' (tops G N) hi)⟩

/- ## From era endpoints to the log-scale input of the schedule's cut theorem -/

abbrev T (N : ℕ) : ℝ := log (2*N : ℕ)

lemma J_tendsto : Tendsto (J G) atTop atTop :=
  G.site_tendsto.comp (tendsto_atTop_mono (fun n : ℕ ↦ show n ≤ 2*n by omega) tendsto_id)

private lemma T_tendsto : Tendsto T atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n : ℕ ↦ show n ≤ 2*n by omega) tendsto_id))

private lemma T_eq {N : ℕ} (h : 1 ≤ N) : T N = log 2 + log N := by
  rw [T, Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by exact_mod_cast Nat.ne_of_gt h)]

private lemma anchor_bracket {N : ℕ} (h : 1 ≤ N) :
    G.L (J G N) ≤ T N ∧ T N ≤ G.L (J G N + 1) := by
  refine ⟨log_le_log (QposR G _) (by exact_mod_cast G.site_spec (by omega : 1 ≤ 2*N)),
    log_le_log (Nat.cast_pos.mpr (by omega : 0 < 2*N)) ?_⟩
  exact_mod_cast (G.site_lt_next (2*N)).le

private lemma rate_absorb (q : ℝ) {a b d : ℝ} (hab : b < a) (hd : 0 < d) :
    ∀ᶠ j in atTop, q * G.rate a j ≤ d * G.rate b j := by
  have ht := (G.rate_tendsto (sub_pos.mpr hab)).const_mul q
  have ht' := ht.eventually_le_const (by simpa only [mul_zero] using hd : q*0 < d)
  filter_upwards [ht'] with j hj
  rw [← G.rate_ratio a b, ← mul_div_assoc] at hj
  exact (div_le_iff₀ (G.rate_pos b j)).mp hj

/-- A crude but universal lower bound for the clipping exponent. In particular,
logarithms of the number of eras and of the slab logarithm are affordable. -/
lemma sqrt_T_le (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ N : ℕ in atTop, sqrt (T N) / 2 ≤ F G N := by
  filter_upwards [(J_tendsto G).eventually hB, eventually_ge_atTop 2] with N hB hN
  let j := J G N
  have hN' : 1 ≤ N := by omega
  have hs : T N/2 ≤ log N := by
    rw [T_eq hN']; linarith [log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hN : (2:ℝ) ≤ N)]
  have h0 : 0 < T N := log_pos (by exact_mod_cast (show 1 < 2*N by omega))
  have hsq : (G.e j+1:ℝ)^2 ≤ T N := by
    refine le_trans (?_ : _ ≤ (j:ℝ)) ((G.le_L j).trans (anchor_bracket G hN').1)
    dsimp only [Geometry.growthBudget] at hB
    change 2*(G.e j+1)^4 ≤ j at hB
    have hle : (G.e j+1)^2 ≤ (G.e j+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
    exact_mod_cast hle.trans (by omega : (G.e j+1)^4 ≤ j)
  have hm := le_sqrt_of_sq_le hsq
  have hrate : 1 / sqrt (T N) ≤ G.f j := calc
    _ ≤ 1/(G.e j+1:ℝ) := one_div_le_one_div_of_le (by positivity) hm
    _ = G.rate 1 j := (G.e_rate_one j).symm
    _ ≤ _ := G.rate_antitone_exp (by norm_num) _
  calc sqrt (T N) / 2 = (1 / sqrt (T N)) * (T N / 2) := by
         field_simp [ne_of_gt (sqrt_pos.mpr h0)]; nlinarith [sq_sqrt h0.le]
       _ ≤ _ := mul_le_mul hrate hs (by positivity) (G.rate_pos _ _).le

lemma F_tendsto (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) : Tendsto (F G) atTop atTop := by
  apply tendsto_atTop_mono' _ (sqrt_T_le G hB)
  simpa [div_eq_mul_inv, mul_comm] using
    (Tendsto.const_mul_atTop (by norm_num : 0 < (2:ℝ)⁻¹) (tendsto_sqrt_atTop.comp T_tendsto))

lemma log_overhead (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, log (T N+1) ≤ d * F G N := by
  have ht := T_tendsto.atTop_add (tendsto_const_nhds (x := (1:ℝ)))
  have hl := ht.eventually ((isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).bound
    (show 0 < d/4 by positivity))
  filter_upwards [sqrt_T_le G hB, hl, T_tendsto.eventually_ge_atTop 1] with N hF h hT
  rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by linarith)),
    Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (by linarith) _), ← sqrt_eq_rpow] at h
  have hsq : sqrt (T N+1) ≤ 2*sqrt (T N) := sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [sq_sqrt (show 0 ≤ T N by linarith)]⟩
  calc _ ≤ (d/4) * sqrt (T N+1) := h
       _ ≤ d * F G N := by nlinarith [mul_le_mul_of_nonneg_left hsq hd.le,
                                       mul_le_mul_of_nonneg_left hF hd.le]

/-- Including the case of equality at the excluded upper endpoint of an era. The
site of an individual witness need not be `i`. -/
lemma eligible_near (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ N : ℕ in atTop, ∀ i, Eligible G N i →
      (1-4*G.κ (J G N))*G.L (J G N) ≤ G.L i ∧ J G N / 2 < G.lo i := by
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.mp G.upper_step
  have hjt := J_tendsto G
  filter_upwards [hjt.eventually (G.nearby hC hB), hjt.eventually hB,
    hjt.eventually_ge_atTop (2*i₀), (G.grow_e.comp hjt).eventually_ge_atTop 2,
    hjt.eventually (rate_absorb G (4*C) (a:=1) (b:=3/4) (d:=1) (by norm_num) (by norm_num)),
    ((G.rate_tendsto (s:=3/4) (by norm_num)).comp hjt).eventually_le_const (by norm_num : (0:ℝ)<1/16),
    eventually_ge_atTop 1] with N hnear hB hj he halpha hκ hN
  let j := J G N
  change G.κ j ≤ 1/16 at hκ
  have hk := (G.rate_pos (3/4) j).le
  have hL := G.L_nonneg j
  have hm : 2 ≤ (G.e j:ℝ) := by exact_mod_cast he
  have hκL : log 2 ≤ G.κ j * G.L j := by
    have hκ' := G.rate_antitone_exp (by norm_num : (3/4:ℝ) ≤ 1) j
    rw [G.e_rate_one] at hκ'
    have hnat : G.e j + 1 ≤ j := by
      change 2*(G.e j+1)^4 ≤ j at hB
      have hp : G.e j+1 ≤ (G.e j+1)^4 := Nat.le_self_pow (by decide) _
      omega
    have hmL := (Nat.cast_le (α:=ℝ)).mpr hnat |>.trans (G.le_L j)
    have h1 : 1 ≤ (1/(G.e j+1:ℝ))*G.L j := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; push_cast at hmL; linarith
    linarith [h1.trans (mul_le_mul_of_nonneg_right hκ' hL), log_two_lt_d9]
  have hS : (1-G.κ j)*G.L j ≤ log N := by
    have h := (anchor_bracket G hN).1
    rw [T_eq hN] at h; change G.L j ≤ _ at h
    linarith
  intro i hi
  have hij : i ≤ j := hi.le_J G
  have hi1 : (1-2*G.κ j)*G.L j ≤ G.L (i+1) := by
    have hl := log_le_log (rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _) hi.2
    rw [log_rpow (by exact_mod_cast (show 0 < N by omega))] at hl
    change (1-G.κ j)*log N ≤ G.L (i+1) at hl
    have H := mul_le_mul_of_nonneg_left hS (show 0 ≤ 1-G.κ j by linarith)
    nlinarith only [hl, H, mul_nonneg (sq_nonneg (G.κ j)) hL]
  have weak (k : ℕ) (h : (1-4*G.κ j)*G.L j ≤ G.L k) : G.L j ≤ (G.e j+1:ℝ)*G.L k := by
    have h2 : G.L j ≤ 2*G.L k := by
      nlinarith only [h, mul_le_mul_of_nonneg_right hκ hL, hL]
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (G.L_nonneg k))
  have half : j/2 ≤ i := by
    rcases eq_or_lt_of_le hij with rfl|hlt
    · exact Nat.div_le_self ..
    · have hh := (hnear (i+1) hlt (weak _ (by nlinarith only [hi1, mul_nonneg hk hL]))).1
      have hle := (G.lo_le_hi (i+1)).trans (G.hi_le (i+1))
      change j/2 < G.lo (i+1) at hh; omega
  have hei : (G.e j : ℝ) ≤ G.e i+1 := by exact_mod_cast (G.half_e j).trans (Nat.succ_le_succ (G.mono_e half))
  have hstep : 2*C/(G.e i+1:ℝ) ≤ G.κ j := by
    change (4*C)*G.rate 1 j ≤ 1*G.κ j at halpha
    rw [G.e_rate_one] at halpha
    calc 2*C/(G.e i+1:ℝ) ≤ 4*C/(G.e j+1:ℝ) := by
           apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
           nlinarith [mul_le_mul_of_nonneg_left hei hC, mul_nonneg (Nat.cast_nonneg (α:=ℝ) (G.e i)) hC]
         _ ≤ _ := by simpa only [mul_one_div, one_mul] using halpha
  change 2*i₀ ≤ j at hj
  have histep := hi₀ i (by omega)
  have hLi := G.strictMono_L.monotone hij
  have hp := (mul_le_mul_of_nonneg_right hstep (G.L_nonneg i)).trans (mul_le_mul_of_nonneg_left hLi hk)
  have hh : (1-4*G.κ j)*G.L j ≤ G.L i := by linarith only [hi1, histep, hp, mul_nonneg hk hL]
  exact ⟨hh, (hnear i hij (weak _ hh)).1⟩

/-- Minimal projection of the schedule author's relative log-cut estimates (one
fixed precision). This does not require that cuts be monotone across an epoch jump. -/
def CutEstimates (ε : ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ i ≤ j, (1-4*G.κ j)*G.L j ≤ G.L i →
    |G.L (G.lo i)-G.f j*G.L j| ≤ ε*(G.f j*G.L j) ∧
    (1-2*G.β j)*G.L j ≤ G.L (G.hi i)

private lemma log_tops_le {N i : ℕ} (hi : Eligible G N i) :
    log (tops G N i) ≤ log 2 + T N - G.L (G.hi i) := by
  have hu := QposR G (G.hi i)
  have hle : highP G i ≤ 2*N := (Qmono G (G.hi_le i)).trans hi.1
  have hx : (0:ℝ) < (2*N:ℕ) := hu.trans_le (by exact_mod_cast hle)
  have h1 : 1 ≤ ((2*N:ℕ):ℝ) / highP G i := (one_le_div hu).mpr (by exact_mod_cast hle)
  calc _ ≤ log (2*(((2*N:ℕ):ℝ) / highP G i)) := by
         apply log_le_log (by dsimp [tops]; positivity)
         dsimp only [tops]; rw [Nat.cast_add_one]; linarith [(Nat.cast_div_le (α:=ℝ) (m:=2*N) (n:=highP G i))]
       _ = _ := by rw [log_mul (by norm_num) (div_pos hx hu).ne', log_div hx.ne' hu.ne']; ring

/-- Relative errors at the anchor become relative errors at the **slab** scale
`F = f(J) * log N`. The upper bound is on the entire rounded top count, including
all the tiles up to `2*N` rather than just `N`. -/
theorem projected_logs (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    {d : ℝ} (hd : 0 < d) (cuts : CutEstimates G (d/4)) :
    ∀ᶠ N : ℕ in atTop, ∀ i, Eligible G N i →
      |G.L (G.lo i) - F G N| ≤ d * F G N ∧ log (tops G N i) ≤ d * F G N := by
  have hjt := J_tendsto G
  filter_upwards [eligible_near G hC hB, hjt.eventually cuts, hjt.eventually G.upper_step,
    hjt.eventually (rate_absorb G (2*C) (a:=1) (b:=1/4) (d:=d/16) (by norm_num) (by positivity)),
    hjt.eventually (rate_absorb G 2 (a:=1/2) (b:=1/4) (d:=d/16) (by norm_num) (by positivity)),
    (F_tendsto G hB).eventually_ge_atTop (4*log 2 / d), eventually_ge_atTop 2]
    with N hn hc hstep ha hb hF hN
  let j := J G N
  have hN' : 1 ≤ N := by omega
  have hS := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN')
  have hf := (G.rate_pos (1/4) j).le
  have hf' := G.rate_le_one (by norm_num : (0:ℝ) ≤ 1/4) j
  have hFpos := mul_nonneg hf hS
  have hpay := (div_le_iff₀ hd).mp hF
  have h2 : log 2 ≤ log N := log_le_log (by norm_num) (by exact_mod_cast hN : (2:ℝ) ≤ N)
  have hleft := (anchor_bracket G hN').1
  rw [T_eq hN'] at hleft
  change G.L j ≤ log 2 + log N at hleft
  have hLS : G.L j ≤ 2*log N := by linarith
  have hfLS := mul_le_mul_of_nonneg_left hLS hf
  have hL := G.L_nonneg j
  change 2*C*G.rate 1 j ≤ (d/16)*G.f j at ha
  rw [G.e_rate_one] at ha
  have ha' : (2*C/(G.e j+1:ℝ))*G.L j ≤ d*(G.f j*log N)/8 := by
    calc _ ≤ ((d/16)*G.f j)*G.L j := mul_le_mul_of_nonneg_right (by simpa only [mul_one_div] using ha) hL
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hfLS hd.le]
  change 2*G.β j ≤ (d/16)*G.f j at hb
  have hb' : (2*G.β j)*G.L j ≤ d*(G.f j*log N)/8 := by
    nlinarith only [mul_le_mul_of_nonneg_right hb hL, mul_le_mul_of_nonneg_left hfLS hd.le]
  have hr := (anchor_bracket G hN').2.trans hstep
  change T N ≤ (1+2*C/(G.e j+1:ℝ))*G.L j at hr
  have htl : T N - G.L j ≤ d*(G.f j*log N)/8 := by linarith only [hr,ha']
  have hlo : |G.L j-log N| ≤ d*(G.f j*log N)/4 := by
    rw [T_eq hN'] at hr
    change 4 * log 2 ≤ (G.f j*log N)*d at hpay
    rw [abs_le]; constructor <;> linarith only [hleft, hr, hpay, ha', mul_nonneg hd.le hFpos, log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  intro i hi
  obtain ⟨hc1,hc2⟩ := hc i (hi.le_J G) (hn i hi).1
  change |G.L (G.lo i)-G.f j*G.L j| ≤ _ at hc1
  change (1-2*G.β j)*G.L j ≤ G.L (G.hi i) at hc2
  constructor
  · calc |G.L (G.lo i)-F G N| ≤ |G.L (G.lo i)-G.f j*G.L j| + |G.f j*G.L j-F G N| := abs_sub_le ..
         _ ≤ (d/4)*(G.f j*G.L j) + |G.L j-log N| := by
           apply add_le_add hc1
           change |G.f j * G.L j - G.f j * log N| ≤ _
           rw [←mul_sub, abs_mul, abs_of_nonneg hf]
           exact mul_le_of_le_one_left (abs_nonneg _) hf'
         _ ≤ _ := by change _ ≤ d*(G.f j*log N); nlinarith only [hlo, mul_le_mul_of_nonneg_left hfLS hd.le, mul_nonneg hd.le hFpos]
  · change _ ≤ d*(G.f j*log N)
    change 4*log 2 ≤ (G.f j*log N)*d at hpay
    linarith only [log_tops_le G hi, htl, hc2, hb', hpay, mul_nonneg hd.le hFpos]

/-- One per-slab certificate; in particular no era-dependent eventual threshold. -/
theorem eventually_envelope (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    (cuts : CutEstimates G (1/400)) : ∀ᶠ N : ℕ in atTop, Envelope G N := by
  have hp := projected_logs G hC hB (d:=1/100) (by norm_num) (by convert cuts using 1; norm_num)
  filter_upwards [hp, log_overhead G hB (d:=1/100) (by norm_num),
    (F_tendsto G hB).eventually_ge_atTop 64, eventually_ge_atTop 1] with N h1 h2 hF hN
  refine ⟨hN,hF,?_,fun i hi ↦ ?_,fun i hi ↦ ?_⟩
  · have hj := (G.le_L (J G N)).trans (anchor_bracket G hN).1
    have hlog := log_le_log (by positivity : (0:ℝ) < (J G N+1:ℕ)) (by push_cast; linarith : ((J G N+1:ℕ):ℝ) ≤ T N+1)
    linarith only [hlog,h2]
  · linarith only [(h1 i hi).1]
  · linarith only [(h1 i hi).2]

/- ## Numeric charges of composite palettes and representation weights -/

/-- Actual product of the per-slot palette cardinalities over an era window. -/
def palette (K : ℕ → ℕ) (i : ℕ) : ℕ := ∏ k ∈ Ico (G.lo i) (G.hi i), K k

/-- Local, not aggregate, input: it must be supplied by the finite layer design.
The schedule alone puts no restriction at all on an arbitrary color cardinality. -/
def SlotBudget (K : ℕ → ℕ) : Prop := ∃ M : ℝ, 0 ≤ M ∧
  ∀ᶠ k in atTop, log (K k) ≤ M * G.rate 1 k * log (G.p k)

private lemma sum_log_prime (j : ℕ) : 2 * ∑ k ∈ range j, log (G.p k) = G.L j := by
  induction j with
  | zero => simp [Geometry.L]
  | succ j ih => rw [sum_range_succ, G.L_succ]; linarith

/-- A slot charge of order `log p / (e+1)` is negligible even on the smaller
`κ * log N` scale. The proof sums the charges at the slots' *own* stages. -/
theorem palette_small (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    {K : ℕ → ℕ} (hK : SlotBudget G K) {a d : ℝ} (ha : a < 1) (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, ∀ i, Eligible G N i →
      log (palette G K i) ≤ d * (G.rate a (J G N)*log N) := by
  obtain ⟨M,hM,hlocal⟩ := hK
  obtain ⟨K₀,hK₀⟩ := eventually_atTop.mp hlocal
  filter_upwards [eligible_near G hC hB, (J_tendsto G).eventually_ge_atTop (2*K₀),
    (J_tendsto G).eventually (rate_absorb G (2*M) ha hd), eventually_ge_atTop 2]
    with N hnear hJ hab hN
  let j := J G N
  have hS := log_nonneg (by exact_mod_cast (show 1≤N by omega) : (1:ℝ) ≤ N)
  have hLS : G.L j ≤ 2*log N := by
    have h := (anchor_bracket G (by omega : 1≤N)).1
    rw [T_eq (by omega)] at h; change G.L j ≤ _ at h
    linarith [log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hN : (2:ℝ) ≤ N)]
  intro i hi
  by_cases hz : palette G K i = 0
  · simp only [hz, Nat.cast_zero, log_zero]; exact mul_nonneg hd.le (mul_nonneg (G.rate_pos _ _).le hS)
  have hpos : ∀ k ∈ Ico (G.lo i) (G.hi i), (K k : ℝ) ≠ 0 := by
    intro k hk; exact_mod_cast (prod_ne_zero_iff.mp hz k hk)
  have hL (k : ℕ) (hk : k ∈ Ico (G.lo i) (G.hi i)) : j/2 ≤ k :=
    ((hnear i hi).2.le.trans (mem_Ico.mp hk).1)
  have hklog (k : ℕ) : 0 ≤ log (G.p k) := log_nonneg (by exact_mod_cast (G.prime k).one_le)
  have hcoeff (k : ℕ) (hk : k ∈ Ico (G.lo i) (G.hi i)) : G.rate 1 k ≤ 2*G.rate 1 j := by
    have he : (G.e j:ℝ) ≤ G.e k+1 := by exact_mod_cast (G.half_e j).trans (Nat.succ_le_succ (G.mono_e (hL k hk)))
    rw [G.e_rate_one, G.e_rate_one, mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) (G.e k)]
  have hsub : Ico (G.lo i) (G.hi i) ⊆ range j := by
    intro k hk; exact mem_range.mpr (((mem_Ico.mp hk).2.trans_le (G.hi_le i)).trans_le (hi.le_J G))
  have hfac := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hM) (G.rate_pos 1 j).le
  calc log (palette G K i) = ∑ k ∈ Ico (G.lo i) (G.hi i), log (K k) := by rw [palette, Nat.cast_prod, log_prod hpos]
       _ ≤ ∑ k ∈ Ico (G.lo i) (G.hi i), (2*M*G.rate 1 j)*log (G.p k) := by
         apply sum_le_sum; intro k hk
         have hLk := hL k hk
         change 2*K₀ ≤ j at hJ
         refine (hK₀ k (by omega)).trans (mul_le_mul_of_nonneg_right ?_ (hklog k))
         linarith only [mul_le_mul_of_nonneg_left (hcoeff k hk) hM]
       _ ≤ (2*M*G.rate 1 j) * ∑ k ∈ range j, log (G.p k) := by
         rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ hklog k)) hfac
       _ = M*G.rate 1 j * G.L j := by rw [←sum_log_prime G]; ring
       _ ≤ (2*M*G.rate 1 j) * log N := by nlinarith only [mul_le_mul_of_nonneg_left hLS (mul_nonneg hM (G.rate_pos 1 j).le)]
       _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hab hS

/-- The universal factor two per active slot is itself an affordable slot charge. -/
lemma binary_slotBudget (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) : SlotBudget G (fun _ ↦ 2) := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [G.step,hB] with j hj hB
  have hsq : (G.e j+1:ℝ)^2 ≤ G.L j := by
    apply le_trans _ (G.le_L j)
    change 2*(G.e j+1)^4 ≤ j at hB
    exact_mod_cast (Nat.pow_le_pow_right (by omega) (by decide : 2≤4)).trans (by omega : (G.e j+1)^4 ≤ j)
  have hs : (G.e j+1:ℝ) ≤ log (G.p j) := ((le_div_iff₀ (by positivity)).mpr (by linarith only [hsq])).trans hj.1
  have h1 : 1 ≤ G.rate 1 j * log (G.p j) := by
    rw [G.e_rate_one, one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  norm_num only [Nat.cast_ofNat, one_mul]; linarith [log_two_lt_d9]

/-- The maximum edge-weight bound needed for clipping, simultaneously including
short, long and boundary-crossing windows. -/
lemma weight_small (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    {d : ℝ} (hd : 0 < d) : ∀ᶠ N : ℕ in atTop, ∀ i, Eligible G N i →
      (2:ℝ)^(G.hi i-G.lo i) ≤ exp (d * F G N) := by
  filter_upwards [palette_small G hC hB (binary_slotBudget G hB) (a:=1/4) (by norm_num) hd] with N h
  intro i hi; apply (log_le_iff_le_exp (by positivity)).mp
  simpa only [palette, prod_const, Nat.card_Ico, Nat.cast_pow, Nat.cast_ofNat] using h i hi

lemma palette_weight (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    {K : ℕ → ℕ} (hK : SlotBudget G K) {d : ℝ} (hd : 0<d) :
    ∀ᶠ N : ℕ in atTop, ∀ i, Eligible G N i →
      (palette G K i:ℝ) * sqrt (T N) ≤ exp (d * F G N) := by
  filter_upwards [palette_small G hC hB hK (a:=1/4) (by norm_num) (show 0<d/2 by positivity),
    log_overhead G hB (show 0<d/2 by positivity), T_tendsto.eventually_ge_atTop 1]
    with N hK hlog hT
  intro i hi
  by_cases h0 : palette G K i = 0
  · simpa [h0] using exp_nonneg (d * F G N)
  have hp : 0 < (palette G K i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hs := sqrt_pos.mpr (show 0 < T N by linarith)
  apply (log_le_iff_le_exp (mul_pos hp hs)).mp
  rw [log_mul hp.ne' hs.ne']
  have hsl : sqrt (T N) ≤ T N+1 := sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (T N)]⟩
  have hki := hK i hi
  change log (palette G K i) ≤ d/2 * F G N at hki
  linarith [log_le_log hs hsl]

/-- Numeric master interface on a whole slab. `K` is the cardinality per slot;
`palette G K i` is the product, not its maximum. -/
structure Certificate (K : ℕ → ℕ) (N : ℕ) : Prop extends Envelope G N where
  paletteBound : ∀ i, Eligible G N i → (palette G K i:ℝ) * sqrt (T N) ≤ exp (F G N/64)
  edgeBound : ∀ i, Eligible G N i → (2:ℝ)^(G.hi i-G.lo i) ≤ exp (F G N)

theorem eventually_certificate (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    (cuts : CutEstimates G (1/400)) {K : ℕ → ℕ} (hK : SlotBudget G K) :
    ∀ᶠ N : ℕ in atTop, Certificate G K N := by
  filter_upwards [eventually_envelope G hC hB cuts, palette_weight G hC hB hK (d:=1/64) (by norm_num),
    weight_small G hC hB (d:=1) zero_lt_one] with N hen hp hw
  exact ⟨hen,by simpa only [one_div_mul_eq_div] using hp,by simpa only [one_mul] using hw⟩

theorem dyadic_certificate (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    (cuts : CutEstimates G (1/400)) {K : ℕ → ℕ} (hK : SlotBudget G K) :
    ∀ᶠ b : ℕ in atTop, Certificate G K (2^b) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually (eventually_certificate G hC hB cuts hK)

abbrev q (K : ℕ → ℕ) (B : ℕ → ℝ) (i t : ℕ) :=
  NearBox.activation B (palette G K i) (lowP G i) (highP G i) t
abbrev uncapped (K : ℕ → ℕ) (B : ℕ → ℝ) (i t : ℕ) :=
  NearBox.rawMass B (palette G K i) (lowP G i) (highP G i) t

lemma Certificate.activation {N : ℕ} {K : ℕ → ℕ} (H : Certificate G K N) {B : ℕ → ℝ}
    (hB : ∀ x, B x * sqrt x ≤ 1) {i l t : ℕ} (hv : FrameIn G N i l t) (ht : 0 < t) :
    q G K B i t = uncapped G K B i t ∧ uncapped G K B i t ≤ exp (-(7*F G N)/16) := by
  have hb := H.toEnvelope.budget G
  have hF := H.large
  have hlow := hb.modulus.trans (Nat.cast_le.mpr (Nat.le_of_dvd (Qpos G _) (D_dvd G H.pos hv.eligible)))
  have hx : 0 < ((t*highP G i:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos ht (Qpos G _)
  have hlog : log (t*highP G i:ℕ) ≤ T N := log_le_log hx (by exact_mod_cast hv.base_le)
  have hp := (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hlog) (Nat.cast_nonneg (palette G K i))).trans (H.paletteBound _ hv.eligible)
  exact ⟨NearBox.rawMass_eq_activation_of_budget hB _ (Qpos G _) ht (by linarith) hlow hp,
    NearBox.rawMass_budget hB _ (Qpos G _) ht (by linarith) hlow hp⟩

/-- Concrete cardinality and residue mass bounds for *any* finite family of
actual near frames. Inputs are only frame membership and uniqueness of raw coordinates. -/
theorem Certificate.raw_box {N : ℕ} {K : ℕ → ℕ} (H : Certificate G K N) {B : ℕ → ℝ}
    (hB : ∀ x, B x * sqrt x ≤ 1) {V : Type*} [DecidableEq V] (s : Finset V)
    (era low top : V → ℕ) (hv : ∀ v ∈ s, FrameIn G N (era v) (low v) (top v) ∧ 0 < top v)
    (hinj : Set.InjOn (fun v ↦ (era v,low v,top v)) ↑s) :
    (s.card:ℝ) ≤ exp (67*F G N/64) ∧ ∀ r : ℕ,
      ∑ v ∈ s.filter (fun v ↦ low v % D G N = r), q G K B (era v) (top v) ≤ exp (-F G N/3) := by
  have hbox := fun v hv' ↦ ((hv v hv').1.box G H.pos)
  have hb := H.toEnvelope.budget G
  refine ⟨NearBox.card_budget s era low top _ _ _ _ hbox hinj hb,fun r ↦ ?_⟩
  apply NearBox.mass_budget s era low top _ _ _ _ r hbox hinj hb
  intro v hv'
  have h := H.activation G hB (hv v hv').1 (hv v hv').2
  exact h.1.trans_le h.2

/-- Membership from a represented near integer inside its half-open era and tile.
The first conjunct may also be used directly in constructions using `site x`. -/
lemma frameIn_of_mem {N i l t x : ℕ} (hlo : period G.p i ≤ x) (hhi : x < period G.p (i+1))
    (hx : x ≤ 2*N) (hnear : (N:ℝ)^(1-G.κ (J G N)) ≤ x)
    (hl : l < lowP G i) (ht : t*highP G i ≤ x) : FrameIn G N i l t :=
  ⟨⟨hlo.trans hx,hnear.trans (by exact_mod_cast hhi.le)⟩,hl,ht.trans hx⟩

/-- Pay all powers of the dyadic index (e.g. for summability). -/
lemma dyadic_log_paid (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ b : ℕ in atTop, log b ≤ d * F G (2^b) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  filter_upwards [ht.eventually (log_overhead G hB (show 0<d/2 by positivity)),
    ((F_tendsto G hB).comp ht).eventually_ge_atTop (2*log 2/d), eventually_ge_atTop 1]
    with b hlog hpay hb
  have hτ : T (2^b) = log 2 + b*log 2 := by
    rw [T_eq (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have hbase : (b:ℝ) ≤ 2*(T (2^b)+1) := by rw [hτ]; nlinarith only [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) b), log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) b]
  have hp : 0 < T (2^b)+1 := by linarith [(by exact_mod_cast hb : (1:ℝ) ≤ b)]
  have hl := log_le_log (Nat.cast_pos.mpr hb) hbase
  rw [log_mul (by norm_num) hp.ne'] at hl
  have hpay' := (div_le_iff₀ hd).mp hpay
  change 2*log 2 ≤ F G (2^b)*d at hpay'
  linarith

theorem summable_dyadic (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    Summable (fun b : ℕ ↦ exp (-F G (2^b))) := by
  apply NearBox.summable_exp_neg
  filter_upwards [dyadic_log_paid G hB (d:=1/2) (by norm_num)] with b hb; linarith

/- ## Interfaces for the actual World products, and the stronger edge-weight bound -/

lemma card_palette (K : ℕ → ℕ) (i : ℕ) :
    Fintype.card ((k : ↥(Ico (G.lo i) (G.hi i))) → Fin (K k)) = palette G K i := by
  classical
  rw [Fintype.card_pi]; simp only [Fintype.card_fin]; exact prod_coe_sort _ K

lemma sqrt_high_div_low (i : ℕ) : sqrt ((highP G i:ℝ) / lowP G i) =
    ((∏ k ∈ Ico (G.lo i) (G.hi i), G.p k : ℕ):ℝ) := by
  have h := prod_range_mul_prod_Ico (fun k ↦ (G.p k)^2) (G.lo_le_hi i)
  rw [prod_pow (Ico (G.lo i) (G.hi i))] at h
  change lowP G i * (∏ k ∈ Ico (G.lo i) (G.hi i), G.p k)^2 = highP G i at h
  have hr : ((highP G i:ℝ) / lowP G i) = (((∏ k ∈ Ico (G.lo i) (G.hi i), G.p k:ℕ):ℝ))^2 := by
    rw [div_eq_iff (QposR G _).ne', mul_comm]; exact_mod_cast h.symm
  rw [hr,sqrt_sq (by positivity)]

/-- The same growth hypothesis pays *powers of the outer logarithm*, not just
subpowers of the much larger raw-context scale. Freeze the stage on the last half
of `[0,j]`, take logs of the lower step, and telescope. -/
lemma stage_vs_log (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) (A : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j in atTop, A*(G.e j+1:ℝ)^2 ≤ d*log (G.L j) := by
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp G.lower_step
  have ht : Tendsto (fun j ↦ (G.e j:ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp G.grow_e).atTop_add tendsto_const_nhds
  filter_upwards [hB,eventually_ge_atTop (2*k₀+2),ht.eventually_ge_atTop (2*A/d)] with j hB hj hmA
  let m := (G.e j:ℝ)+1
  have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α:=ℝ) (G.e j)]
  have hm : 0 < m := by linarith
  have hmul : 0 < 1+1/m := by positivity
  have hlog : 1/(m+1) ≤ log (1+1/m) := by
    calc _ = 1-(1+1/m)⁻¹ := by field_simp; ring
         _ ≤ _ := one_sub_inv_le_log_of_pos hmul
  have hΔ (k : ℕ) (hk : k ∈ Ico (j/2) j) :
      1/(m+1) ≤ log (G.L (k+1)) - log (G.L k) := by
    obtain ⟨hkL,hkU⟩ := mem_Ico.mp hk
    have hkpos := G.L_pos (by omega : 0<k)
    have hmk : (G.e k+1:ℝ) ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (G.mono_e hkU.le)
    have hd' := div_le_div_of_nonneg_left hkpos.le (by positivity : 0 < (G.e k+1:ℝ)) hmk
    have hst := hk₀ k (by omega)
    have h := log_le_log (mul_pos hmul hkpos) (show (1+1/m)*G.L k ≤ G.L (k+1) by
      rw [add_mul, one_mul, one_div_mul_eq_div]; linarith)
    rw [log_mul hmul.ne' hkpos.ne'] at h
    linarith only [h,hlog]
  have hsum := sum_le_sum hΔ
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, sum_Ico_sub (fun k ↦ log (G.L k)) (Nat.div_le_self j 2)] at hsum
  have hcount : m^4 ≤ ((j-j/2:ℕ):ℝ) := by
    change 2*(G.e j+1)^4 ≤ j at hB
    dsimp only [m]; exact_mod_cast (show (G.e j+1)^4 ≤ j-j/2 by omega)
  have hbase : 0 ≤ log (G.L (j/2)) := by
    apply log_nonneg; exact (show (1:ℝ)≤(j/2:ℕ) by exact_mod_cast (show 1≤j/2 by omega)).trans (G.le_L _)
  have hpow : m^3/2 ≤ log (G.L j) := calc
    _ ≤ m^4/(m+1) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hm1 (show 0 ≤ m^3 by positivity)]
    _ ≤ ((j-j/2:ℕ):ℝ)/(m+1) := div_le_div_of_nonneg_right hcount (by positivity)
    _ ≤ _ := by rw [mul_one_div] at hsum; linarith
  change 2*A/d ≤ m at hmA
  change A*m^2 ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hmA) (sq_nonneg m),
    mul_le_mul_of_nonneg_left hpow hd.le]

/-- The binary edge cap is subpolynomial in `log(2N)` for **every era up to the
anchor**, not just for eligible ones. It is therefore `o(log N)`, as needed for
boundedly many discarded classes. No palette hypothesis is used. -/
theorem all_edge_sublogpower (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    {d : ℝ} (hd : 0 < d) : ∀ᶠ N : ℕ in atTop, ∀ i ≤ J G N,
    (2:ℝ)^(G.hi i-G.lo i) ≤ (T N)^d := by
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp (G.window_width hC hB)
  filter_upwards [(J_tendsto G).eventually_ge_atTop 1, ((G.grow_e.comp (J_tendsto G)).eventually_ge_atTop k₀),
    (J_tendsto G).eventually (stage_vs_log G hB (1+4*C) hd), eventually_ge_atTop 2]
    with N hj he hstage hN
  let j := J G N
  have hpos := G.L_pos hj
  have hLS := (anchor_bracket G (by omega : 1 ≤ N)).1
  have hT := lt_of_lt_of_le hpos hLS
  intro i hi
  have hw : ((i-G.lo i:ℕ):ℝ) ≤ (1+4*C)*(G.e j+1:ℝ)^2 := by
    by_cases h : k₀ ≤ i
    · exact (hk₀ i h).trans (by gcongr; exact G.mono_e hi)
    · have h₀ : ((i-G.lo i:ℕ):ℝ) ≤ (G.e j:ℝ) := by
        change k₀ ≤ G.e j at he; exact_mod_cast (show i-G.lo i ≤ G.e j by omega)
      nlinarith [mul_nonneg hC (sq_nonneg (G.e j+1:ℝ)), sq_nonneg (G.e j:ℝ), Nat.cast_nonneg (α:=ℝ) (G.e j)]
  apply (log_le_log_iff (by positivity) (rpow_pos_of_pos hT _)).mp
  rw [log_pow,log_rpow hT]
  calc ((G.hi i-G.lo i:ℕ):ℝ)*log 2 ≤ (G.hi i-G.lo i:ℕ) :=
         mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])
       _ ≤ (i-G.lo i:ℕ) := by exact_mod_cast Nat.sub_le_sub_right (G.hi_le i) _
       _ ≤ (1+4*C)*(G.e j+1:ℝ)^2 := hw
       _ ≤ d*log (G.L j) := hstage
       _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_log hpos hLS) hd.le

/-- The baseline raw count costs `exp(F)`, **not** `exp(o(F))`. After fixing one
low residue the entire remaining rectangle costs `exp(o(F))`. These bounds concern
candidate counts, before taking any activation probabilities. -/
theorem projected_raw_costs (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    {d : ℝ} (hd : 0 < d) (cuts : CutEstimates G ((d/5)/4)) :
    ∀ᶠ N : ℕ in atTop,
      (((J G N+1)*Lmax G N*Hmax G N:ℕ):ℝ) ≤ exp ((1+d)*F G N) ∧
      (((J G N+1)*(Lmax G N/D G N+1)*Hmax G N:ℕ):ℝ) ≤ exp (d*F G N) := by
  let u := d/5
  have hu : 0 < u := by dsimp [u]; positivity
  filter_upwards [projected_logs G hC hB hu cuts, log_overhead G hB hu,
    (F_tendsto G hB).eventually_ge_atTop (log 2/u), eventually_ge_atTop 1] with N hc hlog hpay hN
  let f := F G N
  have hf : 0 ≤ f := mul_nonneg (G.rate_pos _ _).le (log_nonneg (by exact_mod_cast hN))
  have hj := (G.le_L (J G N)).trans (anchor_bracket G hN).1
  have hE : (J G N+1:ℕ) ≤ exp (u*f) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    exact (log_le_log (by positivity) (by push_cast; linarith : ((J G N+1:ℕ):ℝ) ≤ T N+1)).trans hlog
  obtain ⟨il,hil,hl⟩ := exists_mem_eq_sup' (eras_nonempty G N) (lowP G)
  obtain ⟨it,hit,ht⟩ := exists_mem_eq_sup' (eras_nonempty G N) (tops G N)
  obtain ⟨im,him,hm⟩ := exists_mem_eq_inf' (eras_nonempty G N) G.lo
  have hH : (Hmax G N:ℝ) ≤ exp (u*f) := by
    dsimp only [Hmax]; rw [ht]
    exact (log_le_iff_le_exp (by dsimp only [tops]; positivity)).mp (hc it ((mem_eras G hN).mp hit)).2
  have hD : 0 < (D G N:ℝ) := QposR G _
  have hL : 0 < (Lmax G N:ℝ) := by dsimp only [Lmax]; rw [hl]; exact QposR G _
  have hL' : log (Lmax G N) ≤ (1+u)*f := by
    dsimp only [Lmax]; rw [hl]; change G.L (G.lo il) ≤ (1+u)*F G N
    linarith only [(abs_le.mp (hc il ((mem_eras G hN).mp hil)).1).2]
  have hD' : (1-u)*f ≤ log (D G N) := by
    dsimp only [D]; rw [hm]; change (1-u)*F G N ≤ G.L (G.lo im)
    linarith only [(abs_le.mp (hc im ((mem_eras G hN).mp him)).1).1]
  have hR : (Lmax G N:ℝ)/D G N ≤ exp (2*u*f) := by
    apply (log_le_iff_le_exp (div_pos hL hD)).mp
    rw [log_div hL.ne' hD.ne']; linarith
  have h2 : (2:ℝ) ≤ exp (u*f) := by
    apply (log_le_iff_le_exp (by norm_num)).mp
    change log 2 ≤ u * F G N; linarith only [(div_le_iff₀ hu).mp hpay]
  have hquot : ((Lmax G N/D G N+1:ℕ):ℝ) ≤ exp (3*u*f) := calc
    _ ≤ exp (2*u*f)+1 := by rw [Nat.cast_add_one]; linarith [Nat.cast_div_le (m:=Lmax G N) (n:=D G N) (α:=ℝ)]
    _ ≤ 2*exp (2*u*f) := by linarith [one_le_exp (show 0 ≤ 2*u*f by positivity)]
    _ ≤ exp (u*f)*exp (2*u*f) := mul_le_mul_of_nonneg_right h2 (exp_nonneg _)
    _ = _ := by rw [←exp_add]; congr 1; ring
  have hL'' := (log_le_iff_le_exp hL).mp hL'
  constructor
  · rw [Nat.cast_mul,Nat.cast_mul]
    calc _ ≤ exp (u*f)*exp ((1+u)*f)*exp (u*f) := by gcongr
         _ ≤ _ := by rw [←exp_add,←exp_add,exp_le_exp]; change _ ≤ (1+d)*f; dsimp [u]; nlinarith only [mul_nonneg hd.le hf]
  · rw [Nat.cast_mul,Nat.cast_mul]
    calc _ ≤ exp (u*f)*exp (3*u*f)*exp (u*f) := by gcongr
         _ = _ := by rw [←exp_add,←exp_add]; change _ = exp (d*f); congr 1; dsimp [u]; ring

/- ## Instantiation on the actual schedule (f74 + f103) -/

/-- Adapter to the author's `nearby_cut_rates` in `Submission.ScheduleRates`.
The concrete public results below do not assume a log-cut estimate. -/
theorem schedule_cuts (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    {d : ℝ} (hd : 0 < d) : CutEstimates G d := by
  filter_upwards [G.nearby_cut_rates hC hB hd] with j hj
  intro i hij hi
  obtain ⟨hl₁,hl₂,hh,-⟩ := hj i hij hi
  exact ⟨abs_le.mpr ⟨by linarith only [hl₁],by linarith only [hl₂]⟩,hh⟩

/-- Simultaneous, arbitrary-precision near-era bounds on `[2^b,2^(b+1))`. -/
theorem dyadic_near_eras (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    {d : ℝ} (hd : 0 < d) : ∀ᶠ b : ℕ in atTop, ∀ i, Eligible G (2^b) i →
      |G.L (G.lo i) - F G (2^b)| ≤ d * F G (2^b) ∧
      log (tops G (2^b) i) ≤ d * F G (2^b) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
    (projected_logs G hC hB hd (schedule_cuts G hC hB (by positivity)))

/-- Slot budget from the local driver's tag-weighted entropy charge. -/
theorem slotBudget_of_tag_charge {t K : ℕ → ℕ} {ε : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ᶠ k in atTop, 1 ≤ t k ∧
      (t k:ℝ)*(1+log (K k)) ≤ ε k * log (G.p k) ∧ ε k ≤ M*G.rate 1 k) : SlotBudget G K := by
  refine ⟨M,hM,?_⟩
  filter_upwards [hc] with k hk
  calc log (K k) ≤ 1+log (K k) := by linarith
       _ ≤ (t k:ℝ)*(1+log (K k)) := le_mul_of_one_le_left (by linarith [log_natCast_nonneg (K k)]) (by exact_mod_cast hk.1)
       _ ≤ ε k * log (G.p k) := hk.2.1
       _ ≤ _ := mul_le_mul_of_nonneg_right hk.2.2 (log_natCast_nonneg _)

/-- Master theorem. There is one eventual threshold in `b` for all eras and all
positive near raw tiles on the slab. The sole non-geometric input is the slot palette. -/
theorem dyadic_master (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    {K : ℕ → ℕ} (hK : SlotBudget G K) : ∀ᶠ b : ℕ in atTop, Certificate G K (2^b) :=
  dyadic_certificate G hC hB (schedule_cuts G hC hB (by norm_num)) hK

/-- The geometric count of all raw boxes, or all boxes of one specified residue,
requires no palette assumption. -/
theorem dyadic_raw_costs (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    {d : ℝ} (hd : 0 < d) : ∀ᶠ b : ℕ in atTop, let N := 2^b
      (((J G N+1)*Lmax G N*Hmax G N:ℕ):ℝ) ≤ exp ((1+d)*F G N) ∧
      (((J G N+1)*(Lmax G N/D G N+1)*Hmax G N:ℕ):ℝ) ≤ exp (d*F G N) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
    (projected_raw_costs G hC hB hd (schedule_cuts G hC hB (by positivity)))

end
end Erdos66.ScheduleNear
