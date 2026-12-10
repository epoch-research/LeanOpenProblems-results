import Submission.Schedule

/-! # Numerical scales for the medium-far graph

All scales are based on the *top* of the ambient slab, not on the individual
representation. In particular the separation result applies across different
summands. The factor four in `cap` allows a clipped whole tile at the near boundary.
-/

namespace Erdos66.FarScales

open Filter Schedule

variable {C : ℝ} (G : Geometry C)

noncomputable abbrev J (N : ℕ) := G.site (2*N)
noncomputable abbrev S (N : ℕ) := Real.log (N : ℝ)
noncomputable abbrev Z (N : ℕ) := G.κ (J G N) * S N / 1000
noncomputable abbrev tiny (N : ℕ) := Real.exp (G.f (J G N) * S N / 8)
noncomputable abbrev cap (N : ℕ) := 4 * Real.exp ((1 - G.κ (J G N)) * S N)

private lemma period_pos' (i : ℕ) : 0 < (period G.p i : ℝ) := by
  exact_mod_cast period_pos (fun j ↦ (G.prime j).two_le) i

private lemma exp_L (i : ℕ) : Real.exp (G.L i) = period G.p i :=
  Real.exp_log (period_pos' G i)

private lemma log_site_le {z : ℕ} (hz : 0 < z) : G.L (G.site z) ≤ Real.log z :=
  Real.log_le_log (period_pos' G _) (by exact_mod_cast G.site_spec hz)

private lemma log_lt_succ {z : ℕ} (hz : 0 < z) : Real.log z < G.L (G.site z + 1) :=
  Real.log_lt_log (by exact_mod_cast hz) (by exact_mod_cast G.site_lt_next z)

lemma tendsto_J : Tendsto (J G) atTop atTop :=
  G.site_tendsto.comp (tendsto_atTop_mono (fun n : ℕ ↦ show n ≤ 2*n by omega) tendsto_id)

lemma tendsto_S : Tendsto S atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma slab_log {N : ℕ} (hN : 0 < N) : G.L (J G N) ≤ S N + Real.log 2 := by
  have h := log_site_le G (show 0 < 2*N by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at h
  simpa [add_comm] using h

/-- The growth budget already makes every square-root-log cost affordable by `κ S`.
This deliberately uses only `κ ≥ 1/(e+1)`. -/
lemma eventually_sqrt_le (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ N in atTop, Real.sqrt (S N) ≤ G.κ (J G N) * S N := by
  filter_upwards [(tendsto_J G).eventually hB,tendsto_S.eventually_ge_atTop 1,
      eventually_ge_atTop 1] with N hb hS hN
  let j := J G N
  let m := (G.e j + 1 : ℝ)
  have hm : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α:=ℝ) (G.e j)]
  have hm0 : 0 < m := by linarith
  have h4 : 2*m^4 ≤ (j:ℝ) := by
    dsimp only [m]; change 2*(G.e j + 1)^4 ≤ j at hb; exact_mod_cast hb
  have hj : (j:ℝ) ≤ 2*S N := by
    linarith [(G.le_L j).trans (slab_log G hN),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h2 : m^2 ≤ S N := by linarith [pow_le_pow_right₀ hm (by decide : 2 ≤ 4)]
  have hroot : Real.sqrt (S N) * m ≤ S N := by
    calc _ ≤ Real.sqrt (S N) * Real.sqrt (S N) := by gcongr; exact Real.le_sqrt_of_sq_le h2
         _ = _ := Real.mul_self_sqrt (by linarith)
  calc Real.sqrt (S N) ≤ S N / m := (le_div_iff₀ hm0).mpr hroot
       _ = G.rate 1 j * S N := by rw [G.e_rate_one]; dsimp [m]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (G.rate_antitone_exp (by norm_num) j) (by linarith)

lemma tendsto_kappa_mul (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    Tendsto (fun N ↦ G.κ (J G N) * S N) atTop atTop :=
  tendsto_atTop_mono' _ (eventually_sqrt_le G hB) (Real.tendsto_sqrt_atTop.comp tendsto_S)

lemma tendsto_tiny (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    Tendsto (tiny G) atTop atTop := by
  have h : Tendsto (fun N ↦ G.f (J G N) * S N) atTop atTop :=
    tendsto_atTop_mono' _ (by
      filter_upwards [tendsto_S.eventually_ge_atTop 0] with N hN
      exact mul_le_mul_of_nonneg_right (G.rate_antitone_exp (by norm_num) _) hN) (tendsto_kappa_mul G hB)
  exact Real.tendsto_exp_atTop.comp (h.atTop_div_const (by norm_num : (0:ℝ) < 8))

/-- Grouping by two eras and a size band costs at most one unit `Z` in the exponent. -/
lemma eventually_grouping (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ N in atTop, 3 * Real.log (4 + 4*S N) ≤ Z G N := by
  have hlog := (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).bound
    (by norm_num : (0:ℝ) < 1/6000)
  filter_upwards [eventually_sqrt_le G hB,tendsto_S.eventually hlog,tendsto_S.eventually_ge_atTop 8]
    with N hb hl hS
  simp only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ S N))] at hl
  have hh : 4 + 4*S N ≤ S N^2 := by nlinarith [sq_nonneg (S N-4)]
  have h := Real.log_le_log (by linarith : 0 < 4 + 4*S N) hh
  rw [Real.log_pow] at h
  dsimp only [Z]; push_cast at h; linarith

/-- Any fixed coefficient can be absorbed by moving to a strictly smaller rate exponent. -/
private lemma eventually_rate_sep (A : ℝ) {a b : ℝ} (hab : b < a) :
    ∀ᶠ j in atTop, A * G.rate a j ≤ G.rate b j := by
  have ht : Tendsto (fun j ↦ A * G.rate (a-b) j) atTop (nhds 0) := by
    simpa using (G.rate_tendsto (sub_pos.mpr hab)).const_mul A
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < 1)] with j hj
  rw [← G.rate_ratio, ← mul_div_assoc] at hj
  simpa using (div_le_iff₀ (G.rate_pos _ _)).mp hj

/-- Two budgets independent of the particular representation: the grouping cost and
the upper-scale bound even for twice the entire clipped far cap. -/
structure Slab (N : ℕ) : Prop where
  pos : 0 < Z G N
  grouping : 3*Real.log (4 + 4*S N) ≤ Z G N
  twice_cap : 2*cap G N ≤ (N:ℝ) * Real.exp (-6*Z G N)

theorem eventually_slab (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ N in atTop, Slab G N := by
  filter_upwards [eventually_grouping G hB,(tendsto_kappa_mul G hB).eventually_ge_atTop 100,
      eventually_ge_atTop 1] with N hg hκ hN
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  refine ⟨by dsimp only [Z]; linarith, hg, ?_⟩
  calc 2*cap G N = Real.exp (Real.log 8 + (1 - G.κ (J G N))*S N) := by
         rw [Real.exp_add, Real.exp_log (by norm_num)]; dsimp only [cap]; ring
       _ ≤ Real.exp (S N + -6*Z G N) := by
         apply Real.exp_le_exp.mpr; dsimp only [Z]
         linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
       _ = _ := by rw [Real.exp_add]; simp only [S,Real.exp_log hN']

/-- Move a finite exceptional set of era indices below *all* operands above `tiny`. -/
private lemma uniform_sites (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) {P : ℕ → Prop}
    (hP : ∀ᶠ i in atTop, P i) :
    ∀ᶠ N in atTop, ∀ t : ℕ, tiny G N ≤ t → P (G.site t) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (G.site_tendsto.eventually hP)
  filter_upwards [(tendsto_tiny G hB).eventually_ge_atTop (K:ℝ)] with N hN
  exact fun t ht ↦ hK t (by exact_mod_cast hN.trans ht)

private lemma eventually_coarse (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ i in atTop, G.L (i+1) ≤ 2*G.L i ∧ G.f i*G.L i ≤ 2*G.L (G.lo i) := by
  have he := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp G.grow_e
  filter_upwards [G.upper_step,G.both_brackets hC hB,he.eventually_ge_atTop (4*C)] with i hu hb he
  change 4*C ≤ (G.e i:ℝ) at he
  have hm : 0 < (G.e i+1:ℝ) := by positivity
  have h₂ : 2*C/(G.e i+1:ℝ) ≤ 1 := (div_le_one hm).mpr (by linarith)
  have h₄ : 4*C/(G.e i+1:ℝ) ≤ 1 := (div_le_one hm).mpr (by linarith)
  exact ⟨hu.trans (mul_le_mul_of_nonneg_right (by linarith) (G.L_nonneg _)),
    hb.2.2.2.1.trans (mul_le_mul_of_nonneg_right (by linarith) (G.L_nonneg _))⟩

private lemma kappa_le_f_sq (j : ℕ) : G.κ j ≤ (G.f j)^2 := by
  calc G.κ j ≤ G.β j := G.rate_antitone_exp (by norm_num) _
       _ = (G.f j)^2 := by
         dsimp only [Geometry.β,Geometry.f,Geometry.rate]
         rw [sq,←Real.rpow_add (by positivity)]; norm_num

/-- Information common to either operand once it is above the tiny range. -/
structure Operand (N t : ℕ) : Prop where
  site_le : G.site t ≤ J G N
  ancient : J G N / 2 < G.lo (G.site t)
  stage : G.e (J G N) ≤ G.e (G.site t) + 1
  low_period : Real.exp (6*Z G N) ≤ (period G.p (G.lo (G.site t)) : ℝ)

/-- The lower threshold is large enough not just for `nearby` but for an
exponentially large low period. Uniform in the entire interval `[tiny, 2N]`. -/
theorem eventually_operand (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ N in atTop, ∀ t : ℕ, tiny G N ≤ t → t ≤ 2*N → Operand G N t := by
  filter_upwards [(tendsto_J G).eventually (G.nearby hC hB),
    (tendsto_J G).eventually (eventually_rate_sep G 32 (by norm_num : (1/4:ℝ) < 1)),
    uniform_sites G hB (eventually_coarse G hC hB),tendsto_S.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with N hnear hf hc hS hN
  intro t ht htN
  let j := J G N
  let i := G.site t
  have ht' : 0 < (t:ℝ) := (Real.exp_pos _).trans_le ht
  have ht0 : 0 < t := by exact_mod_cast ht'
  have hij : i ≤ j := G.site_mono htN
  have hs : 0 ≤ S N := by linarith
  have hl : G.f j*S N/8 ≤ Real.log t := by
    apply Real.exp_le_exp.mp; rw [Real.exp_log ht']; exact ht
  have h₀ := hc t ht
  have h₁ : G.f j*S N ≤ 16*G.L i := by linarith [(log_lt_succ G ht0).le.trans h₀.1]
  have h₂ : 32 ≤ G.f j * (G.e j+1:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < (G.e j+1:ℝ))).mp
    simpa only [G.e_rate_one,mul_one_div] using hf
  have hJ : G.L j ≤ 2*S N := by
    linarith [slab_log G hN,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hcomp : G.L j ≤ (G.e j+1:ℝ)*G.L i := by
    nlinarith only [hJ,mul_le_mul_of_nonneg_right h₂ hs,
      mul_le_mul_of_nonneg_left h₁ (show 0≤(G.e j+1:ℝ) by positivity)]
  obtain ⟨ha,he⟩ := hnear i hij hcomp
  refine ⟨hij,ha,he,?_⟩
  have h₃ : G.f j*G.L i ≤ 2*G.L (G.lo i) :=
    (mul_le_mul_of_nonneg_right (G.rate_antitone (by norm_num) hij) (G.L_nonneg i)).trans h₀.2
  have h₄ : G.κ j*S N ≤ (G.f j)^2*S N := mul_le_mul_of_nonneg_right (kappa_le_f_sq G j) hs
  apply (Real.exp_le_exp.mpr ?_).trans_eq (exp_L G (G.lo i))
  change 6 * (G.κ j*S N/1000) ≤ G.L (G.lo i)
  nlinarith only [h₄,h₃,mul_le_mul_of_nonneg_left h₁ (G.rate_pos (1/4) j).le,
    mul_nonneg (G.rate_pos (3/4) j).le hs]

private lemma hi_log_le (k : ℕ) : G.L (G.hi k) ≤ (1 - G.β k)*G.L k := by
  apply cut_spec
  simpa only [Geometry.L,period_zero,Nat.cast_one,Real.log_one] using
    mul_nonneg (sub_nonneg.mpr (G.rate_le_one (by norm_num : (0:ℝ) ≤ 1/2) k)) (G.L_nonneg k)

private lemma lo_log_le (i : ℕ) : G.L (G.lo i) ≤ G.f i*G.L i := by
  apply (G.strictMono_L.monotone (min_le_right ..)).trans (cut_spec ?_)
  simpa only [Geometry.L,period_zero,Nat.cast_one,Real.log_one] using
    mul_nonneg (G.rate_pos (1/4) i).le (G.L_nonneg i)

private lemma eventually_twice_tiny_le : ∀ᶠ N in atTop, 2*tiny G N ≤ (N:ℝ) := by
  filter_upwards [tendsto_S.eventually_ge_atTop 8,eventually_ge_atTop 1] with N hS hN
  calc 2*tiny G N = Real.exp (Real.log 2 + G.f (J G N)*S N/8) := by
         rw [Real.exp_add,Real.exp_log (by norm_num)]
       _ ≤ Real.exp (S N) := by
         apply Real.exp_le_exp.mpr
         linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
           mul_le_mul_of_nonneg_right (G.rate_le_one (by norm_num : (0:ℝ) ≤ 1/4) (J G N))
             (show 0≤S N by linarith)]
       _ = _ := Real.exp_log (by exact_mod_cast hN)

private lemma site_lt_of_lt_period {z k : ℕ} (hk : 0 < k) (hz : (z:ℝ) < period G.p k) :
    G.site z < k := by
  rcases Nat.eq_zero_or_pos z with rfl|hpos
  · have h : G.site 0 ≤ 0 := Nat.findGreatest_le _
    omega
  · by_contra! h
    have hl := (G.strictMono_L.monotone h).trans (log_site_le G hpos)
    have := Real.exp_le_exp.mpr hl
    rw [exp_L,Real.exp_log (by exact_mod_cast hpos)] at this
    exact hz.not_ge this

/-- Right-operand bounds are independent of the partner and of the target `n`.
Even a left operand from a *different* representation is strictly earlier. -/
structure Right (N y : ℕ) : Prop extends Operand G N y where
  cap_lt : cap G N < (period G.p (G.site y) : ℝ)
  cross : ∀ x' : ℕ, (x':ℝ) ≤ cap G N → G.site x' < G.site y
  high_period : (period G.p (G.hi (G.site y)) : ℝ) ≤ (N:ℝ) * Real.exp (-6*Z G N)

/-- Uniformly for *every* right magnitude in `[N/2, 2N]`, the factor-four left
cap lies below its era boundary, and its high period has the required slack. -/
theorem eventually_right (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ N in atTop, ∀ y : ℕ, N ≤ 2*y → y ≤ 2*N → Right G N y := by
  filter_upwards [eventually_operand G hC hB, eventually_twice_tiny_le G,
    (tendsto_J G).eventually (eventually_rate_sep G (64*C) (by norm_num : (3/4:ℝ)<1)),
    uniform_sites G hB G.upper_step, (tendsto_kappa_mul G hB).eventually_ge_atTop 100,
    tendsto_S.eventually_ge_atTop 1, eventually_ge_atTop 1] with N hop htiny hsep hstep hκ hS hN
  intro y hNy hyN
  let j := J G N
  let k := G.site y
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hy0 : 0 < y := by omega
  have hy' : 0 < (y:ℝ) := by exact_mod_cast hy0
  have hNy' : (N:ℝ) ≤ 2*(y:ℝ) := by exact_mod_cast hNy
  have ht : tiny G N ≤ y := by linarith
  have ho := hop y ht hyN
  have hL : G.L k ≤ S N + Real.log 2 := (G.strictMono_L.monotone ho.site_le).trans (slab_log G hN)
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have h₄ : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))]
  have hκ0 : 0 ≤ G.κ j := (G.rate_pos _ _).le
  have hmk : 0 < (G.e k+1:ℝ) := by positivity
  have hmj : 0 < (G.e j+1:ℝ) := by positivity
  have he : (G.e j:ℝ) ≤ G.e k+1 := by exact_mod_cast ho.stage
  have hm : (G.e j+1:ℝ) ≤ 2*(G.e k+1:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) (G.e k)]
  have hs₁ : 64*C / (G.e j+1:ℝ) ≤ G.κ j := by simpa only [G.e_rate_one,mul_one_div] using hsep
  have hs₂ : 2*C / (G.e k+1:ℝ) ≤ G.κ j/16 := by
    apply (div_le_iff₀ hmk).mpr
    nlinarith only [(div_le_iff₀ hmj).mp hs₁,mul_le_mul_of_nonneg_left hm hκ0]
  have hlog : S N ≤ Real.log 2 + Real.log y := by
    simpa only [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hy'.ne'] using Real.log_le_log hN' hNy'
  have hly : Real.log y ≤ G.L k + G.κ j*S N/8 := by
    calc Real.log y ≤ (1 + 2*C/(G.e k+1:ℝ))*G.L k := (log_lt_succ G hy0).le.trans (hstep y ht)
         _ = G.L k + (2*C/(G.e k+1:ℝ))*G.L k := by ring
         _ ≤ G.L k + (G.κ j/16)*(2*S N) := by
           apply add_le_add_right; exact mul_le_mul hs₂ (by linarith) (G.L_nonneg k) (by positivity)
         _ = _ := by ring
  have hcap : cap G N < (period G.p k : ℝ) := by
    calc cap G N = Real.exp (Real.log 4 + (1-G.κ j)*S N) := by rw [Real.exp_add,Real.exp_log (by norm_num)]
         _ < Real.exp (G.L k) := by
           apply Real.exp_lt_exp.mpr
           change 100 ≤ G.κ j*S N at hκ
           linarith only [hκ,hly,hlog,h₂,h₄]
         _ = _ := exp_L G k
  have hk : 0 < k := by
    have ha := ho.ancient; have hh := (G.lo_le_hi k).trans (G.hi_le k); change J G N/2 < G.lo k at ha; omega
  refine ⟨ho,hcap,fun x' hx' ↦ site_lt_of_lt_period G hk (hx'.trans_lt hcap),?_⟩
  have hb : G.κ j ≤ G.β k := (G.rate_antitone_exp (by norm_num) j).trans (G.rate_antitone (by norm_num) ho.site_le)
  have hbase : 0 ≤ 1-G.κ j := sub_nonneg.mpr (G.rate_le_one (by norm_num) j)
  have hhi : G.L (G.hi k) ≤ (1-G.κ j)*(S N + Real.log 2) :=
    (hi_log_le G k).trans (mul_le_mul (sub_le_sub_left hb 1) hL (G.L_nonneg k) hbase)
  calc (period G.p (G.hi k) : ℝ) = Real.exp (G.L (G.hi k)) := (exp_L G _).symm
       _ ≤ Real.exp (S N + -6*Z G N) := by
         apply Real.exp_le_exp.mpr; change _ ≤ S N + -6*(G.κ j*S N/1000)
         change 100 ≤ G.κ j*S N at hκ
         linarith only [h₂,hκ,hhi,mul_nonneg hκ0 (show 0≤Real.log 2 by positivity)]
       _ = _ := by rw [Real.exp_add]; simp only [S,Real.exp_log hN']

/-- Only the cut comparison for this particular pair is needed. The exponent jump
costs at most `b/a ≤ 1 + 1/a` when the stage changes by at most one; a single
step of `L` already pays for it. No global cut monotonicity assumption. -/
private lemma cuts_of_stage {i k : ℕ} (hik : i < k) (he : G.e k ≤ G.e i + 1)
    (hs : G.L i/(G.e i+1:ℝ) ≤ G.L (i+1) - G.L i) :
    G.lo i ≤ G.lo k ∧ G.hi i ≤ G.hi k := by
  let a := (G.e i+1:ℝ)
  let b := (G.e k+1:ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a ≤ b := by dsimp [a,b]; exact_mod_cast (Nat.succ_le_succ (G.mono_e hik.le))
  have hba : b ≤ a+1 := by dsimp [a,b]; exact_mod_cast (Nat.succ_le_succ he)
  have hf : G.f i/G.f k ≤ b/a := by
    change a ^ (-(1/4):ℝ) / b ^ (-(1/4):ℝ) ≤ b/a
    rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le, inv_div_inv, ← Real.div_rpow hb.le ha.le]
    exact Real.rpow_le_self_of_one_le ((one_le_div ha).mpr hab) (by norm_num)
  have hh : G.f i ≤ (1+1/a)*G.f k := by
    apply (div_le_iff₀ (G.rate_pos _ _)).mp
    calc G.f i/G.f k ≤ b/a := hf
         _ ≤ (a+1)/a := by gcongr
         _ = _ := by rw [add_div,div_self ha.ne']
  have hl : G.f i*G.L i ≤ G.f k*G.L k := by
    calc _ ≤ ((1+1/a)*G.f k)*G.L i := mul_le_mul_of_nonneg_right hh (G.L_nonneg _)
         _ = G.f k * (G.L i + G.L i/a) := by ring
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_left _ (G.rate_pos _ _).le
           exact (by linarith only [hs] : G.L i + G.L i/a ≤ G.L (i+1)).trans (G.strictMono_L.monotone hik)
  have hhi : G.hi i ≤ G.hi k := by
    apply le_cut ((G.hi_le i).trans hik.le)
    exact (hi_log_le G i).trans (mul_le_mul (sub_le_sub_left (G.rate_antitone (by norm_num) hik.le) 1)
      (G.strictMono_L.monotone hik.le) (G.L_nonneg i) (sub_nonneg.mpr (G.rate_le_one (by norm_num) k)))
  exact ⟨le_min ((G.lo_le_hi i).trans hhi)
    (le_cut ((G.lo_le_hi i).trans ((G.hi_le i).trans hik.le)) ((lo_log_le G i).trans hl)),hhi⟩

/-- Certificate for a single representation, with `y = n-x`. `right.cross` is
an all-left-vertices statement, not merely `site_lt` for this edge. -/
structure Medium (N n x : ℕ) : Prop where
  pos : 0 < x
  le_sub : x ≤ n-x
  sub_le : n-x ≤ 2*N
  le_twice_sub : N ≤ 2*(n-x)
  left : Operand G N x
  right : Right G N (n-x)
  site_lt : G.site x < G.site (n-x)
  cuts : G.lo (G.site x) ≤ G.lo (G.site (n-x)) ∧ G.hi (G.site x) ≤ G.hi (G.site (n-x))
  scale : max (2*(x:ℝ)) (period G.p (G.hi (G.site (n-x))) : ℝ) ≤ (N:ℝ) * Real.exp (-6*Z G N)

/-- The slab data, including bounds for every representation in its medium-far range. -/
structure Certificate (N : ℕ) : Prop extends Slab G N where
  medium : ∀ {n x : ℕ}, N ≤ n → n ≤ 2*N → tiny G N ≤ x → (x:ℝ) ≤ cap G N → Medium G N n x

/-- Main numerical interface. All exceptional thresholds are uniform in `n`, `x`,
and the `x'` tested by `right.cross`. The only schedule hypothesis besides `0 ≤ C`
is the original polynomial growth budget. -/
theorem eventually_medium (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ N in atTop, Certificate G N := by
  filter_upwards [eventually_slab G hB,eventually_operand G hC hB,eventually_right G hC hB,
    uniform_sites G hB G.lower_step] with N hsl hop hr hstep
  refine ⟨hsl,?_⟩
  intro n x hNn hnN htx hxc
  have hx' : 0 < (x:ℝ) := (Real.exp_pos _).trans_le htx
  have hx : 0 < x := by exact_mod_cast hx'
  have hsc : 2*(x:ℝ) ≤ (N:ℝ)*Real.exp (-6*Z G N) :=
    (mul_le_mul_of_nonneg_left hxc (by norm_num : (0:ℝ) ≤ 2)).trans hsl.twice_cap
  have h2 : 2*x ≤ N := by
    have h := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) N)
      (Real.exp_le_one_iff.mpr (show -6*Z G N ≤ 0 by linarith [hsl.pos]))
    exact_mod_cast hsc.trans h
  let y := n-x
  have hxy : x ≤ y := by dsimp [y]; omega
  have hyN : y ≤ 2*N := (Nat.sub_le ..).trans hnN
  have hNy : N ≤ 2*y := by dsimp [y]; omega
  have hleft := hop x htx (hxy.trans hyN)
  have hright := hr y hNy hyN
  have hik := hright.cross x hxc
  have heki := (G.mono_e hright.site_le).trans hleft.stage
  exact ⟨hx,hxy,hyN,hNy,hleft,hright,hik,cuts_of_stage G hik heki (hstep x htx),
    max_le hsc hright.high_period⟩

/-- The same single certificate on dyadic slabs. -/
theorem dyadic_medium (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ j : ℕ in atTop, Certificate G (2^j) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually (eventually_medium G hC hB)

end Erdos66.FarScales
