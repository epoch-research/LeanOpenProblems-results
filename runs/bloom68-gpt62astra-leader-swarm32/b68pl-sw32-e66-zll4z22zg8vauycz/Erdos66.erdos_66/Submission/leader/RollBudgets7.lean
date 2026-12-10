import Submission.Base
import Submission.NestedTilt7

/-! # Stage budgets for the rolling model

The good part is tested once per compressed signature and with fixed row
clipping, whereas the bad and remote parts are tested for every target and
with a larger clipping level.  All bounds in this file are uniform in the
finite horizon of the mask table. -/

namespace Erdos66.Roll.Budget7
open Real Filter Finset

/-- The common logarithmic target scale for all tests in one epoch. -/
noncomputable def scale (M : Model) (t : ℕ) : ℝ := log (M.N t)

/-- The common logarithmic entropy scale for all tests in one near epoch.
It must use the *same* prefix as the near star bound. -/
noncomputable def marginLog (M : Model) (t : ℕ) : ℝ := log (M.L t)

/-- Large-deviation exponent in the convenient common `exp (-d)` form.
Take tilt `d/B`. -/
theorem nested_high {b B μ x d : ℝ} (hb : 0 < b) (hB : 0 < B) (hx : 0 < x)
    (hμ : 0 ≤ μ) (hd : 4 ≤ d) (hsmall : μ ≤ x * exp (-d)) (hcap : b ≤ B * exp (-d)) :
    Slots.Psi b (Slots.Psi B (d/B))*μ - (d/B)*x ≤ -(x*d)/(4*B) := by
  let m := x * exp (-d)
  have hm : 0 < m := mul_pos hx (exp_pos _)
  have hmx : m ≤ x := mul_le_of_le_one_right hx.le (exp_le_one_iff.mpr (by linarith))
  have hl : log (x/m) = d := by
    dsimp [m]; rw [log_div hx.ne' hm.ne', log_mul hx.ne' (exp_pos _).ne', log_exp]; ring
  have hh := Slots.psi_nested_rare hb hB hm hμ hsmall hmx
    (show b*x ≤ B*m by have := mul_le_mul_of_nonneg_right hcap hx.le; dsimp [m]; linarith)
  rw [hl] at hh
  refine hh.trans ?_
  field_simp
  nlinarith [mul_nonneg hx.le (show 0 ≤ d-4 by linarith)]

/-- Paying exponentially many row tests leaves a prescribed exponent. -/
theorem pay_count {P A h v : ℝ} (hv : v ≤ exp P) (ha : h+P ≤ A) :
    v * exp (-A) ≤ exp (-h) := by
  calc
    _ ≤ exp P * exp (-A) := by gcongr
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)

/-- The elementary row-Chernoff exponent at normalized row cap `exp (-z)`.
Useful for replacing `V*exp (1 - (B/W)*z)` by the slightly weaker uniform form. -/
theorem clip_absorb_one {z B W : ℝ} (h : 2 ≤ (B/W)*z) :
    1 - (B/W)*z ≤ -((B/W)*(z/2)) := by linarith

/-- Near good tests: pay for the possible high rows but NOT for all raw targets.
The residual cap `4 exp (-(D+1)h)` is per compressed profile, before union
over at most `exp (D h)` profiles. -/
theorem good_cap {V C D h ε T B : ℝ} (hh : 0 ≤ h)
    (hv : V ≤ exp (C*h)) (hclip : 32*(C+D+1) ≤ B)
    (hsig : (D+1)*h ≤ ε^2*T/(20*B)) :
    2*(V*exp (-(B*(h/32))) + exp (-(ε^2*T)/(20*B))) ≤
      4*exp (-((D+1)*h)) := by
  have h1 := pay_count hv (h:=((D+1)*h)) (A:=B*(h/32))
    (by have h' := mul_le_mul_of_nonneg_right hclip hh; linarith)
  have h2 := exp_le_exp.mpr (neg_le_neg hsig)
  rw [neg_div]
  linarith

/-- Uncompressed bad/remote tests: paying `exp (2*ell)` row choices still
leaves enough for all targets and all subbins. -/
theorem rare_cap {V ell z B W x d : ℝ} (hv : V ≤ exp (2*ell))
    (hclip : 6*ell ≤ B/W*(z/2)) (hmain : 4*ell ≤ x*d/(4*B)) :
    V*exp (-(B/W*(z/2))) + exp (-(x*d)/(4*B)) ≤ 2*exp (-(4*ell)) := by
  have h1 := pay_count hv (h:=4*ell) (A:=B/W * (z/2)) (by linarith)
  have h2 := exp_le_exp.mpr (neg_le_neg hmain)
  rw [neg_div]
  linarith

/-- One clipping rule covers all raw-target graphs. Here W is the per-edge
weight bound, even for a remote graph. -/
theorem rare_clip_level {m W ell : ℝ} (hm : 0 < m) (hW : 0 < W) (he : 0 ≤ ell) :
    6*ell ≤ (2048*m*W)/W*((ell/(128*m))/2) := by
  field_simp
  nlinarith [mul_nonneg hm.le he]

/-- Paying a whole uniformly bounded union inside one compressed profile.
There are typically only constantly many choices of adjacent epochs and
non-loop orientations `g`. -/
theorem good_union_cap {α : Type*} (s : Finset α) (cost : α → ℝ) {D h : ℝ}
    (hc : ∀ i ∈ s, cost i ≤ 4*exp (-((D+1)*h))) :
    ∑ i ∈ s, cost i ≤ (s.card:ℝ)*4*exp (-((D+1)*h)) := by
  calc
    _ ≤ ∑ _i ∈ s, 4*exp (-((D+1)*h)) := sum_le_sum hc
    _ = _ := by simp [mul_assoc]

/-- Paying all the rare-graph tests inside one raw site; includes tiny-remote
tests if their probability is already at most `2 exp (-4*ell)`. -/
theorem rare_union_cap {α : Type*} (s : Finset α) (cost : α → ℝ) {ell : ℝ}
    (hc : ∀ i ∈ s, cost i ≤ 2*exp (-(4*ell))) :
    ∑ i ∈ s, cost i ≤ (s.card:ℝ)*2*exp (-(4*ell)) := by
  calc
    _ ≤ ∑ _i ∈ s, 2*exp (-(4*ell)) := sum_le_sum hc
    _ = _ := by simp [mul_assoc]

/-- A uniform two-family stage estimate. `P` counts compressed near profiles,
`S` raw sites, `g` graph-orientation choices per profile (bounded independent
of the stage), and `f` fine subbins or other tests per raw site. -/
theorem mass_le {P S p q g f h ell D : ℝ} (hP₀ : 0 ≤ P) (hS₀ : 0 ≤ S)
    (hg : 0 ≤ g) (hf : 0 ≤ f) (hL : h ≤ ell)
    (hP : P ≤ exp (D*h)) (hS : S ≤ exp (2*ell)) (hF : f ≤ exp ell)
    (hp : p ≤ g*4*exp (-((D+1)*h))) (hq : q ≤ f*2*exp (-(4*ell))) :
    P*p + S*q ≤ (4*g+2)*exp (-h) := by
  have near := pay_count hP (h:=h) (A:=(D+1)*h) (by linarith)
  have hs' : S*f ≤ exp (3*ell) := by
    calc
      _ ≤ exp (2*ell)*exp ell := mul_le_mul hS hF hf (exp_pos _).le
      _ = _ := by rw [←exp_add]; ring_nf
  have far := pay_count hs' (h:=h) (A:=4*ell) (by linarith)
  calc
    _ ≤ P*(g*4*exp (-((D+1)*h))) + S*(f*2*exp (-(4*ell))) := by gcongr
    _ = (4*g)*(P*exp (-((D+1)*h))) + 2*(S*f*exp (-(4*ell))) := by ring
    _ ≤ (4*g)*exp (-h) + 2*exp (-h) := by gcongr
    _ = _ := by ring

private lemma radix_pow_le (M : Model) (t : ℕ) : 4^t ≤ M.U t := by
  induction t with
  | zero => exact M.seed_pos
  | succ t ih =>
    have hr : 4 ≤ M.rad t := Nat.pow_le_pow_left
      ((M.prime_p t).two_le.trans (Nat.le_mul_of_pos_left _ (M.b_pos t))) 2
    exact (pow_succ 4 t).le.trans (Nat.mul_le_mul ih hr)

/-- The exponentially small leftover after the compressed union is summable
when the left window endpoint is at least half the epoch index. This uses
no separate growth/regularity assumption on the epoch scale. -/
theorem prefix_decay (M : Model) (t : ℕ) (hl : t ≤ 2*M.left t) :
    exp (-(marginLog M t)) ≤ ((1:ℝ)/2)^t := by
  have hN : 2^t ≤ M.L t := calc
    2^t ≤ 2^(2*M.left t) := Nat.pow_le_pow_right (by decide) hl
    _ = 4^(M.left t) := by rw [pow_mul]; norm_num
    _ ≤ _ := radix_pow_le M (M.left t)
  have hR : (2:ℝ)^t ≤ (M.L t : ℝ) := by exact_mod_cast hN
  have hpos : 0 < (M.L t : ℝ) := lt_of_lt_of_le (pow_pos (by norm_num) _) hR
  rw [marginLog, exp_neg, exp_log hpos, div_pow, one_pow, one_div]
  exact inv_anti₀ (by positivity) hR

theorem prefix_le_scale (M : Model) (t : ℕ) : marginLog M t ≤ scale M t := by
  apply log_le_log
  · exact_mod_cast (Nat.lt_of_lt_of_le (pow_pos (by norm_num : 0 < 4) _) (radix_pow_le M _)
                    : 0 < M.L t)
  · exact_mod_cast Nat.le_mul_of_pos_left (M.L t)
      (Nat.lt_of_lt_of_le (pow_pos (by norm_num : 0 < 4) _) (radix_pow_le M t))

/-- This is exactly the summability input used by finite-horizon profile/raw
union assembly. Only eventual bounds are needed; early probabilities can be
set to one and early budgets need no separate estimate. -/
theorem summable_stage (M : Model) (P S : ℕ → ℕ) (p q : ℕ → ℝ)
    {f : ℕ → ℝ} {g D : ℝ} (hg : 0 ≤ g)
    (hl : ∀ᶠ t in atTop, t ≤ 2*M.left t)
    (hP : ∀ᶠ t in atTop, (P t:ℝ) ≤ exp (D*marginLog M t))
    (hS : ∀ᶠ t in atTop, (S t:ℝ) ≤ exp (2*scale M t))
    (hf : ∀ᶠ t in atTop, 0 ≤ f t ∧ f t ≤ exp (scale M t))
    (hp : ∀ᶠ t in atTop, 0 ≤ p t ∧ p t ≤ g*4*exp (-((D+1)*marginLog M t)))
    (hq : ∀ᶠ t in atTop, 0 ≤ q t ∧ q t ≤ f t*2*exp (-(4*scale M t))) :
    Summable fun t : ℕ => (P t:ℝ)*p t + (S t:ℝ)*q t := by
  apply (summable_geometric_two.mul_left (4*g+2)).of_norm_bounded_eventually_nat
  filter_upwards [hl,hP,hS,hf,hp,hq] with t hl hP hS hf hp hq
  change ‖(P t:ℝ)*p t + (S t:ℝ)*q t‖ ≤ (4*g+2)*((1:ℝ)/2)^t
  rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hp.1) (mul_nonneg (Nat.cast_nonneg _) hq.1))]
  exact (mass_le (by positivity) (by positivity) hg hf.1 (prefix_le_scale M t)
    hP hS hf.2 hp.2 hq.2).trans (mul_le_mul_of_nonneg_left (prefix_decay M t hl) (by positivity))

/-- Accuracy at width `m`, chosen to vanish more slowly than the square
root of the upper bound `m^(-1/128)` on the prefix-to-scale ratio. -/
noncomputable def precision (m : ℕ) : ℝ := (m:ℝ)^(-(1/512:ℝ))

theorem tendsto_precision : Tendsto precision atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/512:ℝ))).comp tendsto_natCast_atTop_atTop

theorem precision_pos {m : ℕ} (hm : 0 < m) : 0 < precision m :=
  rpow_pos_of_pos (by exact_mod_cast hm) _

theorem precision_le_one {m : ℕ} (hm : 0 < m) : precision m ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) (by norm_num)

/-- Width alone determines every clipping and rare-tail depth below. It is
essential that `F` bounds the number of remote graph tests per target with
fixed width; no rate of growth of `F` as width increases is required. -/
noncomputable def edgeCap (m : ℕ) : ℝ := 2^m
noncomputable def rawClip (m : ℕ) : ℝ := 2048*(m:ℝ)*edgeCap m
noncomputable def depth (F : ℕ → ℝ) (m : ℕ) : ℝ := 32*rawClip m*F m/precision m
noncomputable def fraction (F : ℕ → ℝ) (m : ℕ) : ℝ := precision m/F m
noncomputable def rareFrac (F : ℕ → ℝ) (m : ℕ) : ℝ := fraction F m * exp (-(depth F m))

/-- All scalar constraints to be requested of the nested diagonal clock. The
last field normalizes *both* near-bad and midremote means by the common target
scale `ell`; take `μcap` to be a uniform bound on their maximum divided by
`ell`. The tiny-remote tests use a separate elementary bound. -/
structure StageReady (D B : ℝ) (F : ℕ → ℝ) (μcap : ℕ → ℕ → ℝ → ℝ)
    (m j : ℕ) (ell : ℝ) : Prop where
  width_pos : 0 < m
  sites_pos : 1 ≤ F m
  scale_pos : 1 ≤ ell
  near_margin : 20*B*(D+1)*(m:ℝ)^(-(1/128:ℝ)) ≤ (precision m)^2
  cheap_pieces : F m ≤ exp ell
  uncompressible : μcap m j ell ≤ rareFrac F m
  rare_star : depth F m ≤ ell/(128*(m:ℝ))
  tiny_test : exp (8/fraction F m) ≤ sqrt ell

private lemma ev_near_margin (K : ℝ) :
    ∀ᶠ m : ℕ in atTop, K*(m:ℝ)^(-(1/128:ℝ)) ≤ (precision m)^2 := by
  have h := (tendsto_rpow_atTop (by norm_num : 0 < (1/256:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, h (eventually_ge_atTop K)] with m hm hK
  change K ≤ (m:ℝ)^(1/256:ℝ) at hK
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  calc
    _ ≤ (m:ℝ)^(1/256:ℝ) * (m:ℝ)^(-(1/128:ℝ)) := by gcongr
    _ = (m:ℝ)^(-(1/512:ℝ) * (2:ℝ)) := by rw [← rpow_add hm']; norm_num
    _ = _ := by rw [rpow_mul hm'.le]; simp [precision]

/-- The scalar clock conditions are satisfiable for arbitrary finite-test
loss `F(m)`. At fixed width `m`, the required relative bound on the mean is
a fixed positive number, so arbitrarily slow convergence in round, then in
scale, suffices. -/
theorem eventually_stageReady (D B : ℝ) (F : ℕ → ℝ) (μcap : ℕ → ℕ → ℝ → ℝ)
    (hF : ∀ᶠ m in atTop, 1 ≤ F m)
    (hμ : ∀ᶠ m : ℕ in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop,
      ∀ᶠ ell : ℝ in atTop, μcap m j ell ≤ δ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ ell : ℝ in atTop, StageReady D B F μcap m j ell := by
  filter_upwards [eventually_gt_atTop 0,hF,hμ,ev_near_margin (20*B*(D+1))]
    with m hm hF hμ hnear
  have hF' : 0 < F m := zero_lt_one.trans_le hF
  have hfrac : 0 < fraction F m := div_pos (precision_pos hm) hF'
  have hδ : 0 < rareFrac F m := mul_pos hfrac (exp_pos _)
  filter_upwards [hμ _ hδ] with j hmass
  filter_upwards [hmass, eventually_ge_atTop (1:ℝ), eventually_ge_atTop (log (F m)),
    eventually_ge_atTop (depth F m*(128*(m:ℝ))),
    eventually_ge_atTop ((exp (8/fraction F m))^2)] with ell hmass hell hcost hstar htiny
  refine ⟨hm,hF,hell,hnear,?_,hmass,?_,?_⟩
  · exact (log_le_iff_le_exp hF').mp hcost
  · exact (le_div_iff₀ (by positivity)).2 hstar
  · exact (le_sqrt_of_sq_le htiny)

private lemma rawClip_one {m : ℕ} (hm : 0 < m) : 1 ≤ rawClip m := by
  have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hw : 1 ≤ edgeCap m := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  dsimp [rawClip]; nlinarith [mul_le_mul hm' hw zero_le_one (by positivity : 0 ≤ (m:ℝ))]

namespace StageReady

variable {D B : ℝ} {F : ℕ → ℝ} {μcap : ℕ → ℕ → ℝ → ℝ} {m j : ℕ} {ell : ℝ}
variable (h : StageReady D B F μcap m j ell)
include h

/-- Use the near margin even if the available mean bound `T` exceeds `ell`.
The deviation granted by the balanced-tail test should then be `precision m*T`. -/
theorem near_sig {hlog T : ℝ} (hB : 0<B) (hD : 0 ≤ D+1)
    (he : hlog ≤ (m:ℝ)^(-(1/128:ℝ))*ell) (hT : ell ≤ T) :
    (D+1)*hlog ≤ (precision m)^2*T/(20*B) := by
  have h1 := mul_le_mul_of_nonneg_left he hD
  have h2 := mul_le_mul_of_nonneg_right h.near_margin (zero_le_one.trans h.scale_pos)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((D+1)*((m:ℝ)^(-(1/128:ℝ))*ell))*(20*B) := by gcongr
    _ = 20*B*(D+1)*(m:ℝ)^(-(1/128:ℝ))*ell := by ring
    _ ≤ (precision m)^2*ell := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left hT (sq_nonneg _)

/-- At the remote tolerance level `x = fraction F m * ell`, the common scalar
depth leaves the raw-target tail exponent with room to spare. -/
theorem main_rate : 4*ell ≤ ((fraction F m*ell)*depth F m)/(4*rawClip m) := by
  have hh := rawClip_one h.width_pos
  have hc : 0 < rawClip m := zero_lt_one.trans_le hh
  have he := precision_pos h.width_pos
  have hf := zero_lt_one.trans_le h.sites_pos
  dsimp [fraction,depth]
  field_simp
  nlinarith [mul_nonneg hc.le (zero_le_one.trans h.scale_pos)]

/-- Column cap needed by `nested_high`. -/
theorem rare_col {C : ℝ} (hC : C ≤ exp (-(ell/(128*(m:ℝ))))) :
    C ≤ rawClip m*exp (-(depth F m)) := by
  exact (hC.trans (exp_le_exp.mpr (neg_le_neg h.rare_star))).trans
    (le_mul_of_one_le_left (exp_pos _).le (rawClip_one h.width_pos))

theorem depth_ge_four : 4 ≤ depth F m := by
  have hp := precision_pos h.width_pos
  have hh := rawClip_one h.width_pos
  have hs := h.sites_pos
  dsimp [depth]; rw [le_div_iff₀ hp]
  nlinarith [precision_le_one h.width_pos, mul_le_mul hh hs zero_le_one (zero_le_one.trans hh)]

theorem rare_mean {μ : ℝ} (hμ : μ ≤ μcap m j ell*ell) :
    μ ≤ (fraction F m*ell) * exp (-(depth F m)) := by
  have := mul_le_mul_of_nonneg_right h.uncompressible (zero_le_one.trans h.scale_pos)
  dsimp [rareFrac] at this; linarith

theorem clipping_rate : 6*ell ≤ (rawClip m/edgeCap m)*((ell/(128*(m:ℝ)))/2) := by
  exact rare_clip_level (by exact_mod_cast h.width_pos) (by dsimp [edgeCap]; positivity)
    (zero_le_one.trans h.scale_pos)


/-- `hcut` for the raw call to `Erdos66.Bern.GraphControl.rare`: the
log-cardinality of the row list may be as large as twice the scale. -/
theorem raw_rowcut : 4*ell + 2*ell + 1 ≤ (ell/(128*(m:ℝ)))*rawClip m/edgeCap m := by
  have hh := h.clipping_rate
  have he := h.scale_pos
  linarith [show rawClip m / edgeCap m * (ell / (128*(m:ℝ)) / 2) =
    ((ell/(128*(m:ℝ)))*rawClip m/edgeCap m)/2 by ring]

/-- Exact last four scalar hypotheses of `GraphControl.rare` for the RAW
target test. This is a log-free caller interface to that theorem: its `m`
argument should be the positive proxy `x*exp(-depth)`, not the actual mean. -/
theorem rare_inputs {C μ : ℝ} (hμ : μ ≤ μcap m j ell*ell)
    (hC : C ≤ exp (-(ell/(128*(m:ℝ))))) :
    let x := fraction F m * ell
    let proxy := x * exp (-(depth F m))
    0 < proxy ∧ μ ≤ proxy ∧ proxy ≤ x ∧ C*x ≤ rawClip m*proxy ∧
      4*ell ≤ (x/rawClip m)*(log (x/proxy)-2) := by
  let x := fraction F m * ell
  let a := depth F m
  have hp := precision_pos h.width_pos
  have hf := zero_lt_one.trans_le h.sites_pos
  have hell := zero_lt_one.trans_le h.scale_pos
  have hx : 0 < x := mul_pos (div_pos hp hf) hell
  have ha : 4 ≤ a := h.depth_ge_four
  have hproxy : 0 < x*exp (-a) := mul_pos hx (exp_pos _)
  have hclip := zero_lt_one.trans_le (rawClip_one h.width_pos)
  have had : log (x/(x*exp (-a))) = a := by
    rw [log_div hx.ne' hproxy.ne',log_mul hx.ne' (exp_pos _).ne',log_exp]; ring
  refine ⟨hproxy,h.rare_mean hμ,mul_le_of_le_one_right hx.le (exp_le_one_iff.mpr (by linarith)),?_,?_⟩
  · have hc := mul_le_mul_of_nonneg_right (h.rare_col hC) hx.le
    change C*x ≤ rawClip m*(x*exp (-a)); dsimp [a] at *; linarith
  · change 4*ell ≤ x/rawClip m*(log (x/(x*exp (-a)))-2)
    rw [had]
    refine h.main_rate.trans ?_
    change x*a/(4*rawClip m) ≤ x/rawClip m*(a-2)
    field_simp
    nlinarith [mul_nonneg hx.le (show 0 ≤ a-4 by linarith)]

end StageReady

/-- Exact row-cutoff inequality of `GraphControl.moderate` on a near GOOD
compressed graph. `B` is the fixed (per-edge maximum is one) row clip, `D`
the signature entropy constant and `C` the positive-row entropy constant. -/
theorem good_rowcut {C D B h : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hh : 1 ≤ h)
    (hclip : 32*(C+D+1) ≤ B) : (D+1)*h + C*h + 1 ≤ (h/16)*B/1 := by
  have hx := mul_le_mul_of_nonneg_left hclip (zero_le_one.trans hh)
  nlinarith [mul_nonneg hC (zero_le_one.trans hh),mul_nonneg hD (zero_le_one.trans hh)]

/-- A convenient upper-envelope for SLOW-CLOCK purposes. Choose any `c>0`:
for fixed width `m` the bad-fraction `A(m)*exp(-c*j)` tends to zero,
and for fixed width and round, a bounded absolute remote mass `b(m,j)`
is enough. -/
noncomputable def twoScale (A : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (c : ℝ)
    (m j : ℕ) (ell : ℝ) : ℝ := A m * exp (-(c*(j:ℝ))) + b m j/ell

theorem eventually_stageReady_twoScale (D B : ℝ) (F A : ℕ → ℝ) (b : ℕ → ℕ → ℝ)
    {c : ℝ} (hc : 0 < c) (hF : ∀ᶠ m in atTop, 1 ≤ F m) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ ell : ℝ in atTop,
      StageReady D B F (twoScale A b c) m j ell := by
  apply eventually_stageReady D B F _ hF
  refine .of_forall fun m δ hδ => ?_
  have htime := Tendsto.const_mul_atTop hc (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hc₀ := ((tendsto_exp_neg_atTop_nhds_zero.comp htime).const_mul (A m))
  have hc' : Tendsto (fun j : ℕ => A m * exp (-(c*(j:ℝ)))) atTop (nhds 0) := by
    simpa [Function.comp_def] using hc₀
  filter_upwards [hc'.eventually_le_const (show 0 < δ/2 by positivity)] with j hj
  have hb : Tendsto (fun ell : ℝ => b m j/ell) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hb.eventually_le_const (show 0 < δ/2 by positivity)] with ell he
  dsimp [twoScale]; linarith

/-- Truncate uniform budgets to 1 below a shared threshold. -/
noncomputable def profileBudget (M : Model) (g D : ℝ) (J t : ℕ) : ℝ :=
  if J ≤ t then g*4*exp (-((D+1)*marginLog M t)) else 1
noncomputable def rawBudget (M : Model) (F : ℕ → ℝ) (width : ℕ → ℕ) (J t : ℕ) : ℝ :=
  if J ≤ t then F (width t)*2*exp (-(4*scale M t)) else 1

/-- Finiteness of the total finite-horizon failure budget in the exact
cardinality convention `#profiles*p + #sites*q`. -/
theorem summable_actual (M : Model) {Sig : ℕ → Type*} (profiles : (t : ℕ) → Finset (Sig t))
    (sites : ℕ → Finset ℕ) {g D B : ℝ} {F : ℕ → ℝ} {width round : ℕ → ℕ} {μcap : ℕ → ℕ → ℝ → ℝ} (J : ℕ) (hg : 0 ≤ g)
    (hl : ∀ᶠ t in atTop, t ≤ 2*M.left t)
    (hP : ∀ᶠ t in atTop, ((profiles t).card:ℝ) ≤ exp (D*marginLog M t))
    (hS : ∀ᶠ t in atTop, ((sites t).card:ℝ) ≤ exp (2*scale M t))
    (ha : ∀ᶠ t in atTop, StageReady D B F μcap (width t) (round t) (scale M t)) :
    Summable fun t : ℕ => ((profiles t).card:ℝ)*profileBudget M g D J t +
      ((sites t).card:ℝ)*rawBudget M F width J t := by
  apply summable_stage M _ _ _ _ (f:=F ∘ width) hg hl hP hS
  · filter_upwards [ha] with t h; exact ⟨zero_le_one.trans h.sites_pos,h.cheap_pieces⟩
  · filter_upwards [eventually_ge_atTop J] with t ht
    simp [profileBudget,ht]; positivity
  · filter_upwards [eventually_ge_atTop J,ha] with t ht h
    have hf := zero_le_one.trans h.sites_pos
    simp [rawBudget,ht]; positivity

/-- It is enough to enclose each stage's sites in the simple initial segment
below `N(t+1)` rather than to build a custom exact inverse-epoch finset. -/
theorem sites_card (M : Model) {s : Finset ℕ} {t : ℕ} (hs : s ⊆ range (M.N (t+1)))
    (hmesh : scale M (t+1) ≤ 2*scale M t) : (s.card:ℝ) ≤ exp (2*scale M t) := by
  apply le_trans _ (exp_le_exp.mpr hmesh)
  have hpos : 0 < (M.N (t+1):ℝ) := by
    dsimp [Model.N,Model.L]; exact_mod_cast mul_pos
      (Nat.lt_of_lt_of_le (pow_pos (by norm_num : 0<4) _) (radix_pow_le M _))
      (Nat.lt_of_lt_of_le (pow_pos (by norm_num : 0<4) _) (radix_pow_le M _))
  rw [scale, exp_log hpos]
  exact_mod_cast (card_le_card hs).trans (card_range _).le

end Erdos66.Roll.Budget7
