import Submission.ArcDefs

/-!
# The arc metric

The angles are parameterized as `pole + t * rate`. We keep the angular corrections
in `rate` (i.e. divided by `t`), using the continuous divided difference of arcsine
at zero. This also lets us factor `t²` out of the same-cap exposure margin exactly.
-/

namespace Arc97

noncomputable section

open Filter Real
open scoped Topology BigOperators

private def weight (h t : ℝ) : ℝ := 1 + t ^ 2 * h / 4
private def radius (h t : ℝ) : ℝ := weight h t / 2

private def halfRate (a b d t : ℝ) : ℝ :=
  d / 2 * √((1 + t ^ 2 * d ^ 2 / 16) / (weight a t * weight b t))

private def arg (a b d t : ℝ) : ℝ := t * halfRate a b d t

/-- The edge correction divided by `t`, extended continuously to `0`. -/
private def correction (a b d t : ℝ) : ℝ :=
  d - 2 * halfRate a b d t * dslope arcsin 0 (arg a b d t)

private theorem arcsin_deriv_zero : HasDerivAt arcsin 1 0 := by
  simpa using (Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num))

@[simp] private theorem weight_zero (h : ℝ) : weight h 0 = 1 := by simp [weight]
@[simp] private theorem radius_zero (h : ℝ) : radius h 0 = 1 / 2 := by simp [radius]
@[simp] private theorem halfRate_zero (a b d : ℝ) : halfRate a b d 0 = d / 2 := by
  simp [halfRate]
@[simp] private theorem arg_zero (a b d : ℝ) : arg a b d 0 = 0 := by simp [arg]
@[simp] private theorem correction_zero (a b d : ℝ) : correction a b d 0 = 0 := by
  simp [correction, arcsin_deriv_zero.deriv]
  ring

@[fun_prop] private theorem weight_cont (h : ℝ) : Continuous (weight h) := by
  unfold weight; fun_prop
@[fun_prop] private theorem radius_cont (h : ℝ) : Continuous (radius h) := by
  unfold radius; fun_prop
@[fun_prop] private theorem halfRate_cont (a b d : ℝ) : ContinuousAt (halfRate a b d) 0 := by
  unfold halfRate
  fun_prop (disch := norm_num)
@[fun_prop] private theorem arg_cont (a b d : ℝ) : ContinuousAt (arg a b d) 0 := by
  unfold arg; fun_prop
@[fun_prop] private theorem correction_cont (a b d : ℝ) : ContinuousAt (correction a b d) 0 := by
  have hc : ContinuousAt (dslope arcsin 0) (arg a b d 0) := by
    rw [arg_zero, continuousAt_dslope_same]
    exact arcsin_deriv_zero.differentiableAt
  unfold correction
  exact continuousAt_const.sub ((continuousAt_const.mul (halfRate_cont a b d)).mul
    (hc.comp (arg_cont a b d)))

private theorem mul_correction (a b d t : ℝ) :
    t * correction a b d t = t * d - 2 * arcsin (arg a b d t) := by
  have H : arg a b d t * dslope arcsin 0 (arg a b d t) = arcsin (arg a b d t) := by
    simpa only [sub_zero, arcsin_zero, smul_eq_mul] using sub_smul_dslope arcsin 0 (arg a b d t)
  rw [← H]
  unfold correction arg
  ring

variable {S V E : Type} {G : Base V E}

private def gap (P : Shape G) (e : E) : ℝ := P.x (G.left e) - P.x (G.right e)

private def edgeCorrection (P : Shape G) (e : E) : ℝ → ℝ :=
  correction (P.h (G.left e)) (P.h (G.right e)) (gap P e)

private def rate [Fintype E] (P : Shape G) (D : Deco S G) (s : S) (t : ℝ) : ℝ :=
  P.x (D.typ s) + ∑ e, D.c s e * edgeCorrection P e t

private def pole (side : Bool) : ℝ := if side then π else 0

private def phase [Fintype E] (P : Shape G) (D : Deco S G) (s : S) (t : ℝ) : ℝ :=
  pole (G.side (D.typ s)) + t * rate P D s t

@[simp] private theorem rate_zero [Fintype E] (P : Shape G) (D : Deco S G) (s : S) :
    rate P D s 0 = P.x (D.typ s) := by simp [rate, edgeCorrection]

@[fun_prop] private theorem rate_cont [Fintype E] (P : Shape G) (D : Deco S G) (s : S) :
    ContinuousAt (rate P D s) 0 := by unfold rate edgeCorrection; fun_prop

@[fun_prop] private theorem phase_cont [Fintype E] (P : Shape G) (D : Deco S G) (s : S) :
    ContinuousAt (phase P D s) 0 := by unfold phase; fun_prop

private theorem weight_pos (h : ℝ) : ∀ᶠ t in 𝓝 0, 0 < weight h t :=
  (weight_cont h).continuousAt.tendsto.eventually (lt_mem_nhds (by simp))

/-- The half-angle identity enforces the exact cosine law, not just its leading term. -/
private theorem edge_law (a b d : ℝ) (hab : a + b = d ^ 2) :
    ∀ᶠ t in 𝓝 0, radius a t ^ 2 + radius b t ^ 2 -
      2 * radius a t * radius b t * cos (π - 2 * arcsin (arg a b d t)) = 1 := by
  have ha : ∀ᶠ t in 𝓝 0, arg a b d t ∈ Set.Ioo (-1 : ℝ) 1 :=
    (arg_cont a b d).tendsto (Ioo_mem_nhds (by simp) (by simp))
  filter_upwards [weight_pos a, weight_pos b, ha] with t wa wb hx
  have hratio : 0 ≤ (1 + t ^ 2 * d ^ 2 / 16) / (weight a t * weight b t) := by positivity
  have hsq : arg a b d t ^ 2 = t ^ 2 * d ^ 2 / 4 *
      ((1 + t ^ 2 * d ^ 2 / 16) / (weight a t * weight b t)) := by
    simp only [arg, halfRate, mul_pow, sq_sqrt hratio]
    ring
  have hsum : radius a t + radius b t = 1 + t ^ 2 * d ^ 2 / 8 := by
    rw [← hab]; unfold radius weight; ring
  have hprod : 4 * radius a t * radius b t * arg a b d t ^ 2 =
      t ^ 2 * d ^ 2 / 4 * (1 + t ^ 2 * d ^ 2 / 16) := by
    rw [hsq]
    unfold radius
    field_simp [wa.ne', wb.ne']
    ring
  rw [cos_pi_sub, cos_two_mul_eq_one_sub, sin_arcsin hx.1.le hx.2.le]
  calc
    _ = (radius a t + radius b t) ^ 2 - 4 * radius a t * radius b t * arg a b d t ^ 2 := by ring
    _ = 1 := by rw [hsum, hprod]; ring

private def beta (P : Shape G) (e : E) (t : ℝ) : ℝ :=
  2 * arcsin (arg (P.h (G.left e)) (P.h (G.right e)) (gap P e) t)

private theorem rate_move [Fintype E] (P : Shape G) (D : Deco S G) {s z : S} {e : E}
    (hm : D.Move s z e) (t : ℝ) :
    rate P D z t - rate P D s t = -gap P e + edgeCorrection P e t := by
  classical
  obtain ⟨hl, hr, hc⟩ := hm
  simp [rate, hc, hl, hr, gap, add_mul, ite_mul, Finset.sum_add_distrib]
  ring

private theorem phase_move [Fintype E] (P : Shape G) (D : Deco S G) {s z : S} {e : E}
    (hm : D.Move s z e) (t : ℝ) : phase P D z t - phase P D s t = π - beta P e t := by
  calc
    _ = π + t * (rate P D z t - rate P D s t) := by
      simp [phase, pole, hm.1, hm.2.1, G.sideL, G.sideR]
      ring
    _ = π - beta P e t := by
      rw [rate_move P D hm t, mul_add, edgeCorrection, mul_correction]
      unfold beta; ring

private theorem eventual_unit [Fintype E] (P : Shape G) (D : Deco S G) :
    ∀ᶠ t in 𝓝 0, ∀ s z e, D.Move s z e →
      radius (P.h (D.typ s)) t ^ 2 + radius (P.h (D.typ z)) t ^ 2 -
        2 * radius (P.h (D.typ s)) t * radius (P.h (D.typ z)) t *
          cos (phase P D z t - phase P D s t) = 1 := by
  have hall : ∀ᶠ t in 𝓝 0, ∀ e, radius (P.h (G.left e)) t ^ 2 + radius (P.h (G.right e)) t ^ 2 -
      2 * radius (P.h (G.left e)) t * radius (P.h (G.right e)) t * cos (π - beta P e t) = 1 :=
    eventually_all.2 fun e => edge_law _ _ (gap P e) (P.height e)
  filter_upwards [hall] with t ht
  intro s z e hm
  rw [phase_move P D hm, hm.1, hm.2.1]
  exact ht e

private theorem sin_factor (u : ℝ) : sin u = u * sinc u := by
  simpa only [sub_zero, sin_zero, smul_eq_mul, sinc_eq_dslope] using (sub_smul_dslope sin 0 u).symm

/-- For a same-cap pair, `k` is half the difference of the two angular rates.
After extracting `t²`, the margin extends continuously to `(a-b)/8 + k(0)²`. -/
private theorem same_cap_margin (a b : ℝ) (k : ℝ → ℝ) (hk : ContinuousAt k 0)
    (h : 0 < (a - b) / 8 + k 0 ^ 2) :
    ∀ᶠ t in 𝓝[>] 0, radius b t * cos (2 * (t * k t)) < radius a t := by
  let margin (t : ℝ) := (a - b) / 8 + 2 * radius b t * (k t * sinc (t * k t)) ^ 2
  have hc : ContinuousAt margin 0 := by dsimp only [margin]; fun_prop
  have hzero : 0 < margin 0 := by simpa [margin] using h
  have he : ∀ᶠ t in 𝓝 0, 0 < margin t := hc.tendsto.eventually (lt_mem_nhds hzero)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hm ht
  have hfac : radius a t - radius b t * cos (2 * (t * k t)) = t ^ 2 * margin t := by
    rw [cos_two_mul_eq_one_sub, sin_factor]
    dsimp only [margin, radius, weight]
    ring
  apply sub_pos.mp
  rw [hfac]
  exact mul_pos (sq_pos_of_pos ht) hm

private theorem same_cap [Fintype E] (P : Shape G) (D : Deco S G) (s z : S)
    (hsz : D.typ s ≠ D.typ z) (hcap : G.side (D.typ s) = G.side (D.typ z)) :
    ∀ᶠ t in 𝓝[>] 0, radius (P.h (D.typ z)) t * cos (phase P D z t - phase P D s t) <
      radius (P.h (D.typ s)) t := by
  let k (t : ℝ) := (rate P D z t - rate P D s t) / 2
  have hk : ContinuousAt k 0 := by dsimp only [k]; fun_prop
  have h : 0 < (P.h (D.typ s) - P.h (D.typ z)) / 8 + k 0 ^ 2 := by
    have hs := (abs_lt.mp (P.separated _ _ hsz hcap)).1
    simp only [k, rate_zero]
    nlinarith only [hs]
  filter_upwards [same_cap_margin _ _ k hk h] with t ht
  have hd : phase P D z t - phase P D s t = 2 * (t * k t) := by
    simp only [phase, hcap, k]
    ring
  rwa [hd]

private theorem cos_poles (u v : Bool) (hne : u ≠ v) : cos (pole u - pole v) = -1 := by
  cases u <;> cases v <;> simp_all [pole]

private theorem opposite_cap [Fintype E] (P : Shape G) (D : Deco S G) (s z : S)
    (hcap : G.side (D.typ s) ≠ G.side (D.typ z)) :
    ∀ᶠ t in 𝓝 0, radius (P.h (D.typ z)) t * cos (phase P D z t - phase P D s t) <
      radius (P.h (D.typ s)) t := by
  have hc : ContinuousAt (fun t => radius (P.h (D.typ z)) t * cos (phase P D z t - phase P D s t))
      0 := by fun_prop
  apply hc.eventually_lt (radius_cont _).continuousAt
  simp only [phase, zero_mul, add_zero, cos_poles _ _ hcap.symm, radius_zero]
  norm_num

private theorem eventual_exposed [Fintype S] [Fintype E] (P : Shape G) (D : Deco S G) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s z, D.typ s ≠ D.typ z →
      radius (P.h (D.typ z)) t * cos (phase P D z t - phase P D s t) <
        radius (P.h (D.typ s)) t := by
  refine eventually_all.2 fun s => eventually_all.2 fun z => ?_
  by_cases h : D.typ s = D.typ z
  · exact Eventually.of_forall fun _ hn => (hn h).elim
  have he : ∀ᶠ t in 𝓝[>] 0, radius (P.h (D.typ z)) t * cos (phase P D z t - phase P D s t) <
      radius (P.h (D.typ s)) t := by
    by_cases hc : G.side (D.typ s) = G.side (D.typ z)
    · exact same_cap P D s z h hc
    · exact (opposite_cap P D s z hc).filter_mono nhdsWithin_le_nhds
  exact he.mono fun _ ht _ => ht

private theorem metric_nonempty [Fintype S] [Fintype V] [Fintype E] (P : Shape G) (D : Deco S G) :
    Nonempty (Metric D) := by
  have hr : ∀ᶠ t in 𝓝 0, ∀ v, 0 < radius (P.h v) t := by
    refine eventually_all.2 fun v => ?_
    filter_upwards [weight_pos (P.h v)] with t ht
    exact div_pos ht (by norm_num)
  obtain ⟨t, hx, hp, hu⟩ :=
    ((eventual_exposed P D).and ((hr.and (eventual_unit P D)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨{ r := fun v => radius (P.h v) t, ang := fun s => phase P D s t,
           pos := hp, exposed := hx, unitDist := hu }⟩

/-- A finite decoration of a separated shape admits positive radii and exposed angles
realizing every move at unit distance. -/
noncomputable def metricOf {S V E : Type} [Fintype S] [Fintype V] [Fintype E]
    {G : Base V E} (P : Shape G) (D : Deco S G) : Metric D :=
  Classical.choice (metric_nonempty P D)

end

end Arc97
