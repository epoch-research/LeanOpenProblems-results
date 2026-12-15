import Submission.RankLaws

/-!
# Comparing physical distances by crossing cones

On a scaled patch the limiting rank map is invertible. Two open cones of rank
differences force physical secants to have separated directions. Propagating bounds
through these cones gives uniform control of ratios of physical distances at comparable
rank scales. In particular a triangle with two sides of one kind and a third of the
other kind rules out collapse of the first pair of slope bands.
-/

/- Scaling limits of marked rank grids around good centers. -/

namespace Four
noncomputable section
open Filter Topology

namespace Trace

variable {a i : ℕ → Z} {r : ℕ → ℝ} {y : P}

/-- Changing a sequence by a sublinear error preserves its scaling limit. -/
private lemma rescale_congr {f g : ℕ → P} (hr : Tendsto r atTop atTop)
    (hf : Tendsto (fun n => (r n)⁻¹ • f n) atTop (𝓝 y))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ‖g n - f n‖ < ε * r n) :
    Tendsto (fun n => (r n)⁻¹ • g n) atTop (𝓝 y) := by
  apply hf.congr_dist
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0), h ε hε] with n hn herr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm, ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_lt_iff₀ hn, mul_comm]
  exact herr

private lemma floor_error (x : P) : ‖up (⌊x.1⌋, ⌊x.2⌋) - x‖ < 1 := by
  have hc (v : ℝ) : ‖(⌊v⌋ : ℝ) - v‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [Int.floor_le v, Int.sub_one_lt_floor v]
  rw [Prod.norm_def, max_lt_iff]
  exact ⟨hc x.1, hc x.2⟩

private lemma exists_goes (a : ℕ → Z) (hr : Tendsto r atTop atTop) (y : P) :
    ∃ i, Goes a r y i := by
  let x (n : ℕ) := r n • y
  let z (n : ℕ) : Z := (⌊(x n).1⌋, ⌊(x n).2⌋)
  have hx : Tendsto (fun n => (r n)⁻¹ • x n) atTop (𝓝 y) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
    exact (inv_smul_smul₀ hn.ne' y).symm
  refine ⟨fun n => z n + a n, ?_⟩
  unfold Goes
  simp only [add_sub_cancel_right]
  refine rescale_congr hr hx ?_
  intro ε hε
  filter_upwards [(hr.const_mul_atTop hε).eventually (eventually_gt_atTop 1)] with n hn
  exact (floor_error (x n)).trans hn

/-- The regularity estimates at integer scales also hold along a convergent
sequence of rescaled offsets. -/
private lemma reg_goes (t : Trace) (ha : ∀ n, a n ∈ t.G) (hr : Tendsto r atTop atTop)
    (hi : Goes a r y i) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
    ‖t.u (i n) - t.u (a n) - t.L (up (i n - a n))‖ < ε * r n ∧
    ∃ b, t.m b = true ∧ ‖b - i n‖ < ε * r n := by
  let C := ‖y‖ + 1
  have hC : 0 < C := by unfold C; positivity
  have hC' : 0 < C + 1 := by positivity
  let N (n : ℕ) := ⌈C * r n⌉₊
  have hN : Tendsto N atTop atTop := tendsto_nat_ceil_atTop.comp (hr.const_mul_atTop hC)
  unfold Goes at hi
  have hib := hi.norm.eventually_le_const (show ‖y‖ < C from lt_add_one _)
  let δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε hC'
  filter_upwards [hr.eventually (eventually_ge_atTop 1), hib,
    hN.eventually (t.reg δ hδ)] with n hn hin hreg
  have hrn : 0 < r n := zero_lt_one.trans_le hn
  have hiN : i n - a n ∈ sq (N n) := by
    rw [norm_smul, up_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrn), inv_mul_le_iff₀ hrn,
      mul_comm] at hin
    exact mem_sq.mpr (hin.trans (Nat.le_ceil _))
  have hs : δ * N n < ε * r n := calc
    _ < δ * ((C + 1) * r n) := by
      apply mul_lt_mul_of_pos_left _ hδ
      rw [add_mul, one_mul]
      exact (Nat.ceil_lt_add_one (mul_nonneg hC.le hrn.le)).trans_le (add_le_add le_rfl hn)
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ ε hC'.ne']
  have h := hreg (a n) (ha n) _ hiN
  rw [sub_add_cancel] at h
  obtain ⟨hu, b, hb, hb'⟩ := h
  exact ⟨hu.trans_lt hs, b, hb, hb'.trans_lt hs⟩

private lemma exists_marked_nearest (t : Trace) (z : Z) :
    ∃ b, t.m b = true ∧ ∀ c, t.m c = true → ‖b - z‖ ≤ ‖c - z‖ := by
  let M := {b | t.m b = true}
  have hM : M.Nonempty := ⟨0, t.marks 0 t.zero⟩
  obtain ⟨b, hb, hb'⟩ := (isClosed_discrete M).exists_infDist_eq_dist hM z
  refine ⟨b, hb, fun c hc => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm b z, dist_comm c z, ← hb']
  exact Metric.infDist_le_dist_of_mem (show c ∈ M from hc)

/-- A nearest marked point to each rounded target still has the desired limit. -/
private lemma marked_goes (t : Trace) (ha : ∀ n, a n ∈ t.G) (hr : Tendsto r atTop atTop)
    (y : P) : ∃ i, (∀ n, t.m (i n) = true) ∧ Goes a r y i := by
  obtain ⟨i, hi⟩ := exists_goes a hr y
  choose b hb hmin using fun n => exists_marked_nearest t (i n)
  refine ⟨b, hb, ?_⟩
  unfold Goes
  refine rescale_congr hr hi ?_
  intro ε hε
  filter_upwards [reg_goes t ha hr hi ε hε] with n hn
  obtain ⟨c, hc, hc'⟩ := hn.2
  rw [← up_sub, up_norm, sub_sub_sub_cancel_right]
  exact (hmin n c hc).trans_lt hc'

private lemma u_goes (t : Trace) (ha : ∀ n, a n ∈ t.G) (hr : Tendsto r atTop atTop)
    (hi : Goes a r y i) :
    Tendsto (fun n => (r n)⁻¹ • (t.u (i n) - t.u (a n))) atTop (𝓝 (t.L y)) := by
  have hL : Tendsto (fun n => (r n)⁻¹ • t.L (up (i n - a n))) atTop (𝓝 (t.L y)) := by
    simpa only [Function.comp_def, map_smul] using (t.L.continuous.tendsto y).comp hi
  refine rescale_congr hr hL ?_
  intro ε hε
  filter_upwards [reg_goes t ha hr hi ε hε] with n hn
  exact hn.1

/-- The lower bound on marked points passes to the limit along approximations
based at the origin. -/
private lemma profile_bijective (t : Trace) : Function.Bijective t.L := by
  have hinj : Function.Injective t.L := by
    refine (injective_iff_map_eq_zero t.L).mpr fun y hy => ?_
    let a : ℕ → Z := fun _ => 0
    let r : ℕ → ℝ := Nat.cast
    have ha : ∀ n, a n ∈ t.G := fun _ => t.zero
    have hr : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop
    obtain ⟨i, hm, hi⟩ := marked_goes t ha hr y
    have hu := u_goes t ha hr hi
    unfold Goes at hi
    have h : ‖y‖ ≤ t.B * ‖t.L y‖ := by
      refine le_of_tendsto_of_tendsto hi.norm (hu.norm.const_mul t.B) ?_
      filter_upwards with n
      rw [norm_smul, up_norm, norm_smul, mul_left_comm t.B]
      exact mul_le_mul_of_nonneg_left (t.lo _ _ (hm n) (t.marks _ (ha n))) (norm_nonneg _)
    simpa only [hy, norm_zero, mul_zero, norm_le_zero_iff] using h
  exact ⟨hinj, LinearMap.surjective_of_injective (f := t.L.toLinearMap) hinj⟩

theorem profile (t : Trace) : t.Profile := by
  refine ⟨profile_bijective t, ?_⟩
  intro a r ha hr y
  exact ⟨marked_goes t ha hr y, fun _ hi => u_goes t ha hr hi⟩

end Trace
end
end Four

/- Secants of crossing rank pairs and the separation of the two slope bands. -/
namespace Four
noncomputable section

/-- The intercept of the line of slope `v` through `p`. -/
private def intercept (v : ℝ) (p : P) : ℝ := p.2 - v * p.1

private def InBand (T : Table) (i j : Slot) (v : ℝ) : Prop :=
  (∃ l ∈ T.F i, l.1 ≤ v) ∧ (∃ m ∈ T.F j, v ≤ m.1)

variable {T : Table} {i j : Slot} {p q : P} {v w g : ℝ}

private lemma swap_slope (hij : i < j) (hp : p ∈ T.E) (hq : q ∈ T.E)
    (hi : T.rk i p < T.rk i q) (hj : T.rk j q < T.rk j p) :
    ∃ v, InBand T i j v ∧ intercept v q = intercept v p := by
  obtain ⟨ht, l, hl, m, hm, hlo, hhi⟩ := T.swap_data hij hp hq hi hj
  have hpos := sub_pos.mpr ht
  refine ⟨(q.2 - p.2) / (q.1 - p.1),
    ⟨⟨l, hl, ((lt_div_iff₀ hpos).mpr hlo).le⟩, ⟨m, hm, ((div_lt_iff₀ hpos).mpr hhi).le⟩⟩, ?_⟩
  unfold intercept
  linear_combination -(div_mul_cancel₀ (q.2 - p.2) hpos.ne')

/-- A crossing in either orientation puts the secant between the two families. -/
private lemma cross_slope (hij : i < j) (hp : p ∈ T.E) (hq : q ∈ T.E)
    (h : Cross (up ((T.rk i q, T.rk j q) - (T.rk i p, T.rk j p)))) :
    ∃ v, InBand T i j v ∧ intercept v q = intercept v p := by
  simp only [Cross, up, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, mul_neg_iff,
    sub_pos, sub_neg, Int.cast_lt] at h
  rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact swap_slope hij hp hq hi hj
  · obtain ⟨v, hv, he⟩ := swap_slope hij hq hp hi hj
    exact ⟨v, hv, he.symm⟩

private lemma band_bound (hb : T.Bound) (hv : InBand T i j v) : |v| ≤ 1 := by
  obtain ⟨⟨l, hl, hlo⟩, ⟨m, hm, hhi⟩⟩ := hv
  exact abs_le.mpr ⟨(abs_le.mp (hb i l hl)).1.trans hlo, hhi.trans (abs_le.mp (hb j m hm)).2⟩

private lemma band_gap (hm : T.Mid g) (hv : InBand T 0 1 v) (hw : InBand T 2 3 w) :
    g ≤ |w - v| := by
  obtain ⟨l, hl, hvl⟩ := hv.2
  obtain ⟨m, hm', hmw⟩ := hw.1
  refine le_trans (le_sub_iff_add_le'.mpr ?_) (le_abs_self _)
  exact (add_le_add_left hvl g).trans ((hm.2 l hl m hm').trans hmw)

/-- On a secant of slope `v`, the sup norm is the absolute change in time.
Measuring the change of intercept at `w` thus gives the slope gap times distance. -/
private lemma intercept_gap (hv : |v| ≤ 1) (h : intercept v p = intercept v q) (w : ℝ) :
    |intercept w p - intercept w q| = |v - w| * ‖p - q‖ := by
  unfold intercept at h ⊢
  have hd : p.2 - q.2 = v * (p.1 - q.1) := by linear_combination h
  have hn : ‖p - q‖ = |p.1 - q.1| := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs,
      hd, abs_mul, max_eq_left (mul_le_of_le_one_left (abs_nonneg _) hv)]
  have he : p.2 - w * p.1 - (q.2 - w * q.1) = (v - w) * (p.1 - q.1) := by
    linear_combination hd
  rw [he, abs_mul, hn]

private lemma intercept_le (hw : |w| ≤ 1) (p q : P) :
    |intercept w p - intercept w q| ≤ 2 * ‖p - q‖ := by
  have he : intercept w p - intercept w q = p.2 - q.2 - w * (p.1 - q.1) := by
    unfold intercept
    ring
  rw [he, two_mul, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add (le_max_right ..) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (le_max_left ..)

theorem transverseLemma : TransverseLemma := by
  intro g hg
  refine ⟨max 1 (2 / g), le_max_left .., ?_⟩
  intro T hm p hp q hq r hr hpr hqr
  obtain ⟨v, hv, hvp⟩ := cross_slope (i := 0) (j := 1) (by decide) hp hr hpr
  obtain ⟨w, hw, hwq⟩ := cross_slope (i := 2) (j := 3) (by decide) hq hr hqr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ hg, mul_comm _ g]
  calc
    g * ‖r - p‖ ≤ |w - v| * ‖r - p‖ :=
      mul_le_mul_of_nonneg_right (band_gap hm hv hw) (norm_nonneg _)
    _ = |intercept w r - intercept w p| := by
      rw [intercept_gap (band_bound hm.1 hv) hvp, abs_sub_comm v w]
    _ = |intercept w p - intercept w q| := by rw [hwq, abs_sub_comm]
    _ ≤ 2 * ‖p - q‖ := intercept_le (band_bound hm.1 hw) p q

private lemma band_thin {a : ℝ} (ht : T.Thin a) (hv : InBand T 0 1 v) (hw : InBand T 0 1 w) :
    |v - w| ≤ a := by
  have aux {x y : ℝ} (hx : InBand T 0 1 x) (hy : InBand T 0 1 y) : x - y ≤ a := by
    obtain ⟨l, hl, hlo⟩ := hy.1
    obtain ⟨m, hm, hhi⟩ := hx.2
    exact (sub_le_sub hhi hlo).trans (ht l hl m hm)
  exact abs_sub_le_iff.mpr ⟨aux hv hw, aux hw hv⟩

/-- Compare the CD secant `pq` with the two AB secants through `r`, using the
slope of `pr` to measure intercepts on both `pq` and `rq`. -/
theorem angle_thin {T : Table} {g a : ℝ} (hm : T.Mid g) (ht : T.Thin a) {p q r : P}
    (hp : p ∈ T.E) (hq : q ∈ T.E) (hr : r ∈ T.E) (hpq : Cross (up (T.cd q - T.cd p)))
    (hpr : Cross (up (T.ab r - T.ab p))) (hqr : Cross (up (T.ab r - T.ab q))) :
    g * ‖p - q‖ ≤ a * (‖r - p‖ + ‖r - q‖) := by
  obtain ⟨w, hw, hwq⟩ := cross_slope (i := 2) (j := 3) (by decide) hp hq hpq
  obtain ⟨v, hv, hvp⟩ := cross_slope (i := 0) (j := 1) (by decide) hp hr hpr
  obtain ⟨u, hu, huq⟩ := cross_slope (i := 0) (j := 1) (by decide) hq hr hqr
  have huv := band_thin ht hu hv
  have ha := (abs_nonneg _).trans huv
  calc
    g * ‖p - q‖ ≤ |w - v| * ‖p - q‖ :=
      mul_le_mul_of_nonneg_right (band_gap hm hv hw) (norm_nonneg _)
    _ = |intercept v p - intercept v q| := (intercept_gap (band_bound hm.1 hw) hwq.symm v).symm
    _ = |u - v| * ‖r - q‖ := by rw [← hvp, intercept_gap (band_bound hm.1 hu) huq]
    _ ≤ a * ‖r - q‖ := mul_le_mul_of_nonneg_right huv (norm_nonneg _)
    _ ≤ a * (‖r - p‖ + ‖r - q‖) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) ha

end
end Four

/- Spreading a set in the plane by two open double cones. -/
namespace Four
noncomputable section
open Filter Topology

private structure OpenDoubleCone (D : Set P) : Prop where
  isOpen : IsOpen D
  nonempty : D.Nonempty
  scale : ∀ {d : P}, d ∈ D → ∀ {t : ℝ}, t ≠ 0 → t • d ∈ D

private theorem crossCone : OpenDoubleCone {x : P | Cross x} where
  isOpen := isOpen_lt (continuous_fst.mul continuous_snd) continuous_const
  nonempty := ⟨(1, -1), by norm_num [Cross]⟩
  scale := by
    intro d hd t ht
    change t * d.1 * (t * d.2) < 0
    rw [mul_mul_mul_comm, ← pow_two]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht) hd

/-- We can perturb in both directions at a point of an open set. -/
private theorem perturbPair {D : Set P} (hD : IsOpen D) {x : P} (hx : x ∈ D) (e : P) :
    ∃ t : ℝ, t ≠ 0 ∧ x + t • e ∈ D ∧ x - t • e ∈ D := by
  have hp : ContinuousAt (fun t : ℝ => x + t • e) 0 := by fun_prop
  have hm : ContinuousAt (fun t : ℝ => x - t • e) 0 := by fun_prop
  have h₁ := hp.eventually_mem (hD.mem_nhds (by simpa using hx))
  have h₂ := hm.eventually_mem (hD.mem_nhds (by simpa using hx))
  have ht : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ≠ 0 := eventually_mem_nhdsWithin
  exact (ht.and ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists

-- Squared Euclidean length, distinct from the square of the product norm on P.
private def lenSq (v : P) : ℝ := v.1 ^ 2 + v.2 ^ 2

private theorem lenSq_pos {v : P} (hv : v ≠ 0) : 0 < lenSq v := by
  by_cases h₁ : v.1 = 0
  · have h₂ : v.2 ≠ 0 := fun h₂ => hv (Prod.ext h₁ h₂)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg _)

private theorem OpenDoubleCone.direction {D : Set P} (hD : OpenDoubleCone D)
    {q : P} (hq : q ≠ 0) : ∃ d ∈ D, q.1 * d.1 + q.2 * d.2 ≠ 0 := by
  obtain ⟨d, hd⟩ := hD.nonempty
  by_cases h : q.1 * d.1 + q.2 * d.2 = 0
  · obtain ⟨t, ht, htd, -⟩ := perturbPair hD.isOpen hd q
    refine ⟨d + t • q, htd, ?_⟩
    calc
      _ = (q.1 * d.1 + q.2 * d.2) + t * lenSq q := by simp [lenSq]; ring
      _ ≠ 0 := by rw [h, zero_add]; exact mul_ne_zero ht (lenSq_pos hq).ne'
  · exact ⟨d, hd, h⟩

private theorem hitZero {a b : ℝ} (h : a * b ≠ 0) : ∃ t : ℝ, t ≠ 0 ∧ a + t * b = 0 := by
  have hb := right_ne_zero_of_mul h
  refine ⟨-a / b, div_ne_zero (neg_ne_zero.mpr (left_ne_zero_of_mul h)) hb, ?_⟩
  rw [div_mul_cancel₀ _ hb, add_neg_cancel]

/-- A translate by a nonzero point meets `Cross`: it first hits a coordinate axis,
then perturbing along the negative diagonal enters `Cross` on at least one side. -/
private theorem OpenDoubleCone.meetCross {D : Set P} (hD : OpenDoubleCone D)
    {q : P} (hq : q ≠ 0) : ∃ r : P, Cross r ∧ r - q ∈ D := by
  obtain ⟨d, hd, h⟩ := hD.direction hq
  obtain ⟨t, ht, haxis⟩ : ∃ t : ℝ, t ≠ 0 ∧ (q + t • d).1 * (q + t • d).2 = 0 := by
    by_cases h₁ : q.1 * d.1 = 0
    · rw [h₁, zero_add] at h
      obtain ⟨t, ht, h₂⟩ := hitZero h
      exact ⟨t, ht, mul_eq_zero.mpr (.inr h₂)⟩
    · obtain ⟨t, ht, he⟩ := hitZero h₁
      exact ⟨t, ht, mul_eq_zero.mpr (.inl he)⟩
  let x := q + t • d
  have hx : x - q ∈ D := by simpa [x] using hD.scale hd ht
  have hO : IsOpen {u : P | u - q ∈ D} := hD.isOpen.preimage (continuous_id.sub continuous_const)
  let e : P := (1, -1)
  obtain ⟨s, hs, hp, hm⟩ := perturbPair hO (x := x) hx e
  have hc : Cross (x + s • e) ∨ Cross (x - s • e) := by
    change x.1 * x.2 = 0 at haxis
    simp [Cross, e]
    by_contra! hneg
    nlinarith only [haxis, hneg.1, hneg.2, sq_pos_of_ne_zero hs]
  rcases hc with hc | hc
  · exact ⟨_, hc, hp⟩
  · exact ⟨_, hc, hm⟩

private theorem OpenDoubleCone.interior_of_rule {D : Set P} (hD : OpenDoubleCone D) {S : Set P}
    (rule : ∀ p ∈ S, ∀ y ∈ S, ∀ u : P, Cross (u - p) → u - y ∈ D → u ∈ S)
    {p y x : P} (hp : p ∈ S) (hy : y ∈ S) (h₁ : Cross (x - p)) (h₂ : x - y ∈ D) :
    x ∈ interior S := by
  refine mem_interior.mpr ⟨{u : P | Cross (u - p)} ∩ {u : P | u - y ∈ D}, ?_, ?_, h₁, h₂⟩
  · exact fun u hu => rule p hp y hy u hu.1 hu.2
  · exact (crossCone.isOpen.preimage (continuous_id.sub continuous_const)).inter
      (hD.isOpen.preimage (continuous_id.sub continuous_const))

/-- Orthogonally projecting the center `r` onto a suitable line through `z` gives
an endpoint nearer to `r` with the desired displacement. -/
private theorem OpenDoubleCone.inward {D : Set P} (hD : OpenDoubleCone D)
    {z r : P} (hzr : z ≠ r) : ∃ p : P, z - p ∈ D ∧ lenSq (p - r) < lenSq (z - r) := by
  obtain ⟨d, hd, h⟩ := hD.direction (sub_ne_zero.mpr hzr)
  have hd₀ : d ≠ 0 := by
    intro he
    simp [he] at h
  let t := ((z - r).1 * d.1 + (z - r).2 * d.2) / lenSq d
  have ht : t ≠ 0 := div_ne_zero h (lenSq_pos hd₀).ne'
  have he : t * lenSq d = (z - r).1 * d.1 + (z - r).2 * d.2 :=
    div_mul_cancel₀ _ (lenSq_pos hd₀).ne'
  refine ⟨z - t • d, ?_, ?_⟩
  · rw [sub_sub_cancel]
    exact hD.scale hd ht
  calc
    _ = lenSq (z - r) - 2 * t * ((z - r).1 * d.1 + (z - r).2 * d.2) + t ^ 2 * lenSq d := by
      simp [lenSq]
      ring
    _ = lenSq (z - r) - t ^ 2 * lenSq d := by rw [← he]; ring
    _ < lenSq (z - r) := sub_lt_self _ (mul_pos (sq_pos_of_ne_zero ht) (lenSq_pos hd₀))

/-- Minimize squared Euclidean distance on the closed complement of the interior.
The product metric only serves to bound a sublevel set by a compact box. -/
private theorem closestExterior {S : Set P} (r : P) {w : P} (hw : w ∉ S) :
    ∃ z ∉ interior S, ∀ p : P, lenSq (p - r) < lenSq (z - r) → p ∈ interior S := by
  let f : P → ℝ := fun x => lenSq (x - r)
  have hf : Continuous f := by unfold f lenSq; fun_prop
  let K := (interior S)ᶜ ∩ {x : P | f x ≤ f w}
  have hK : IsCompact K := by
    apply (isCompact_closedBall r (Real.sqrt (f w))).of_isClosed_subset
    · exact isOpen_interior.isClosed_compl.inter (isClosed_le hf continuous_const)
    intro x hx
    have hle : (x.1 - r.1) ^ 2 + (x.2 - r.2) ^ 2 ≤ f w := hx.2
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
    constructor <;> apply Real.le_sqrt_of_sq_le <;> rw [sq_abs]
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hle
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hle
  have hwK : w ∈ K := ⟨fun h => hw (interior_subset h), show f w ≤ f w from le_rfl⟩
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn ⟨w, hwK⟩ hf.continuousOn
  refine ⟨z, hz.1, ?_⟩
  intro p hp
  by_contra h
  have hpK : p ∈ K := ⟨h, hp.le.trans hz.2⟩
  exact hp.not_ge (hmin hpK)

/-- The two-cone rule spreads any pair of distinct points `0, q` to the whole plane. -/
theorem spreadLemma : SpreadLemma := by
  intro L hL S rule h₀ q hq hq₀
  let D := L ⁻¹' {x : P | Cross x}
  have hD : OpenDoubleCone D := by
    refine ⟨crossCone.isOpen.preimage L.continuous, crossCone.nonempty.preimage hL.2, ?_⟩
    intro d hd t ht
    change Cross (L (t • d))
    rw [map_smul]
    exact crossCone.scale (d := L d) hd ht
  obtain ⟨r, hr₁, hr₂⟩ := hD.meetCross hq₀
  have hr : r ∈ interior S := hD.interior_of_rule rule h₀ hq (by simpa using hr₁) hr₂
  by_contra hS
  obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem S).mp hS
  obtain ⟨z, hz, hmin⟩ := closestExterior r hw
  have hzr : z ≠ r := by rintro rfl; exact hz hr
  obtain ⟨p, h₁, hp⟩ := crossCone.inward hzr
  obtain ⟨y, h₂, hy⟩ := hD.inward hzr
  exact hz (hD.interior_of_rule rule (interior_subset (hmin p hp))
    (interior_subset (hmin y hy)) h₁ h₂)

end
end Four

/- Uniform comparison of distances in finite patches via scaled rank limits. -/
namespace Four
noncomputable section
open Filter Topology

/-- Strict signs persist under convergence, and unscaling cannot destroy them. -/
private lemma eventually_cross {v : ℕ → P} {x : P} (r : ℕ → ℝ) (hx : Cross x)
    (h : Tendsto (fun i => (r i)⁻¹ • v i) atTop (𝓝 x)) :
    ∀ᶠ i in atTop, Cross (v i) := by
  filter_upwards [(h.fst_nhds.mul h.snd_nhds).eventually_lt_const hx] with i hi
  change ((r i)⁻¹ * (v i).1) * ((r i)⁻¹ * (v i).2) < 0 at hi
  rw [mul_mul_mul_comm] at hi
  exact lt_of_not_ge fun hn => hi.not_ge (mul_nonneg (mul_self_nonneg _) hn)

private lemma relative_bound {o p q z : P} {C D E R : ℝ} (hC : 0 ≤ C)
    (hp : ‖p-o‖ ≤ D * R) (hq : ‖q-o‖ ≤ E * R) (hz : ‖z-p‖ ≤ C * ‖p-q‖) :
    ‖z-o‖ ≤ (C * (D+E) + D) * R := by
  have hpq : ‖p-q‖ ≤ (D+E) * R := by
    rw [add_mul, ← sub_sub_sub_cancel_right p q o]
    exact norm_sub_le_of_le hp hq
  rw [add_mul, mul_assoc, ← sub_add_sub_cancel z p o]
  exact norm_add_le_of_le (hz.trans (mul_le_mul_of_nonneg_left hpq hC)) hp

private lemma eventually_mem_sq (z : Z) : ∀ᶠ n : ℕ in atTop, z ∈ sq n := by
  simp only [mem_sq]
  exact tendsto_natCast_atTop_atTop.eventually_ge_atTop _

/-- The bound is uniform in the sequence index; the patch threshold may depend on it. -/
private def SmallSeq (t : Trace) (a b d : ℕ → Z) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ‖t.p n (d i) - t.p n (a i)‖ ≤ M * ‖t.p n (b i) - t.p n (a i)‖

private def boundedLimits (t : Trace) (a b : ℕ → Z) (r : ℕ → ℝ) : Set P :=
  {x | ∃ d, (∀ i, t.m (d i) = true) ∧ Trace.Goes a r x d ∧ SmallSeq t a b d}

section
variable {t : Trace} {g : ℝ} {a b : ℕ → Z} {r : ℕ → ℝ}

/-- Two bounded witnesses with transverse rank differences control *every* marked
sequence at the new limit, not just one realizing sequence. -/
private lemma propagate (hg : 0 < g) (hmid : ∀ n, (t.T n).Mid g)
    (ha : ∀ i, a i ∈ t.G) (hr : Tendsto r atTop atTop)
    {p w x : P} (hp : p ∈ boundedLimits t a b r) (hw : w ∈ boundedLimits t a b r)
    (hx : Cross (x-p)) (hx' : Cross (t.L (x-w)))
    {f : ℕ → Z} (hmf : ∀ i, t.m (f i) = true) (hf : Trace.Goes a r x f) :
    SmallSeq t a b f := by
  obtain ⟨d, hmd, hd, D, hD, hdD⟩ := hp
  obtain ⟨e, hme, he, E, hE, heE⟩ := hw
  have hab : ∀ᶠ i in atTop, Cross (up (f i - d i)) := by
    apply eventually_cross r hx
    unfold Trace.Goes at hf hd
    simpa only [← smul_sub, ← up_sub, sub_sub_sub_cancel_right] using hf.sub hd
  have hcd : ∀ᶠ i in atTop, Cross (t.u (f i) - t.u (e i)) := by
    apply eventually_cross r hx'
    have hl (z : P) := (t.profile.2 a r ha hr z).2
    simpa only [← smul_sub, sub_sub_sub_cancel_right, map_sub] using
      (hl x f hf).sub (hl w e he)
  obtain ⟨C, hC, htrans⟩ := transverseLemma g hg
  have hC₀ := zero_le_one.trans hC
  refine ⟨C * (D+E) + D, by positivity, ?_⟩
  filter_upwards [hab, hcd, hdD, heE] with i hfd hfe hiD hiE
  filter_upwards [hiD, hiE, eventually_mem_sq (d i), eventually_mem_sq (e i),
    eventually_mem_sq (f i)] with n hnD hnE hds hes hfs
  obtain ⟨hdT, hdab, _⟩ := t.patch n _ hds (hmd i)
  obtain ⟨heT, _, hecd⟩ := t.patch n _ hes (hme i)
  obtain ⟨hfT, hfab, hfcd⟩ := t.patch n _ hfs (hmf i)
  apply relative_bound hC₀ hnD hnE
  apply htrans _ (hmid n) _ hdT _ heT _ hfT
  · rwa [hfab, hdab, add_sub_add_right_eq_sub]
  · rwa [up_sub, hfcd, hecd, add_sub_add_right_eq_sub]

private lemma small_of_goes (hg : 0 < g) (hmid : ∀ n, (t.T n).Mid g)
    (ha : ∀ i, a i ∈ t.G) (hr : Tendsto r atTop atTop)
    {q : P} (hmb : ∀ i, t.m (b i) = true) (hb : Trace.Goes a r q b) (hq : q ≠ 0)
    {c : ℕ → Z} {y : P} (hmc : ∀ i, t.m (c i) = true) (hc : Trace.Goes a r y c) :
    SmallSeq t a b c := by
  have hall : boundedLimits t a b r = Set.univ := by
    refine spreadLemma t.L t.profile.1 _ ?_ ?_ q ?_ hq
    · intro p hp w hw x hx hx'
      obtain ⟨f, hmf, hf⟩ := (t.profile.2 a r ha hr x).1
      exact ⟨f, hmf, hf, propagate hg hmid ha hr hp hw hx hx' hmf hf⟩
    · refine ⟨a, fun i => t.marks _ (ha i), ?_, 0, le_rfl, by simp⟩
      simp only [Trace.Goes, sub_self, up_zero, smul_zero]
      exact tendsto_const_nhds
    · exact ⟨b, hmb, hb, 1, zero_le_one, by simp⟩
  have all_mem (p : P) : p ∈ boundedLimits t a b r := hall ▸ Set.mem_univ _
  let v : P := (1, -1)
  have hv : Cross v := by norm_num [Cross, v]
  obtain ⟨u, hu⟩ := t.profile.1.2 v
  exact propagate hg hmid ha hr (all_mem (y-v)) (all_mem (y-u))
    (by rwa [sub_sub_cancel]) (by rwa [sub_sub_cancel, hu]) hmc hc

end

/-- Normalize by the first displacement. Its limit is a unit vector, and a
single subsequence gives limits for both displacements. -/
private lemma normalized_subseq {a b c : ℕ → Z}
    (hpos : ∀ i, 0 < ‖b i - a i‖) (hc : ∀ i, ‖c i - a i‖ ≤ 100 * ‖b i - a i‖) :
    let r i := ‖b i - a i‖
    ∃ (φ : ℕ → ℕ) (q y : P), StrictMono φ ∧ q ≠ 0 ∧
      Trace.Goes (a ∘ φ) (r ∘ φ) q (b ∘ φ) ∧ Trace.Goes (a ∘ φ) (r ∘ φ) y (c ∘ φ) := by
  intro r
  let v (i : ℕ) : P × P := ((r i)⁻¹ • up (b i - a i), (r i)⁻¹ • up (c i - a i))
  have hvb (i : ℕ) : ‖(v i).1‖ = 1 := by
    change ‖(r i)⁻¹ • up (b i - a i)‖ = 1
    rw [norm_smul, up_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos i))]
    exact inv_mul_cancel₀ (hpos i).ne'
  have hball (i : ℕ) : v i ∈ Metric.closedBall (0 : P × P) 100 := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, hvb, max_le_iff]
    refine ⟨by norm_num, ?_⟩
    change ‖(r i)⁻¹ • up (c i - a i)‖ ≤ 100
    rw [norm_smul, up_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos i)),
      inv_mul_le_iff₀ (hpos i), mul_comm]
    exact hc i
  obtain ⟨⟨q, y⟩, _, φ, hφ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hball
  have hq : ‖q‖ = 1 := by
    refine tendsto_nhds_unique hlim.fst_nhds.norm ?_
    simp only [Function.comp_apply, hvb]
    exact tendsto_const_nhds
  refine ⟨φ, q, y, hφ, norm_pos_iff.mp ?_, hlim.fst_nhds, hlim.snd_nhds⟩
  rw [hq]
  exact zero_lt_one

/-- Uniform comparison of patch distances for comparable marked rank displacements. -/
theorem qsLemma : QSLemma := by
  intro g hg t hmid
  by_contra hnqs
  have bad (i : ℕ) : ∃ a b c : Z, a ∈ t.G ∧ t.m b = true ∧ t.m c = true ∧
      (i:ℝ) + 1 ≤ ‖b-a‖ ∧ ‖c-a‖ ≤ 100 * ‖b-a‖ ∧
      ¬ (∀ᶠ n : ℕ in atTop, ‖t.p n c - t.p n a‖ ≤ ((i:ℝ) + 1) * ‖t.p n b - t.p n a‖) := by
    by_contra hn
    apply hnqs
    refine ⟨(i:ℝ) + 1, le_add_of_nonneg_left (Nat.cast_nonneg i), i+1, Nat.succ_pos i, ?_⟩
    intro a ha b c hmb hmc hr hc
    by_contra hf
    exact hn ⟨a, b, c, ha, hmb, hmc, by simpa using hr, hc, hf⟩
  choose a b c ha hmb hmc hab hac hbad using bad
  have ht : Tendsto (fun i : ℕ => (i:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hr := tendsto_atTop_mono hab ht
  have hpos (i : ℕ) : 0 < ‖b i - a i‖ := (show 0 < (i:ℝ) + 1 by positivity).trans_le (hab i)
  obtain ⟨φ, q, y, hφ, hq, hb, hc⟩ := normalized_subseq hpos hac
  obtain ⟨M, _, hM⟩ := small_of_goes hg hmid (fun i => ha (φ i)) (hr.comp hφ.tendsto_atTop)
    (fun i => hmb (φ i)) hb hq (fun i => hmc (φ i)) hc
  obtain ⟨i, hi, hMi⟩ := (hM.and ((ht.comp hφ.tendsto_atTop).eventually_ge_atTop M)).exists
  apply hbad (φ i)
  filter_upwards [hi] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_right hMi (norm_nonneg _))

end
end Four

/- Thin first bands are incompatible with a transverse triangle of marked ranks. -/
namespace Four
noncomputable section
open Filter Topology

private lemma cross_of_scaled_limit {f : ℕ → P} {x : P} (hx : Cross x)
    (h : Tendsto (fun i : ℕ => (i : ℝ)⁻¹ • f i) atTop (𝓝 x)) :
    ∀ᶠ i in atTop, Cross (f i) := by
  filter_upwards [(h.fst_nhds.mul h.snd_nhds).eventually_lt_const hx] with i hi
  change ((i : ℝ)⁻¹ * (f i).1) * ((i : ℝ)⁻¹ * (f i).2) < 0 at hi
  rw [mul_mul_mul_comm] at hi
  exact lt_of_not_ge fun hn => hi.not_ge (mul_nonneg (mul_self_nonneg _) hn)

/-- Choose a CD crossing from the origin and complete it by two AB crossings.
The sites are fixed before passing to the growing patches of finite tables. -/
private lemma crossing_sites (t : Trace) (K : ℕ) :
    ∃ b c : Z, t.m b = true ∧ t.m c = true ∧ Cross (t.u b - t.u 0) ∧
      Cross (up c) ∧ Cross (up (c - b)) ∧ (K : ℝ) ≤ ‖b‖ ∧ ‖c‖ ≤ 100 * ‖b‖ := by
  obtain ⟨v, hv⟩ := t.profile.1.2 (1, -1)
  have hL : Cross (t.L v) := by norm_num [hv, Cross]
  have hv₀ : 0 < ‖v‖ := by
    refine norm_pos_iff.mpr fun he => ?_
    norm_num [he, Cross] at hL
  let w : P := (2 * ‖v‖, -(2 * ‖v‖))
  have hd : 0 < 2 * ‖v‖ := by positivity
  have hw : Cross w := mul_neg_of_pos_of_neg hd (neg_neg_of_pos hd)
  have hwv : Cross (w - v) := by
    have h₁ := norm_fst_le v
    have h₂ := norm_snd_le v
    rw [Real.norm_eq_abs, abs_le] at h₁ h₂
    change (2 * ‖v‖ - v.1) * (-(2 * ‖v‖) - v.2) < 0
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hwlt : ‖w‖ < 100 * ‖v‖ := by
    simp only [w, Prod.norm_mk, norm_neg, max_self, Real.norm_eq_abs, abs_of_pos hd]
    linarith
  have hp := t.profile.2 (fun _ => 0) (fun i : ℕ => (i : ℝ)) (fun _ => t.zero)
    tendsto_natCast_atTop_atTop
  obtain ⟨⟨b, mb, hb⟩, hu⟩ := hp v
  obtain ⟨c, mc, hc⟩ := (hp w).1
  have hcd : ∀ᶠ i in atTop, Cross (t.u (b i) - t.u 0) :=
    cross_of_scaled_limit hL (hu b hb)
  simp only [Trace.Goes, sub_zero] at hb hc
  have hab : ∀ᶠ i in atTop, Cross (up (c i)) := cross_of_scaled_limit hw hc
  have hab' : ∀ᶠ i in atTop, Cross (up (c i - b i)) := by
    apply cross_of_scaled_limit hwv
    simpa only [← smul_sub, up_sub] using hc.sub hb
  have hz : Tendsto (fun i : ℕ => ‖(i : ℝ)⁻¹‖ * (K : ℝ)) atTop (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).norm.mul_const (K : ℝ)
  have hlarge := hz.eventually_lt hb.norm hv₀
  have hcomp := hc.norm.eventually_lt (hb.norm.const_mul 100) hwlt
  obtain ⟨i, hi, hj, hk, hsize, hratio⟩ :=
    (hcd.and (hab.and (hab'.and (hlarge.and hcomp)))).exists
  rw [norm_smul, up_norm] at hsize
  rw [norm_smul, up_norm, norm_smul, up_norm, mul_left_comm (100 : ℝ)] at hratio
  exact ⟨b i, c i, mb i, mc i, hi, hj, hk,
    (lt_of_mul_lt_mul_left hsize (norm_nonneg _)).le,
    (lt_of_mul_lt_mul_left hratio (norm_nonneg _)).le⟩

private lemma gap_le_of_triangle {p q r : P} {a C g : ℝ} (ha : 0 ≤ a) (hne : p ≠ q)
    (hqs : ‖r - p‖ ≤ C * ‖q - p‖)
    (hang : g * ‖p - q‖ ≤ a * (‖r - p‖ + ‖r - q‖)) : g ≤ a * (2 * C + 1) := by
  rw [norm_sub_rev q p] at hqs
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [mul_assoc]
  refine hang.trans (mul_le_mul_of_nonneg_left ?_ ha)
  linarith only [hqs, norm_sub_le_norm_sub_add_norm_sub r p q]

/-- At positive density the first two slope families cannot collapse together
while the middle gap stays at least `1/2`. -/
theorem noCollapse (ht : TraceLemma) (hq : QSLemma) : NoCollapse := by
  intro δ hδ
  by_contra h
  push Not at h
  let H (n : ℕ) (T : Table) := T.Mid (1/2) ∧ T.Thin (1 / ((n : ℝ) + 1))
  have huge : Huge H := by
    refine ⟨?_, δ, hδ, ?_⟩
    · intro i j hij T hT
      refine ⟨hT.1, fun l hl m hm => (hT.2 l hl m hm).trans ?_⟩
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    · intro N
      obtain ⟨n, hn, T, hbig, hmid, hthin⟩ := h (1 / ((N : ℝ) + 1)) (by positivity) N
      exact ⟨n, hn, T, ⟨hmid, hthin⟩, hbig⟩
  obtain ⟨t, hT⟩ := ht H huge
  obtain ⟨C, _, K, _, hqs⟩ := hq (1/2) (by norm_num) t (fun n => (hT n).1)
  obtain ⟨b, c, mb, mc, hcd, hab, hab', hK, hcomp⟩ := crossing_sites t K
  have hdist := hqs 0 t.zero b c mb mc (by rwa [sub_zero]) (by rwa [sub_zero, sub_zero])
  have hin (z : Z) : ∀ᶠ n : ℕ in atTop, z ∈ sq n := by
    simp only [mem_sq]
    exact tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hbound : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / 2 ≤ 1 / ((n : ℝ) + 1) * (2 * C + 1) := by
    filter_upwards [hdist, hin 0, hin b, hin c] with n hn h0 hb hc
    obtain ⟨hp, hpa, hpc⟩ := t.patch n _ h0 (t.marks 0 t.zero)
    obtain ⟨hq', hqa, hqc⟩ := t.patch n _ hb mb
    obtain ⟨hr, hra, _⟩ := t.patch n _ hc mc
    have hne : t.p n 0 ≠ t.p n b := by
      intro heq
      rw [heq, hqc] at hpc
      rw [add_right_cancel hpc, sub_self] at hcd
      norm_num [Cross] at hcd
    refine gap_le_of_triangle (by positivity) hne hn ?_
    apply angle_thin (hT n).1 (hT n).2 hp hq' hr
    · rwa [up_sub, hqc, hpc, add_sub_add_right_eq_sub]
    · rwa [hra, hpa, add_sub_add_right_eq_sub, sub_zero]
    · rwa [hra, hqa, add_sub_add_right_eq_sub]
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * C + 1)
  rw [zero_mul] at hlim
  have hfalse := ge_of_tendsto hlim hbound
  norm_num at hfalse

end
end Four
