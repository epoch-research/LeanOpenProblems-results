import Submission.Palette

/-!
# The intensity of crossings

At crossings of different slots use the reciprocal velocity gap as weight. It cancels
the Jacobian between the two intercepts and the crossing location. The product law
for the empirical measures of lines now gives a stationary identity for pair tests,
including finiteness of the expected weighted crossing count. The crossings here do
not have to be marked.
-/

/- Normalized counts of intersections between different bands. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

abbrev Deck := Hue × ℝ
abbrev Duo := Hue × Hue

def lamp (p : P) := tent p.1 * tent p.2
@[fun_prop] lemma cont_lamp : Continuous lamp := by unfold lamp; fun_prop
lemma lamp_nn (p : P) : 0 ≤ lamp p := mul_nonneg (tent_nn _) (tent_nn _)
lemma lamp_le (p : P) : lamp p ≤ 1 :=
  (mul_le_of_le_one_right (tent_nn _) (tent_le _)).trans (tent_le _)
lemma lamp_eq_zero {p : P} (hp : 1 ≤ ‖p‖) : lamp p = 0 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, le_max_iff] at hp
  rcases hp with h|h <;> simp [lamp, tent_eq_zero h]

def mask (s t : Hue) : ℝ := if s.k = t.k then 0 else 1
/-- Clip the velocity gap to keep intersection tests continuous everywhere. -/
def speed (g : ℝ) (s t : Hue) : ℝ := if s.k < t.k then max (min g 1) (t.v - s.v)
  else -max (min g 1) (s.v - t.v)

def toll (g : ℝ) (s t : Hue) := mask s t / |speed g s t|
lemma toll_nn (g : ℝ) (s t : Hue) : 0 ≤ toll g s t := by
  apply div_nonneg _ (abs_nonneg _)
  unfold mask; split <;> norm_num

def meet (g : ℝ) (s t : Deck) : P :=
  let a := (s.2 - t.2) / speed g s.1 t.1
  (a, s.2 + a * s.1.v)
def Wire.deck (l : Wire) : Deck := (l.hue, l.b)

def fares (g : ℝ) (l m : Wire) := lamp (meet g l.deck m.deck) * toll g l.hue m.hue
lemma fares_nn (g : ℝ) (l m : Wire) : 0 ≤ fares g l m := mul_nonneg (lamp_nn _) (toll_nn ..)

namespace Scene
variable {g : ℝ}

def pairPatch (f : Duo → ℝ) (n : ℕ) (x : Scene g) : ℝ :=
  ∑ l ∈ x.patch (sq n), ∑ m ∈ x.patch (sq n), fares g l m * f (l.hue,m.hue)

open scoped Classical in
def pairs (f : Duo → ℝ) (x : Scene g) :=
  if x.Fine then ∑ l ∈ x.win 2, ∑ m ∈ x.win 2, fares g l m * f (l.hue,m.hue) else 0

def debit := pairs (g := g) (fun _ => 1)

def LawOfPairs (ν : Measure Hue) (x : Scene g) :=
  ∀ (A : ℕ) (F : Deck × Deck → ℝ), Continuous F →
    (∀ s t : Deck, (A:ℝ) ≤ |s.2| ∨ (A:ℝ) ≤ |t.2| → F (s,t) = 0) →
    Tendsto (fun n : ℕ =>
      (∑ l ∈ x.win (A*(n:ℝ)), ∑ m ∈ x.win (A*(n:ℝ)), F (dataAt n l,dataAt n m)) / (n:ℝ)^2)
      atTop (𝓝 (∫ s, ∫ t, ∫ b, ∫ c, F ((s,b),(t,c)) ∂volume ∂volume ∂ν ∂ν))

def LawPairLemma := ∀ {g : ℝ} {x : Scene g} (ν : Measure Hue) [IsFiniteMeasure ν],
    x.Fine → x.Slow → LawOfLines ν x → LawOfPairs ν x

def PairIdentity := ∀ {g a : ℝ}, 0 < g → ∀ {μ : Law g},
    Extremal (Invar g) μ → Spend μ a → ∀ f : Duo → ℝ, Continuous f →
    Integrable (pairs f) (μ : Measure (Scene g)) ∧
    (∫ x, pairs f x ∂(μ : Measure (Scene g))) =
      ∫ s, ∫ t, mask s t * f (s,t) ∂palette μ ∂palette μ
end Scene

def TollLemma := ∀ {g : ℝ}, 0 < g → ∀ (F : P → C(Duo, ℝ)), Continuous F →
  ∀ A : ℕ, (∀ y, (A:ℝ) ≤ ‖y‖ → F y = 0) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∀ l m : Wire,
    |(∑ i ∈ sq (A*n), lamp (meet g l.deck m.deck - up i) * F (atScale n i) (l.hue,m.hue)) -
    F (meet g (Scene.dataAt n l) (Scene.dataAt n m)) (l.hue,m.hue)| ≤ ε

def PairRideLemma := ∀ {g : ℝ}, 0 < g → ∀ (x : ℕ → Scene g), (∀ n, (x n).Fine) →
  ∀ (F : P → C(Duo, ℝ)), Continuous F → ∀ A : ℕ,
  (∀ y, (A:ℝ) ≤ ‖y‖ → F y = 0) → ∀ B : ℕ, 4*A+4 ≤ B →
  (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (((x n).win (B*(n:ℝ))).card : ℝ) ≤ C*n) →
  Tendsto (fun n : ℕ =>
      (∑ i ∈ sq (A*n), Scene.pairs (F (atScale n i)) ((Scene.act g).shift i (x n))) / (n:ℝ)^2 -
      (∑ l ∈ (x n).win (B*(n:ℝ)), ∑ m ∈ (x n).win (B*(n:ℝ)),
        toll g l.hue m.hue * F (meet g (Scene.dataAt n l) (Scene.dataAt n m)) (l.hue,m.hue)) /
          (n:ℝ)^2) atTop (𝓝 0)
end
end Four

/- Bounds and continuity for the clipped intersection, and its agreement with
actual intersections of lines from different slots of a scene. -/
namespace Four
noncomputable section

variable {g : ℝ}

lemma speed_gap (hg : 0 < g) (s t : Hue) : min g 1 ≤ |speed g s t| := by
  have aux (v : ℝ) : min g 1 ≤ |max (min g 1) v| := by
    have h := le_max_left (min g 1) v
    rwa [abs_of_pos ((lt_min hg zero_lt_one).trans_le h)]
  unfold speed
  split
  · exact aux _
  · rw [abs_neg]; exact aux _

lemma speed_ne (hg : 0 < g) (s t : Hue) : speed g s t ≠ 0 :=
  abs_pos.mp ((lt_min hg zero_lt_one).trans_le (speed_gap hg s t))

lemma speed_le (s t : Hue) : |speed g s t| ≤ 2 := by
  have aux (u v : Hue) : |max (min g 1) (u.v - v.v)| ≤ 2 := by
    have hu := abs_le.mp u.bound
    have hv := abs_le.mp v.bound
    refine abs_le.mpr ⟨le_max_of_le_right ?_, max_le ?_ ?_⟩
    · linarith
    · exact (min_le_right _ _).trans (by norm_num)
    · linarith
  unfold speed
  split
  · exact aux t s
  · rw [abs_neg]; exact aux s t

lemma toll_bound (hg : 0 < g) (s t : Hue) : toll g s t ≤ 1 / min g 1 := by
  refine div_le_div₀ zero_le_one ?_ (lt_min hg zero_lt_one) (speed_gap hg s t)
  unfold mask
  split <;> norm_num

private lemma cont_slots : Continuous (fun z : Duo => (z.1.k, z.2.k)) :=
  continuous_fst.fst.prodMk continuous_snd.fst

lemma cont_mask : Continuous (Function.uncurry mask) :=
  (show Continuous (fun k : Slot × Slot => if k.1 = k.2 then (0:ℝ) else 1) from
    continuous_of_discreteTopology).comp cont_slots

private lemma cont_speed : Continuous (Function.uncurry (speed g)) := by
  have hk : IsClopen {z : Duo | z.1.k < z.2.k} :=
    (isClopen_discrete {k : Slot × Slot | k.1 < k.2}).preimage cont_slots
  unfold Function.uncurry speed
  refine Continuous.if ?_ ?_ ?_
  · simp [hk.frontier_eq]
  · unfold Hue.v; fun_prop
  · unfold Hue.v; fun_prop

lemma cont_toll (hg : 0 < g) : Continuous (Function.uncurry (toll g)) :=
  cont_mask.div cont_speed.abs (fun z => (abs_pos.mpr (speed_ne hg z.1 z.2)).ne')

lemma cont_meet (hg : 0 < g) : Continuous (Function.uncurry (meet g)) := by
  have ha : Continuous (fun z : Deck × Deck =>
      (z.1.2 - z.2.2) / speed g z.1.1 z.2.1) :=
    (continuous_fst.snd.sub continuous_snd.snd).div
      (cont_speed.comp (continuous_fst.fst.prodMk continuous_snd.fst))
      (fun z => speed_ne hg z.1.1 z.2.1)
  have hv : Continuous (fun z : Deck × Deck => z.1.1.v) :=
    continuous_subtype_val.comp continuous_fst.fst.snd.fst
  exact ha.prodMk (continuous_fst.snd.add (ha.mul hv))

lemma cont_fares (hg : 0 < g) : Continuous (Function.uncurry (fares g)) := by
  have hd : Continuous Wire.deck := continuous_fst.prodMk continuous_snd.fst
  exact (cont_lamp.comp ((cont_meet hg).comp
    ((hd.comp continuous_fst).prodMk (hd.comp continuous_snd)))).mul
      ((cont_toll hg).comp (continuous_fst.fst.prodMk continuous_snd.fst))

-- Even when the gap is clipped, the second intercept is unchanged if we
-- replace the second slope by the first slope plus the clipped speed.
private lemma meet_snd_right (hg : 0 < g) (s t : Deck) :
    (meet g s t).2 = t.2 + (meet g s t).1 * (s.1.v + speed g s.1 t.1) := by
  have h : (meet g s t).1 * speed g s.1 t.1 = s.2 - t.2 :=
    div_mul_cancel₀ _ (speed_ne hg _ _)
  rw [mul_add, h]
  change s.2 + (meet g s t).1 * s.1.v = _
  ring

private lemma intercept_le {p : P} {b v C : ℝ} (h : p.2 = b + p.1 * v)
    (hv : |v| ≤ C - 1) : |b| ≤ C * ‖p‖ := by
  have hx : |p.1| ≤ ‖p‖ := norm_fst_le p
  have hy : |p.2| ≤ ‖p‖ := norm_snd_le p
  calc
    |b| = |p.2 - p.1 * v| := by rw [h, add_sub_cancel_right]
    _ ≤ |p.2| + |p.1 * v| := abs_sub _ _
    _ ≤ ‖p‖ + ‖p‖ * (C - 1) := by
      rw [abs_mul]
      exact add_le_add hy (mul_le_mul hx hv (abs_nonneg _) (norm_nonneg _))
    _ = C * ‖p‖ := by ring

lemma meet_bound (hg : 0 < g) (s t : Deck) :
    |s.2| ≤ 2 * ‖meet g s t‖ ∧ |t.2| ≤ 4 * ‖meet g s t‖ := by
  constructor
  · exact intercept_le (v := s.1.v) rfl (by norm_num; exact s.1.bound)
  · apply intercept_le (meet_snd_right hg s t)
    exact (abs_add_le _ _).trans
      ((add_le_add s.1.bound (speed_le s.1 t.1)).trans (by norm_num))

namespace Scene

lemma speed_eq (x : Scene g) {l m : Wire} (hl : l ∈ x.lines) (hm : m ∈ x.lines)
    (hk : l.k ≠ m.k) : speed g l.hue m.hue = m.v - l.v := by
  unfold speed
  rcases lt_or_gt_of_ne hk with h | h
  · rw [if_pos h]
    exact max_eq_right ((min_le_left _ _).trans (le_sub_iff_add_le'.mpr (x.gap hl hm h)))
  · rw [if_neg h.not_gt, max_eq_right, neg_sub]
    exact (min_le_left _ _).trans (le_sub_iff_add_le'.mpr (x.gap hm hl h))

lemma meet_eq (x : Scene g) (hg : 0 < g) {l m : Wire} (hl : l ∈ x.lines) (hm : m ∈ x.lines)
    (hk : l.k ≠ m.k) : Hits l.pt (meet g l.deck m.deck) ∧ Hits m.pt (meet g l.deck m.deck) := by
  refine ⟨rfl, ?_⟩
  have h := meet_snd_right hg l.deck m.deck
  change (meet g l.deck m.deck).2 = m.b + (meet g l.deck m.deck).1 *
    (l.v + speed g l.hue m.hue) at h
  rw [x.speed_eq hl hm hk, add_comm l.v, sub_add_cancel] at h
  exact h

lemma meet_shift (x : Scene g) (hg : 0 < g) {l m : Wire} (hl : l ∈ x.lines) (hm : m ∈ x.lines)
    (hk : l.k ≠ m.k) (i : Z) :
    meet g (l.move i).deck (m.move i).deck = meet g l.deck m.deck - up i := by
  have ha : (l.off (up i) - m.off (up i)) / speed g l.hue m.hue =
      (l.b - m.b) / speed g l.hue m.hue - (up i).1 := by
    have hn := speed_ne hg l.hue m.hue
    rw [x.speed_eq hl hm hk] at hn ⊢
    unfold Wire.off
    field_simp
    ring
  refine Prod.ext ha ?_
  change l.off (up i) + (l.off (up i) - m.off (up i)) / speed g l.hue m.hue * l.v =
    (l.b + (l.b - m.b) / speed g l.hue m.hue * l.v) - (up i).2
  rw [ha]
  unfold Wire.off
  ring

lemma fares_zero (x : Scene g) (hg : 0 < g) {l m : Wire} (hl : l ∈ x.lines) (hm : m ∈ x.lines)
    (h : 2 ≤ |l.b| ∨ 2 ≤ |m.b|) : fares g l m = 0 := by
  by_cases hk : l.k = m.k
  · have hz : mask l.hue m.hue = 0 := if_pos hk
    rw [fares, toll, hz, zero_div, mul_zero]
  obtain ⟨hlp, hmp⟩ := x.meet_eq hg hl hm hk
  have hb (r : Wire) (hr : Hits r.pt (meet g l.deck m.deck)) :
      |r.b| ≤ 2 * ‖meet g l.deck m.deck‖ :=
    intercept_le (v := r.v) hr (by norm_num; exact r.hue.bound)
  have h₂ := h.elim (fun he => he.trans (hb l hlp)) (fun he => he.trans (hb m hmp))
  have h₁ : 1 ≤ ‖meet g l.deck m.deck‖ := by linarith only [h₂]
  rw [fares, lamp_eq_zero h₁, zero_mul]

end Scene
end
end Four

/- Change of variables from the two offsets to their crossing point. -/
namespace Four
noncomputable section
open MeasureTheory

lemma meet_integral {g : ℝ} (s t : Hue) (hs : speed g s t ≠ 0) (F : P → ℝ)
    (hf : Continuous F) (hc : HasCompactSupport F) :
    (∫ b : ℝ, ∫ c : ℝ, F (meet g (s,b) (t,c))) = |speed g s t| * ∫ y : P, F y := by
  let z : ℝˣ := Units.mk0 (speed g s t) hs
  let H (b u : ℝ) := F (u, b + u * s.v)
  -- For fixed b, replace c by the crossing time u = (b - c) / speed.
  have inner (b : ℝ) : (∫ c : ℝ, F (meet g (s,b) (t,c))) =
      |speed g s t| * ∫ u, H b u :=
    (integral_sub_left_eq_self (fun d => H b (d / (z : ℝ))) volume b).trans
      (Measure.integral_comp_div (H b) z)
  -- The remaining shear (with a swap of coordinates) preserves compact support.
  let e : P ≃ₜ P :=
    { toFun := fun p => (p.2, p.1 + p.2 * s.v)
      invFun := fun p => (p.2 - p.1 * s.v, p.1)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have swap : (∫ b, ∫ u, H b u) = ∫ u, ∫ b, H b u :=
    integral_integral_swap_of_hasCompactSupport (f := H)
      (hf.comp e.continuous) (hc.comp_homeomorph e)
  have shift (u : ℝ) : (∫ b, H b u) = ∫ v, F (u,v) :=
    integral_add_right_eq_self (fun v => F (u,v)) (u * s.v)
  simp_rw [inner, integral_const_mul, swap, shift]
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod F (hf.integrable_of_hasCompactSupport hc)]

lemma lamp_integral_pos : 0 < ∫ y : P, lamp y := by
  have hc : HasCompactSupport lamp := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) 1) ?_
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hp (lamp_eq_zero h.le)
  exact cont_lamp.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    hc lamp_nn (by norm_num [lamp, tent])

end
end Four

/- Uniform approximation of intersection tests by lattice lamp weights. -/
namespace Four
noncomputable section
open Filter Topology Finset

/-- The two tent partitions of unity give a partition of unity on the square. -/
lemma lamp_sum_eq (y : P) {k : ℕ} (hy : ‖y‖ ≤ k) : ∑ i ∈ sq k, lamp (y - up i) = 1 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hy
  simp only [sq, Icc_prod_def, sum_product, lamp, up, Prod.fst_sub, Prod.snd_sub, ← mul_sum,
    tent_sum_Icc hy.2, mul_one, tent_sum_Icc hy.1]

lemma meet_scale (g : ℝ) (n : ℕ) (l m : Wire) :
    meet g (Scene.dataAt n l) (Scene.dataAt n m) = (n:ℝ)⁻¹ • meet g l.deck m.deck := by
  ext <;> simp [meet, Scene.dataAt, Wire.deck, div_eq_mul_inv] <;> ring

/-- Extend the sum by zero to a square containing `y`. Each nonzero lamp then
samples the field within one mesh spacing of the target location. -/
private lemma lamp_error {F : P → C(Duo, ℝ)} {A n : ℕ}
    (hs : ∀ y, (A:ℝ) ≤ ‖y‖ → F y = 0) (hn : 0 < n) {ε : ℝ}
    (hosc : ∀ p q, dist p q ≤ (n:ℝ)⁻¹ → ‖F p - F q‖ ≤ ε) (y : P) (s : Duo) :
    |(∑ i ∈ sq (A*n), lamp (y - up i) * F (atScale n i) s) - F ((n:ℝ)⁻¹ • y) s| ≤ ε := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max ‖y‖ ((A*n : ℕ) : ℝ))
  obtain ⟨hy, hm⟩ := max_le_iff.mp hk
  have hsub : sq (A*n) ⊆ sq k := fun _ hi => mem_sq.mpr ((mem_sq.mp hi).trans hm)
  have hmass := lamp_sum_eq y hy
  calc
    _ = |(∑ i ∈ sq k, lamp (y - up i) * F (atScale n i) s) - F ((n:ℝ)⁻¹ • y) s| := by
      congr 2
      refine sum_subset hsub fun i _ hi => ?_
      rw [atScale_mem hn] at hi
      simp [hs _ (not_le.mp hi).le]
    _ = |∑ i ∈ sq k, lamp (y - up i) * (F (atScale n i) s - F ((n:ℝ)⁻¹ • y) s)| := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hmass, one_mul]
    _ ≤ ∑ i ∈ sq k, lamp (y - up i) * ε := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      by_cases hi : 1 ≤ ‖y - up i‖
      · simp [lamp_eq_zero hi]
      rw [abs_mul, abs_of_nonneg (lamp_nn _)]
      refine mul_le_mul_of_nonneg_left ?_ (lamp_nn _)
      rw [← Real.norm_eq_abs, ← ContinuousMap.sub_apply]
      refine (ContinuousMap.norm_coe_le_norm _ s).trans (hosc _ _ ?_)
      rw [dist_comm, atScale, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (le_of_not_ge hi)
    _ = ε := by rw [← sum_mul, hmass, one_mul]

/-- Uniform approximation at the scaled meeting point, independently of both wires. -/
theorem tollLemma : TollLemma := by
  intro g _ F hF A hs ε hε
  have hcompact : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) A) ?_
    intro y hy
    exact mem_closedBall_zero_iff.mpr (le_of_not_ge fun h => hy (hs y h))
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp
    (hcompact.uniformContinuous_of_continuous hF) ε hε
  filter_upwards [eventually_gt_atTop 0,
    tendsto_inv_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn hsmall l m
  rw [meet_scale]
  refine lamp_error hs hn ?_ _ _
  intro p q hpq
  rw [← dist_eq_norm]
  exact (hcont (hpq.trans_lt hsmall)).le

end
end Four

/- Identifying the mean by a weighted average, including an integrability criterion. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

variable {X : Type} [TopologicalSpace X]

def Act.Sample (T : Act X) (f : X → ℝ) (b : ℝ) (x : X) :=
  Tendsto (fun n : ℕ => (∑ j ∈ sq (1*n), lamp (atScale n j) * f (T.shift j x)) / (n:ℝ)^2)
    atTop (𝓝 ((∫ y, lamp y) * b))

def SampleLemma := ∀ {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  (T : Act X) {μ : ProbabilityMeasure X}, Extremal T.Inv μ →
  ∀ (f : X → ℝ) (b : ℝ), Measurable f →
  (∀ᵐ x ∂(μ : Measure X), T.Sample f b x) →
  ((∀ x, 0 ≤ f x) ∨ Integrable f (μ : Measure X)) →
  Integrable f (μ : Measure X) ∧ (∫ x, f x ∂(μ : Measure X)) = b

namespace Scene

def PairsMeasure := ∀ {g : ℝ}, 0 < g → ∀ f : C(Duo, ℝ), Measurable (pairs (g := g) f) ∧
  (∀ x : Scene g, 0 ≤ x.debit) ∧ (∀ x : Scene g, |pairs f x| ≤ ‖f‖ * x.debit)

end Scene
end
end Four

/- Finite approximations to the weighted pair counts of a scene. -/
namespace Four.Scene
noncomputable section
open Filter Topology MeasureTheory Finset

variable {g : ℝ}

theorem cont_pairPatch (hg : 0 < g) (n : ℕ) {f : Duo → ℝ} (hf : Continuous f) :
    Continuous (pairPatch (g := g) f n) := by
  refine continuous_patch_sum (sq n) (x := id) continuous_id
    (F := fun x l => ∑ m ∈ x.patch (sq n), fares g l m * f (l.hue, m.hue)) ?_
  refine continuous_patch_sum (sq n) (x := Prod.fst) continuous_fst
    (F := fun z m => fares g z.2 m * f (z.2.hue, m.hue)) ?_
  exact ((cont_fares hg).comp (continuous_fst.snd.prodMk continuous_snd)).mul
    (hf.comp (continuous_fst.snd.fst.prodMk continuous_snd.fst))

lemma Fine.pair_eventually {x : Scene g} (hx : x.Fine) (hg : 0 < g) (f : Duo → ℝ) :
    ∀ᶠ n : ℕ in atTop, pairPatch f n x = pairs f x := by
  filter_upwards [hx.win_eventually 2] with n hn
  rw [pairPatch, pairs, if_pos hx, ← sum_product', ← sum_product']
  refine (sum_subset (product_subset_product hn hn) ?_).symm
  rintro ⟨l, m⟩ hlm h
  obtain ⟨hl, hm⟩ := mem_product.mp hlm
  have hl' := x.patch_sub (sq n) hl
  have hm' := x.patch_sub (sq n) hm
  refine mul_eq_zero.mpr (Or.inl (x.fares_zero hg hl' hm' ?_))
  by_contra! hb
  exact h (mem_product.mpr ⟨hx.mem.mpr ⟨hl', hb.1.le⟩, hx.mem.mpr ⟨hm', hb.2.le⟩⟩)

private lemma abs_sum_fares_le (g : ℝ) (s : Finset (Wire × Wire)) (f : C(Duo, ℝ)) :
    |∑ p ∈ s, fares g p.1 p.2 * f (p.1.hue, p.2.hue)| ≤ ‖f‖ * ∑ p ∈ s, fares g p.1 p.2 := by
  rw [mul_comm ‖f‖, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul, abs_of_nonneg (fares_nn ..), ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (fares_nn ..)

lemma Fine.pair_diff {x : Scene g} (hx : x.Fine) (hg : 0 < g) (f : C(Duo, ℝ)) (n : ℕ) :
    |pairs f x - pairPatch f n x| ≤ ‖f‖ * (debit x - pairPatch (fun _ => 1) n x) := by
  classical
  obtain ⟨m, hnm, ho, hb⟩ := ((eventually_ge_atTop n).and
    ((hx.pair_eventually hg f).and (hx.pair_eventually hg (fun _ => 1)))).exists
  have hsq : sq n ⊆ sq m := fun i hi => mem_sq.mpr ((mem_sq.mp hi).trans (by exact_mod_cast hnm))
  have hs := x.patch_mono hsq
  have hpp := product_subset_product hs hs
  rw [debit, ← ho, ← hb]
  simp only [pairPatch, mul_one, ← sum_product', ← sum_sdiff_eq_sub hpp]
  exact abs_sum_fares_le g _ f

theorem pairsMeasure : PairsMeasure := by
  intro g hg f
  refine ⟨?_, ?_, ?_⟩
  · refine measurable_of_tendsto_metrizable
      (f := fun n => {x : Scene g | x.Fine}.indicator (pairPatch f n))
      (fun n => (cont_pairPatch hg n f.continuous).measurable.indicator measurableSet_fine) ?_
    refine tendsto_pi_nhds.mpr fun x => tendsto_nhds_of_eventually_eq ?_
    by_cases hx : x.Fine
    · filter_upwards [hx.pair_eventually hg f] with n hn
      simp [Set.indicator, hx, hn]
    · exact Eventually.of_forall fun n => by simp [Set.indicator, hx, pairs]
  · intro x
    simp only [debit, pairs, mul_one]
    split
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => fares_nn ..
    · exact le_rfl
  · intro x
    by_cases hx : x.Fine
    · simpa only [debit, pairs, if_pos hx, mul_one, sum_product] using
        abs_sum_fares_le g (x.win 2 ×ˢ x.win 2) f
    · simp [debit, pairs, hx]

end
end Four.Scene

/- The product law for two rescaled line records in a fine, slowly growing scene. -/
namespace Four.Scene
noncomputable section
open Filter Topology MeasureTheory Finset

variable {g : ℝ} {x : Scene g} {A : ℕ} {F : Deck × Deck → ℝ}

private def pairMarginal (ν : Measure Hue) (F : Deck × Deck → ℝ) (p : Deck) : ℝ :=
  ∫ t, ∫ c, F (p,(t,c)) ∂volume ∂ν

/-- Integrate out the second line. This gives another admissible line test, and
swapping the first offset and second hue gives the order used in `LawOfPairs`. -/
private lemma pairMarginal_props (ν : Measure Hue) [IsFiniteMeasure ν] (hF : Continuous F)
    (hs : ∀ s t : Deck, (A:ℝ) ≤ |s.2| ∨ (A:ℝ) ≤ |t.2| → F (s,t) = 0) :
    Continuous (pairMarginal ν F) ∧
    (∀ s b, (A:ℝ) ≤ |b| → pairMarginal ν F (s,b) = 0) ∧
    (∫ s, ∫ b, pairMarginal ν F (s,b) ∂volume ∂ν) =
      ∫ s, ∫ t, ∫ b, ∫ c, F ((s,b),(t,c)) ∂volume ∂volume ∂ν ∂ν := by
  have hI : IsCompact (Set.Icc (-(A:ℝ)) A) := isCompact_Icc
  let G (p : Deck) (t : Hue) := ∫ c, F (p,(t,c))
  have hG : Continuous (Function.uncurry G) := by
    rw [← continuousOn_univ]
    refine continuousOn_integral_of_compact_support
      (f := fun (z : Deck × Hue) c => F (z.1,(z.2,c))) hI ?_ ?_
    · apply Continuous.continuousOn
      unfold Function.uncurry
      fun_prop
    · intro z c _ hc
      exact hs _ _ (Or.inr (le_of_not_ge fun h => hc (abs_le.mp h)))
  have h0 (s : Hue) (b : ℝ) (hb : (A:ℝ) ≤ |b|) (t : Hue) : G (s,b) t = 0 := by
    have he (c : ℝ) : F ((s,b),(t,c)) = 0 := hs _ _ (Or.inl hb)
    simp only [G, he, integral_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support (f := G) isCompact_univ hG.continuousOn
      (fun _ t _ ht => (ht (Set.mem_univ t)).elim)
  · intro s b hb
    change (∫ t, G (s,b) t ∂ν) = 0
    simp only [h0 s b hb, integral_zero]
  · congr 1 with s
    refine integral_integral_swap_of_hasCompactSupport (f := fun b t => G (s,b) t) ?_ ?_
    · exact hG.comp (show Continuous (fun z : ℝ × Hue => ((s,z.1),z.2)) by fun_prop)
    · refine HasCompactSupport.of_support_subset_isCompact (hI.prod isCompact_univ) ?_
      rintro ⟨b,t⟩ h
      exact ⟨abs_le.mp (le_of_not_ge fun hb => h (h0 s b hb t)), Set.mem_univ _⟩

private def deckBox (A : ℕ) : Set Deck := Set.univ ×ˢ Set.Icc (-(A:ℝ)) A

private def lineSample (x : Scene g) (A n : ℕ) (v : Deck → ℝ) : ℝ :=
  (∑ l ∈ x.win (A*(n:ℝ)), v (dataAt n l)) / (n:ℝ)

/-- A uniformly small change of the test on the sampled box costs at most a
fixed multiple of its size. Allow a general filter so the test and the scale
can vary independently. -/
private lemma tendsto_lineSample {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    (hx : x.Fine) (hS : x.Slow) (A : ℕ) {u : ι → Deck → ℝ} {v : Deck → ℝ} {r : ℝ}
    (hn : Tendsto n l atTop) (hv : Tendsto (fun m => lineSample x A m v) atTop (𝓝 r))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ p ∈ deckBox A, dist (v p) (u i p) ≤ ε) :
    Tendsto (fun i => lineSample x A (n i) (u i)) l (𝓝 r) := by
  refine (hv.comp hn).congr_dist (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  obtain ⟨C, hC, hslow⟩ := hS A
  have hCp : 0 < C := zero_lt_one.trans_le hC
  let δ := ε / (C + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hCδ : C * δ < ε := calc
    _ < (C + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
    _ = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [hn.eventually hslow, hn.eventually (eventually_gt_atTop 0), hu δ hδ]
    with i hcard hp hd
  have hi : (0 : ℝ) < n i := Nat.cast_pos.mpr hp
  simp only [Function.comp_apply, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
    lineSample]
  rw [Real.dist_eq, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hi, div_lt_iff₀ hi]
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _w ∈ x.win (A*(n i:ℝ)), δ := by
      refine sum_le_sum fun w hw => ?_
      rw [← Real.dist_eq]
      apply hd
      refine ⟨Set.mem_univ _, abs_le.mp ?_⟩
      change |w.b / (n i:ℝ)| ≤ A
      rw [abs_div, abs_of_pos hi, div_le_iff₀ hi]
      exact (hx.mem.mp hw).2
    _ = ((x.win (A*(n i:ℝ))).card : ℝ) * δ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ C * n i * δ := mul_le_mul_of_nonneg_right hcard hδ.le
    _ = C * δ * n i := mul_right_comm ..
    _ < ε * n i := mul_lt_mul_of_pos_right hCδ hi

theorem lawPairLemma : LawPairLemma := by
  intro g x ν _ hx hS hL A F hF hs
  obtain ⟨hc, h0, he⟩ := pairMarginal_props ν hF hs
  have hK : IsCompact (deckBox A) := isCompact_univ.prod isCompact_Icc
  let U (n : ℕ) (p : Deck) := lineSample x A n (fun q => F (p,q))
  -- Let the first line vary near p while the scale tends to infinity.
  have hU (p : Deck) : Tendsto (fun z : ℕ × Deck => U z.1 z.2) (atTop ×ˢ 𝓝 p)
      (𝓝 (pairMarginal ν F p)) := by
    have hline : Tendsto (fun n => lineSample x A n (fun q => F (p,q))) atTop
        (𝓝 (pairMarginal ν F p)) :=
      hL A (fun q => F (p,q)) (by fun_prop) (fun s b hb => hs p (s,b) (Or.inr hb))
    refine tendsto_lineSample hx hS A (u := fun (z : ℕ × Deck) q => F (z.2,q))
      (n := Prod.fst) (v := fun q => F (p,q)) tendsto_fst hline ?_
    intro ε hε
    have hloc : ∀ᶠ q in 𝓝 p, ∀ t ∈ deckBox A, dist (F (p,t)) (F (q,t)) ≤ ε := by
      refine hK.eventually_forall_of_forall_eventually fun t _ => ?_
      have h : Continuous (fun z : Deck × Deck => dist (F (p,z.2)) (F z)) := by fun_prop
      exact (h.tendsto (p,t)).eventually_le_const (by simpa only [dist_self] using hε)
    exact tendsto_snd.eventually hloc
  -- The joint limit gives uniformity in the first line on the same compact box.
  have hunif (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ p ∈ deckBox A,
      dist (pairMarginal ν F p) (U n p) ≤ ε := by
    have hnear : ∀ᶠ z : ℕ × Deck in atTop ×ˢ 𝓝ˢ (deckBox A),
        dist (pairMarginal ν F z.2) (U z.1 z.2) ≤ ε := by
      refine hK.mem_prod_nhdsSet_of_forall fun p _ => ?_
      exact (((hc.tendsto p).comp tendsto_snd).dist (hU p)).eventually_le_const
        (by rwa [dist_self])
    exact hnear.curry.mono fun _ h => h.self_of_nhdsSet
  rw [← he]
  refine (tendsto_lineSample hx hS A (u := U) (v := pairMarginal ν F) tendsto_id
    (hL A (pairMarginal ν F) hc h0) hunif).congr' ?_
  filter_upwards with n
  dsimp only [id, lineSample, U]
  rw [← Finset.sum_div, div_div, pow_two]

end
end Four.Scene

/- Moving pair readings through a scene and summing the tests by ordered wire pairs. -/
namespace Four
noncomputable section
open Filter Topology Finset

namespace Scene
variable {g : ℝ} {x : Scene g}

/-- Enlarging the window adds only pairs with zero fare. -/
private lemma Fine.pairs_window (hx : x.Fine) (hg : 0 < g) (f : Duo → ℝ)
    {S : Finset Wire} (hs : x.win 2 ⊆ S) (hlines : ∀ l ∈ S, l ∈ x.lines) :
    pairs f x = ∑ l ∈ S, ∑ m ∈ S, fares g l m * f (l.hue, m.hue) := by
  rw [pairs, if_pos hx, ← sum_product', ← sum_product']
  refine sum_subset (product_subset_product hs hs) ?_
  rintro ⟨l, m⟩ hlm hn
  obtain ⟨hl, hm⟩ := mem_product.mp hlm
  have hl' := hlines l hl
  have hm' := hlines m hm
  refine mul_eq_zero.mpr (Or.inl (x.fares_zero hg hl' hm' ?_))
  by_contra! hab
  exact hn (mem_product.mpr ⟨hx.mem.mpr ⟨hl', hab.1.le⟩, hx.mem.mpr ⟨hm', hab.2.le⟩⟩)

/-- Read the pairs at a translated site using a window of the original scene. -/
lemma Fine.pairs_shift (hx : x.Fine) (hg : 0 < g) (f : Duo → ℝ) (i : Z) (R : ℝ)
    (hr : 2*‖i‖+2 ≤ R) :
    pairs f ((act g).shift i x) = ∑ l ∈ x.win R, ∑ m ∈ x.win R,
      (lamp (meet g l.deck m.deck - up i) * toll g l.hue m.hue) * f (l.hue,m.hue) := by
  classical
  have hs : ((act g).shift i x).win 2 ⊆ (x.win R).image (Wire.move i) := by
    intro l hl
    obtain ⟨hl', hb⟩ := (hx.shift i).mem.mp hl
    rw [lines_shift] at hl'
    obtain ⟨m, hm, rfl⟩ := hl'
    refine mem_image.mpr ⟨m, hx.mem.mpr ⟨hm, ?_⟩, rfl⟩
    change |m.b + (up i).1 * m.v - (up i).2| ≤ 2 at hb
    have hi := (up_norm i).le
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hi
    have hv : |(up i).1 * m.v| ≤ ‖i‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) m.hue.bound).trans hi.1
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hb, abs_le.mp hv, abs_le.mp hi.2, hr]
  have hlines : ∀ l ∈ (x.win R).image (Wire.move i), l ∈ ((act g).shift i x).lines := by
    intro l hl
    rw [lines_shift]
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hl
    exact ⟨m, (hx.mem.mp hm).1, rfl⟩
  rw [(hx.shift i).pairs_window hg f hs hlines]
  simp only [sum_image (Wire.move_inj i).injOn]
  refine sum_congr rfl fun l hl => sum_congr rfl fun m hm => ?_
  change (lamp (meet g (l.move i).deck (m.move i).deck) * toll g l.hue m.hue) *
    f (l.hue, m.hue) = _
  by_cases hk : l.k = m.k
  · have hz : mask l.hue m.hue = 0 := if_pos hk
    simp [toll, hz]
  rw [x.meet_shift hg (hx.mem.mp hl).1 (hx.mem.mp hm).1 hk i]

/-- In a common window, group all observations by ordered pair of wires. -/
private lemma Fine.sum_pairs (hx : x.Fine) (hg : 0 < g) (f : Z → Duo → ℝ) (M : ℕ) (R : ℝ)
    (hr : 2*(M:ℝ)+2 ≤ R) :
    ∑ i ∈ sq M, pairs (f i) ((act g).shift i x) =
      ∑ l ∈ x.win R, ∑ m ∈ x.win R, toll g l.hue m.hue *
        ∑ i ∈ sq M, lamp (meet g l.deck m.deck - up i) * f i (l.hue,m.hue) := by
  calc
    _ = ∑ i ∈ sq M, ∑ l ∈ x.win R, ∑ m ∈ x.win R,
        (lamp (meet g l.deck m.deck - up i) * toll g l.hue m.hue) * f i (l.hue,m.hue) := by
      refine sum_congr rfl fun i hi => hx.pairs_shift hg (f i) i R ?_
      linarith only [mem_sq.mp hi, hr]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_comm (lamp _), mul_assoc]

end Scene

/-- The uniform error per pair is multiplied by a bounded toll and at most
quadratically many pairs, canceled by the area normalization. -/
theorem pairRideLemma : PairRideLemma := by
  intro g hg x hx F hF A hs B hB hslow
  obtain ⟨C, hC⟩ := hslow
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let T := 1 / min g 1
  have hT : 0 < T := one_div_pos.mpr (lt_min hg zero_lt_one)
  let δ := ε / (C^2 * T + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hCδ : C^2 * (T * δ) < ε := calc
    _ = C^2 * T * δ := (mul_assoc ..).symm
    _ < (C^2 * T + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
    _ = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [tollLemma hg F hF A hs δ hδ, hC, eventually_gt_atTop 0] with n htoll hcard hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hR : 2*((A*n : ℕ) : ℝ)+2 ≤ B*(n:ℝ) := by
    have h : 2*(A*n)+2 ≤ B*n := by
      refine le_trans ?_ (Nat.mul_le_mul_right n hB)
      rw [add_mul, mul_assoc]
      omega
    exact_mod_cast h
  rw [Real.dist_eq, sub_zero, (hx n).sum_pairs hg (fun i => F (atScale n i)) (A*n) (B*(n:ℝ)) hR,
    ← sub_div, abs_div, abs_of_pos (pow_pos hn' _), div_lt_iff₀ (pow_pos hn' _)]
  simp only [← sum_sub_distrib, ← mul_sub]
  let W := (x n).win (B*(n:ℝ))
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _l ∈ W, ∑ _m ∈ W, T * δ := by
      refine sum_le_sum fun l _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
      rw [abs_mul, abs_of_nonneg (toll_nn ..)]
      exact mul_le_mul (toll_bound hg _ _) (htoll l m) (abs_nonneg _) hT.le
    _ = (W.card : ℝ)^2 * (T * δ) := by simp only [sum_const, nsmul_eq_mul, pow_two, mul_assoc]
    _ ≤ (C*n)^2 * (T * δ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity)
    _ = C^2 * (T * δ) * (n:ℝ)^2 := by rw [mul_pow, mul_right_comm]
    _ < ε * (n:ℝ)^2 := mul_lt_mul_of_pos_right hCδ (pow_pos hn' _)

end
end Four

/- Lamp-weighted samples identify the mean and detect integrability of nonnegative functions. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

variable {X : Type} [TopologicalSpace X]

/-- Scalar weights only need macroscopic convergence of the observable and its envelope. -/
theorem Act.weighted_real (T : Act X) {x : X} {f w : X → ℝ} {b c : ℝ}
    (hf : T.Macro f b x) (hw : T.Macro w c x) (hl : ∀ y, |f y| ≤ w y) (hc : |b| ≤ c)
    (F : P → ℝ) (hF : Continuous F) (A : ℕ) (hs : ∀ y, (A:ℝ) ≤ ‖y‖ → F y = 0) :
    Tendsto (fun n : ℕ => (∑ j ∈ sq (A*n), F (atScale n j) * f (T.shift j x)) / (n:ℝ)^2)
      atTop (𝓝 ((∫ y, F y) * b)) := by
  rw [← integral_mul_const]
  refine weightedLemma T x (fun a y => a * f y) (fun a => a * b) w c ?_ ?_
    (fun y => (abs_nonneg _).trans (hl y)) ?_ ?_ hw ?_ F hF A hs
  · funext y; simp
  · exact zero_mul b
  · intro a d y
    rw [← sub_mul, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hl y) (abs_nonneg _)
  · intro a d
    rw [← sub_mul, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  · intro a C ε hε
    have hp : 0 < |a| + 1 := by positivity
    filter_upwards [hf C _ (div_pos hε hp)] with n hn i hi
    rw [avg, ← mul_sum, mul_div_assoc, ← mul_sub, abs_mul]
    exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hn i hi) (abs_nonneg _) hp.le).trans
      (mul_div_cancel₀ ε hp.ne').le

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X]

private lemma Act.sample_ae (T : Act X) {μ : ProbabilityMeasure X} (he : Extremal T.Inv μ)
    {f : X → ℝ} (hm : Measurable f) (hi : Integrable f (μ : Measure X)) :
    ∀ᵐ x ∂(μ : Measure X), T.Sample f (∫ y, f y ∂(μ : Measure X)) x := by
  filter_upwards [macroLemma T he hi hm, macroLemma T he hi.abs hm.abs] with x hf hw
  exact T.weighted_real hf hw (fun _ => le_rfl) abs_integral_le_integral_abs
    lamp cont_lamp 1 (fun _ hy => lamp_eq_zero (by simpa using hy))

/-- For a nonnegative observable each truncation has mean bounded by the given sample
limit. Monotone convergence then gives a finite integral for the observable itself. -/
private lemma Act.integrable_of_sample (T : Act X) {μ : ProbabilityMeasure X}
    (he : Extremal T.Inv μ) {f : X → ℝ} {b : ℝ} (hm : Measurable f)
    (hs : ∀ᵐ x ∂(μ : Measure X), T.Sample f b x) (hn : ∀ y, 0 ≤ f y) :
    Integrable f (μ : Measure X) := by
  let g (k : ℕ) (y : X) := min (f y) (k : ℝ)
  have hgm (k : ℕ) : Measurable (g k) := hm.min measurable_const
  have hgn (k : ℕ) (y : X) : 0 ≤ g k y := le_min (hn y) (Nat.cast_nonneg _)
  have hgi (k : ℕ) : Integrable (g k) (μ : Measure X) := by
    refine Integrable.of_bound (hgm k).aestronglyMeasurable k (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hgn k y)]
    exact min_le_right _ _
  have hb (k : ℕ) : (∫ y, g k y ∂(μ : Measure X)) ≤ b := by
    obtain ⟨x, hgx, hfx⟩ := ((T.sample_ae he (hgm k) (hgi k)).and hs).exists
    apply (mul_le_mul_iff_right₀ lamp_integral_pos).mp
    refine le_of_tendsto_of_tendsto' hgx hfx fun n => ?_
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (lamp_nn _)
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).mpr ?_⟩
  have hmono : Monotone (fun k y => ENNReal.ofReal (g k y)) := by
    intro i j hij y
    exact ENNReal.ofReal_mono (min_le_min le_rfl (Nat.cast_le.mpr hij))
  calc
    _ ≤ ∫⁻ y, ⨆ k, ENNReal.ofReal (g k y) ∂(μ : Measure X) := by
      apply lintegral_mono
      intro y
      obtain ⟨k, hk⟩ := exists_nat_ge (f y)
      exact le_iSup_of_le k (by simp [g, min_eq_left hk])
    _ = ⨆ k, ∫⁻ y, ENNReal.ofReal (g k y) ∂(μ : Measure X) :=
      lintegral_iSup (fun k => (hgm k).ennreal_ofReal) hmono
    _ ≤ ENNReal.ofReal b := by
      refine iSup_le fun k => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hgi k) (Eventually.of_forall (hgn k))]
      exact ENNReal.ofReal_mono (hb k)
    _ < ⊤ := ENNReal.ofReal_lt_top

theorem sampleLemma : SampleLemma := by
  intro X _ _ _ _ _ _ T μ he f b hm hs h
  have hi : Integrable f (μ : Measure X) := h.elim (T.integrable_of_sample he hm hs) id
  obtain ⟨x, hix, hsx⟩ := ((T.sample_ae he hm hi).and hs).exists
  exact ⟨hi, mul_left_cancel₀ lamp_integral_pos.ne' (tendsto_nhds_unique hix hsx)⟩

end
end Four

/- Recover the mean of weighted crossings from the pair law in a typical scene. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

namespace Scene
variable {g a : ℝ} {μ : Law g} {x : Scene g}

private def pairTest (g : ℝ) (f : C(Duo, ℝ)) (z : Deck × Deck) : ℝ :=
  toll g z.1.1 z.2.1 * (lamp (meet g z.1 z.2) * f (z.1.1,z.2.1))

private lemma continuous_pairTest (hg : 0 < g) (f : C(Duo, ℝ)) :
    Continuous (pairTest g f) := by
  have hp : Continuous (fun z : Deck × Deck => (z.1.1,z.2.1)) :=
    continuous_fst.fst.prodMk continuous_snd.fst
  exact ((cont_toll hg).comp hp).mul
    ((cont_lamp.comp (cont_meet hg)).mul (f.continuous.comp hp))

private lemma pairTest_support (hg : 0 < g) (f : C(Duo, ℝ)) (s t : Deck)
    (h : ((8 : ℕ) : ℝ) ≤ |s.2| ∨ ((8 : ℕ) : ℝ) ≤ |t.2|) : pairTest g f (s,t) = 0 := by
  obtain ⟨hs, ht⟩ := meet_bound hg s t
  have hy : 1 ≤ ‖meet g s t‖ := by
    norm_num at h
    rcases h with h|h <;> linarith only [h, hs, ht]
  simp only [pairTest, lamp_eq_zero hy, zero_mul, mul_zero]

/-- The Jacobian for the two offsets cancels exactly the denominator in the toll. -/
private lemma integral_pairTest (hg : 0 < g) (f : C(Duo, ℝ)) (ν : Measure Hue) :
    (∫ s, ∫ t, ∫ b, ∫ c, pairTest g f ((s,b),(t,c)) ∂volume ∂volume ∂ν ∂ν) =
      (∫ y, lamp y) * ∫ s, ∫ t, mask s t * f (s,t) ∂ν ∂ν := by
  have hc : HasCompactSupport lamp := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) 1) ?_
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hp (lamp_eq_zero h.le)
  have inner (s t : Hue) : (∫ b, ∫ c, pairTest g f ((s,b),(t,c))) =
      (∫ y, lamp y) * (mask s t * f (s,t)) := by
    have hn := speed_ne hg s t
    simp only [pairTest, integral_const_mul, integral_mul_const,
      meet_integral s t hn lamp cont_lamp hc]
    rw [toll, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (abs_pos.mpr hn).ne',
      mul_assoc, mul_left_comm]
  simp_rw [inner, integral_const_mul]

private lemma pairs_smul (c : ℝ) (f : C(Duo, ℝ)) (x : Scene g) :
    pairs (c • f : C(Duo, ℝ)) x = c * pairs f x := by
  unfold pairs
  split
  · simp [mul_sum, mul_left_comm c]
  · rw [mul_zero]

/-- The pair law gives the limit in the moving window. Pair ride transfers it to
lamp-weighted translates of the fixed scene. -/
private lemma Typical.sample_pairs (hx : Typical μ x) (hr : PairRideLemma) (hg : 0 < g)
    (hi : μ ∈ Invar g) (hc : Spend μ a) (f : C(Duo, ℝ)) :
    (act g).Sample (pairs f) (∫ s, ∫ t, mask s t * f (s,t) ∂palette μ ∂palette μ) x := by
  have hp := lawPairLemma (palette μ) hx.1 hx.slow (hx.law hi hc)
  have hlim := hp 8 (pairTest g f) (continuous_pairTest hg f) (pairTest_support hg f)
  rw [integral_pairTest hg] at hlim
  let F : P → C(Duo, ℝ) := fun y => lamp y • f
  have hF : Continuous F := cont_lamp.smul continuous_const
  have hcut : ∀ y, ((1 : ℕ) : ℝ) ≤ ‖y‖ → F y = 0 := by
    intro y hy
    rw [Nat.cast_one] at hy
    simp only [F, lamp_eq_zero hy, zero_smul]
  obtain ⟨C, -, hC⟩ := hx.slow 8
  have hride := hr hg (fun _ => x) (fun _ => hx.1) F hF 1 hcut 8 le_rfl ⟨C, hC⟩
  simpa only [Act.Sample, F, pairs_smul, ContinuousMap.smul_apply, smul_eq_mul,
    pairTest, dataAt, sub_add_cancel, zero_add] using hride.add hlim

/-- The mean crossing measure is the product of the two palettes off the same-slot pairs. -/
theorem pairIdentity (hr : PairRideLemma) (hm : PairsMeasure) (hs : SampleLemma) :
    PairIdentity := by
  intro g a hg μ he hc f hf
  have sample (u : C(Duo, ℝ)) := hs (act g) he (pairs u)
    (∫ s, ∫ t, mask s t * u (s,t) ∂palette μ ∂palette μ) (hm hg u).1
    ((typical_ae he hc).mono fun _ hx => hx.sample_pairs hr hg he.1 hc u)
  -- First use nonnegativity for the constant test; its integral then controls every test.
  have hd : Integrable (debit (g := g)) (μ : Measure (Scene g)) :=
    (sample 1 (Or.inl (hm hg 1).2.1)).1
  let u : C(Duo, ℝ) := ⟨f, hf⟩
  refine sample u (Or.inr ?_)
  refine (hd.const_mul ‖u‖).mono' (hm hg u).1.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using (hm hg u).2.2 x

end Scene
end
end Four

/- Compact stationary scenes and their intensity laws. -/
namespace Four.Scene

theorem price : PriceLemma := priceLemma startLemma quadLemma

theorem product : PairIdentity := pairIdentity pairRideLemma pairsMeasure sampleLemma

end Four.Scene
