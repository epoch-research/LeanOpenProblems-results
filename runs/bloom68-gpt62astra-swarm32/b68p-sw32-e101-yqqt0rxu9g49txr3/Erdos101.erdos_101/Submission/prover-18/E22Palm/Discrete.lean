import FormalConjecturesUtil

/-!
# Discrete line-rooted Palm sections

Use the transversal of heights in `[0,1)` at integer time. This works without slope disintegration:
if a labelled line changes its intercept by `m*t-y` under a change of observer by `(t,y) ∈ ℤ²`,
one step is the time shift followed by the vertical shift returning that line to its transversal.
Both signed steps preserve the finite line-rooted measure. All measures here may be unnormalised.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Pointwise

namespace Erdos101.LinePalm

variable {X : Type*} [MeasurableSpace X]

/-- Change of integer observer, on configurations or on labelled flags. -/
structure Observers (X : Type*) [MeasurableSpace X] (μ : Measure X) where
  shift : ℤ → ℤ → X → X
  zero (x) : shift 0 0 x = x
  add (t k u j : ℤ) (x) : shift t k (shift u j x) = shift (t+u) (k+j) x
  preserving (t k) : MeasurePreserving (shift t k) μ μ

variable {μ : Measure X} (A : Observers X μ)

/-- Coordinate window for a height quantity. -/
def strip (b : X → ℝ) : Set X := b ⁻¹' Ico 0 1

theorem measurableSet_strip {b : X → ℝ} (hb : Measurable b) : MeasurableSet (strip b) :=
  hb measurableSet_Ico

omit [MeasurableSpace X] in
theorem mem_strip {b : X → ℝ} {x : X} : x ∈ strip b ↔ ⌊b x⌋ = 0 :=
  Int.floor_eq_zero_iff.symm

namespace Observers

/-- The change of observer is invertible even if only the forward cocycle was given. -/
def perm (t j : ℤ) : X ≃ᵐ X where
  toFun := A.shift t j
  invFun := A.shift (-t) (-j)
  left_inv x := by simp only [A.add, neg_add_cancel, A.zero]
  right_inv x := by simp only [A.add, add_neg_cancel, A.zero]
  measurable_toFun := (A.preserving t j).measurable
  measurable_invFun := (A.preserving (-t) (-j)).measurable

@[instance_reducible] def vertAction : AddAction ℤ X where
  vadd j := A.shift 0 j
  zero_vadd := A.zero
  add_vadd i j x := by
    change A.shift 0 (i+j) x = A.shift 0 i (A.shift 0 j x)
    simpa only [zero_add] using (A.add 0 i 0 j x).symm

variable {A} in
private theorem strip_fd {b : X → ℝ} (hb : Measurable b)
    (hb' : ∀ k x, b (A.shift 0 k x) = b x-k) :
    @IsAddFundamentalDomain ℤ X _ A.vertAction.toVAdd _ (strip b) μ := by
  let := A.vertAction
  refine IsAddFundamentalDomain.mk' (measurableSet_strip hb).nullMeasurableSet fun x => ?_
  refine ⟨⌊b x⌋, ?_, ?_⟩
  · change A.shift 0 _ x ∈ strip b
    simp only [mem_strip, hb', Int.floor_sub_intCast, sub_self]
  · intro k hk
    change A.shift 0 k x ∈ strip b at hk
    rw [mem_strip, hb', Int.floor_sub_intCast] at hk
    omega

/-- The elementary change of transversal: anchor by a line's intercept or by the actual height
of its incident event. Every vertically invariant nonnegative mark has the same intensity. -/
theorem change_strip {b y : X → ℝ} (hb : Measurable b) (hy : Measurable y)
    (hv : ∀ k x, b (A.shift 0 k x) = b x-k)
    (hw : ∀ k x, y (A.shift 0 k x) = y x-k)
    (f : X → ℝ≥0∞) (hf : ∀ k x, f (A.shift 0 k x) = f x) :
    ∫⁻ x in strip b, f x ∂μ = ∫⁻ x in strip y, f x ∂μ := by
  let := A.vertAction
  let : MeasurableConstVAdd ℤ X := ⟨fun k => (A.preserving 0 k).measurable⟩
  let : VAddInvariantMeasure ℤ X μ := ⟨fun k _ hs => (A.preserving 0 k).measure_preimage
    hs.nullMeasurableSet⟩
  exact (strip_fd hb hv).setLIntegral_eq (strip_fd hy hw) f hf

/-- Canonical root within a vertical orbit. -/
def wrap (b : X → ℝ) (x : X) : X := A.shift 0 ⌊b x⌋ x

theorem measurable_variable_shift (n) {k : X → ℤ} (hk : Measurable k) :
    Measurable (fun x => A.shift n (k x) x) := by
  have h : Measurable (fun p : ℤ × X => A.shift n p.1 p.2) :=
    measurable_from_prod_countable_right fun j => (A.preserving n j).measurable
  exact h.comp (hk.prodMk measurable_id)

theorem measurable_wrap {b : X → ℝ} (hb : Measurable b) : Measurable (A.wrap b) :=
  A.measurable_variable_shift 0 hb.floor

variable {m b : X → ℝ}

theorem wrap_vert (hv : ∀ k x, b (A.shift 0 k x) = b x-k) (k x) :
    A.wrap b (A.shift 0 k x) = A.wrap b x := by
  simp only [wrap, hv, Int.floor_sub_intCast, A.add, zero_add, sub_add_cancel]

theorem wrap_on_strip {x : X} (hx : x ∈ strip b) : A.wrap b x = x := by
  simp only [wrap, mem_strip.mp hx, A.zero]

/-- Time `n` in the line-rooted observer section, extended to the entire labelled space
by keeping the (integer) starting cell number. On the Palm measure that cell number is zero. -/
def step (m b : X → ℝ) (n : ℤ) (x : X) : X :=
  A.shift n (⌊b x+n*m x⌋ - ⌊b x⌋) x

theorem measurable_step (hm : Measurable m) (hb : Measurable b) (n) :
    Measurable (A.step m b n) :=
  A.measurable_variable_shift n ((hb.add (measurable_const.mul hm)).floor.sub hb.floor)

/-- Numerical slope/height transformation laws on the chosen line. -/
structure LineLaw (m b : X → ℝ) : Prop where
  slope (t k x) : m (A.shift t k x) = m x
  intercept (t k x) : b (A.shift t k x) = b x + t*m x-k

variable (h : A.LineLaw m b)

include h in
theorem vert_intercept (k x) : b (A.shift 0 k x) = b x-k := by
  simp only [h.intercept, Int.cast_zero, zero_mul, add_zero]

include h in
theorem floor_step (n x) : ⌊b (A.step m b n x)⌋ = ⌊b x⌋ := by
  rw [step, h.intercept, Int.floor_sub_intCast]
  omega

include h in
theorem step_add (n j : ℤ) (x : X) :
    A.step m b n (A.step m b j x) = A.step m b (n+j) x := by
  unfold step
  rw [A.add, h.intercept, h.slope, Int.floor_sub_intCast]
  apply congrArg (fun k => A.shift (n+j) k x)
  let k : ℤ := ⌊b x+j*m x⌋ - ⌊b x⌋
  have hval : b x+j*m x - (k:ℝ) + n*m x = b x+ (n+j:ℤ)*m x - k := by push_cast; ring
  rw [show (⌊b x+j*m x⌋ - ⌊b x⌋) = k from rfl, hval, Int.floor_sub_intCast]
  dsimp [k]; omega

theorem step_zero (m b : X → ℝ) (x) : A.step m b 0 x = x := by
  simp only [step, Int.cast_zero, zero_mul, add_zero, sub_self, A.zero]

/-- The measurable automorphism for use by two-sided Birkhoff. -/
def lineTime (hm : Measurable m) (hb : Measurable b) (n : ℤ) : X ≃ᵐ X where
  toFun := A.step m b n
  invFun := A.step m b (-n)
  left_inv x := by rw [A.step_add h, neg_add_cancel, A.step_zero]
  right_inv x := by rw [A.step_add h, add_neg_cancel, A.step_zero]
  measurable_toFun := A.measurable_step hm hb n
  measurable_invFun := A.measurable_step hm hb (-n)

include h in
theorem step_on_strip (n : ℤ) {x : X} (hx : x ∈ strip b) :
    A.step m b n x = A.wrap b (A.shift n 0 x) := by
  simp only [step, wrap, h.intercept, Int.cast_zero, sub_zero, mem_strip.mp hx,
    A.add, zero_add, add_zero]

/-- No absolute continuity or intensity assumptions are needed to prove Palm invariance. -/
theorem lineTime_preserving (hm : Measurable m) (hb : Measurable b) (n : ℤ) :
    MeasurePreserving (A.lineTime h hm hb n) (μ.restrict (strip b)) (μ.restrict (strip b)) := by
  let e := A.perm n 0
  have he : MeasurePreserving e μ μ := A.preserving n 0
  have he' : MeasurePreserving e (μ.restrict (strip b)) (μ.restrict (e '' strip b)) :=
    he.restrict_image_emb e.measurableEmbedding _
  let y := fun x => b (e.symm x)
  have hy : Measurable y := hb.comp e.symm.measurable
  have hw : ∀ k x, y (A.shift 0 k x) = y x-k := by
    intro k x
    change b (A.shift (-n) (-0) (A.shift 0 k x)) = b (A.shift (-n) (-0) x)-k
    have heq : A.shift (-n) (-0) (A.shift 0 k x) = A.shift 0 k (A.shift (-n) (-0) x) := by
      simp only [A.add, neg_zero, zero_add, add_zero]
    rw [heq, A.vert_intercept h]
  have heimg : e '' strip b = strip y := e.toEquiv.image_eq_preimage_symm _
  refine ⟨(A.lineTime h hm hb n).measurable, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf (A.lineTime h hm hb n).measurable]
  calc
    ∫⁻ x in strip b, f (A.step m b n x) ∂μ = ∫⁻ x in strip b, f (A.wrap b (e x)) ∂μ :=
      setLIntegral_congr_fun (measurableSet_strip hb) fun x hx => congrArg f (A.step_on_strip h n hx)
    _ = ∫⁻ x in e '' strip b, f (A.wrap b x) ∂μ :=
      he'.lintegral_comp (hf.comp (A.measurable_wrap hb))
    _ = ∫⁻ x in strip b, f (A.wrap b x) ∂μ := by
      rw [heimg]
      exact A.change_strip hy hb hw (A.vert_intercept h) _
        fun k x => congrArg f (A.wrap_vert (A.vert_intercept h) k x)
    _ = ∫⁻ x in strip b, f x ∂μ :=
      setLIntegral_congr_fun (measurableSet_strip hb) fun _ hx => congrArg f (A.wrap_on_strip hx)

include h in
/-- Both signed time-cells in an observed interval are the ordinary Birkhoff iterates. -/
theorem iterate_step (j : ℤ) (n : ℕ) (x : X) :
    (A.step m b j)^[n] x = A.step m b ((n:ℤ)*j) x := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, A.step_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, A.step_add h]
    congr 2; push_cast; ring

include h in
/-- Read a time-translating cell statistic along the line-rooted automorphism. `C` need not
be measurable for this pointwise identity; it can count the retained events in a half-open cell. -/
theorem cell_iterate {B : Type*} (C : ℤ → X → B)
    (hc : ∀ d t k x, C d (A.shift t k x) = C (t+d) x)
    (j : ℤ) (n : ℕ) (x : X) :
    C 0 ((A.step m b j)^[n] x) = C ((n:ℤ)*j) x := by
  rw [A.iterate_step h, step, hc, add_zero]

/-- Normalize a nonzero finite line-intensity law for probability-only ergodic lemmas. -/
def rootedProb {b : X → ℝ} (h0 : μ (strip b) ≠ 0) (hfin : μ (strip b) ≠ ∞) :
    ProbabilityMeasure X :=
  ⟨(μ (strip b))⁻¹ • μ.restrict (strip b), ⟨by
    simp only [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 hfin⟩⟩

theorem lineTime_preserving_prob (hm : Measurable m) (hb : Measurable b)
    (h0 : μ (strip b) ≠ 0) (hfin : μ (strip b) ≠ ∞) (n : ℤ) :
    MeasurePreserving (A.lineTime h hm hb n) (rootedProb h0 hfin) (rootedProb h0 hfin) := by
  have hpres := A.lineTime_preserving h hm hb n
  exact ⟨hpres.measurable, by
    change Measure.map _ (_ • _) = _ • _
    rw [Measure.map_smul, hpres.map_eq]⟩

/-- A property true a.e. for the rooted law and unchanged by vertical recentering holds almost
surely for *all* particle labels (when the ambient flag measure is base times counting). -/
theorem ae_from_strip {p : X → Prop} {b : X → ℝ} (hb : Measurable b)
    (hv : ∀ k x, b (A.shift 0 k x) = b x-k) (hp : ∀ k x, p (A.shift 0 k x) ↔ p x)
    (hr : ∀ᵐ x ∂μ.restrict (strip b), p x) : ∀ᵐ x ∂μ, p x := by
  let := A.vertAction
  let : MeasurableConstVAdd ℤ X := ⟨fun k => (A.preserving 0 k).measurable⟩
  let : VAddInvariantMeasure ℤ X μ := ⟨fun k _ hs => (A.preserving 0 k).measure_preimage
    hs.nullMeasurableSet⟩
  rw [ae_iff] at hr ⊢
  refine (strip_fd hb hv).measure_zero_of_invariant {x | ¬ p x} ?_ ?_
  · intro k
    rw [← preimage_vadd_neg]
    ext x; exact not_congr (hp (-k) x)
  · exact le_antisymm (le_trans (Measure.le_restrict_apply _ _) hr.le) bot_le

end Observers
end Erdos101.LinePalm
