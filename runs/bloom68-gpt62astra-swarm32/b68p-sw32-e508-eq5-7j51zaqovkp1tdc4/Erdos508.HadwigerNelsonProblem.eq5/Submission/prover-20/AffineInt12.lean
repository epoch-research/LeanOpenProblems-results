import Submission.Mean

/-! # Affine-covariant scalar extension (local extension and covariance) -/

noncomputable section

namespace AffineInt12
open MeasureTheory

def Local (f : ℝ → ℝ) : Prop := ∃ R M : ℝ, 0 ≤ R ∧ 0 ≤ M ∧ (∀ x, |f x| ≤ M) ∧ (∀ x, R < |x| → f x = 0)
structure Ext where
  toFun : (ℝ → ℝ) → ℝ
  add : ∀ {f g}, Local f → Local g → toFun (f+g) = toFun f + toFun g
  smul : ∀ (c : ℝ) {f}, Local f → toFun (c • f) = c * toFun f
  pos : ∀ {f}, Local f → (∀ x, 0 ≤ f x) → 0 ≤ toFun f
  regular : ∀ {f}, Local f → Integrable f → toFun f = ∫ x, f x

lemma Local.add {f g : ℝ → ℝ} (hf : Local f) (hg : Local g) : Local (f+g) := by
  obtain ⟨R, M, hR, hM, hf, hfS⟩ := hf
  obtain ⟨S, N, hS, hN, hg, hgS⟩ := hg
  refine ⟨max R S, M+N, hR.trans (le_max_left _ _), add_nonneg hM hN, ?_, ?_⟩
  · exact fun x => (abs_add_le _ _).trans (add_le_add (hf x) (hg x))
  · intro x hx
    change f x + g x = 0
    rw [hfS x ((le_max_left ..).trans_lt hx), hgS x ((le_max_right ..).trans_lt hx), add_zero]

lemma Local.neg {f : ℝ → ℝ} (hf : Local f) : Local (-f) := by
  obtain ⟨R, M, hR, hM, hf, hfS⟩ := hf
  refine ⟨R, M, hR, hM, fun x => ?_, fun x hx => ?_⟩
  · simpa only [Pi.neg_apply, abs_neg] using hf x
  · simp only [Pi.neg_apply, hfS x hx, neg_zero]

lemma Local.trans {f : ℝ → ℝ} (hf : Local f) (s : ℝ) : Local (fun x => f (x+s)) := by
  obtain ⟨R, M, hR, hM, hf, hfS⟩ := hf
  refine ⟨R+|s|, M, add_nonneg hR (abs_nonneg _), hM, fun x => hf _, fun x hx => hfS _ ?_⟩
  have h := abs_sub (x+s) s
  rw [add_sub_cancel_right] at h
  linarith

lemma Local.dil {f : ℝ → ℝ} (hf : Local f) (r : ℝ) (hr : r ≠ 0) : Local (fun x => f (r*x)) := by
  obtain ⟨R, M, hR, hM, hf, hfS⟩ := hf
  refine ⟨R/|r|, M, div_nonneg hR (abs_nonneg _), hM, fun x => hf _, fun x hx => hfS _ ?_⟩
  rw [abs_mul, mul_comm]
  exact (div_lt_iff₀ (abs_pos.mpr hr)).mp hx


private theorem majorantFixture {f : ℝ → ℝ} (hf : Local f) :
    ∃ g : ℝ → ℝ, Local g ∧ Integrable g ∧ ∀ x, |f x| ≤ g x := by
  obtain ⟨R, M, hR, hM, hB, hS⟩ := hf
  let I := Set.Icc (-R) R
  let g := I.indicator (fun _ => M)
  have hI {x : ℝ} : x ∈ I ↔ |x| ≤ R := abs_le.symm
  refine ⟨g, ⟨R, M, hR, hM, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ I
    · simp [g, hx, abs_of_nonneg hM]
    · simp [g, hx, hM]
  · intro x hx
    exact Set.indicator_of_notMem (fun h => hx.not_ge (hI.mp h)) _
  · exact (integrableOn_const (μ := volume) (s := I) isCompact_Icc.measure_lt_top.ne).integrable_indicator
      measurableSet_Icc
  · intro x
    by_cases hx : x ∈ I
    · simpa [g, hx] using hB x
    · simp [g, hx, hS x (lt_of_not_ge (fun h => hx (hI.mpr h)))]


lemma Local.smul {f : ℝ → ℝ} (hf : Local f) (c : ℝ) : Local (c • f) := by
  obtain ⟨R, M, hR, hM, hf, hfs⟩ := hf
  refine ⟨R, |c| * M, hR, mul_nonneg (abs_nonneg _) hM, fun x => ?_, fun x hx => ?_⟩
  · change |c * f x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
  · change c * f x = 0
    rw [hfs x hx, mul_zero]

private def V : Submodule ℝ (ℝ → ℝ) where
  carrier := Local
  zero_mem' := ⟨0, 0, le_rfl, le_rfl, by simp, by simp⟩
  add_mem' := Local.add
  smul_mem' := fun c _ h => h.smul c

private def S : Submodule ℝ V where
  carrier := {f : V | Integrable f.1 volume}
  zero_mem' := integrable_zero _ _ _
  add_mem' := fun ha hb => Integrable.add ha hb
  smul_mem' := fun c _ h => Integrable.smul c h

private def P : V →ₗ.[ℝ] ℝ where
  domain := S
  toFun :=
    { toFun := fun f => ∫ x, f.1.1 x
      map_add' := fun f g => integral_add f.2 g.2
      map_smul' := fun c f => integral_smul c f.1.1 }

private def C : PointedCone ℝ V where
  carrier := {f : V | ∀ x, 0 ≤ f.1 x}
  zero_mem' := by simp
  add_mem' := fun hf hg x => add_nonneg (hf x) (hg x)
  smul_mem' := fun c _ hf x => mul_nonneg c.2 (hf x)

/-- Independent test witness. Produced from the M. Riesz extension theorem, not an axiom. -/
theorem exists_ext : Nonempty Ext := by
  classical
  have hn : ∀ x : P.domain, (x : V) ∈ C → 0 ≤ P x := fun _ h => integral_nonneg h
  have hd : ∀ y : V, ∃ x : P.domain, (x : V) + y ∈ C := by
    intro y
    obtain ⟨g, hg, hi, hfg⟩ := majorantFixture y.2
    refine ⟨⟨⟨g, hg⟩, hi⟩, fun t => ?_⟩
    change 0 ≤ g t + y.1 t
    linarith [(abs_le.mp (hfg t)).1]
  obtain ⟨L, hL, hp⟩ := riesz_extension C P hn hd
  let E (f : ℝ → ℝ) := if hf : Local f then L ⟨f, hf⟩ else 0
  have ev {f : ℝ → ℝ} (hf : Local f) : E f = L ⟨f, hf⟩ := dif_pos hf
  refine ⟨{toFun := E, add := ?_, smul := ?_, pos := ?_, regular := ?_}⟩
  · intro f g hf hg
    rw [ev (hf.add hg), ev hf, ev hg]
    exact L.map_add ⟨f, hf⟩ ⟨g, hg⟩
  · intro c f hf
    rw [ev (hf.smul c), ev hf]
    exact L.map_smul c ⟨f, hf⟩
  · intro f hf hf0
    rw [ev hf]
    exact hp ⟨f, hf⟩ hf0
  · intro f hf hi
    rw [ev hf]
    exact hL ⟨⟨f, hf⟩, hi⟩

end AffineInt12

end

/-
# Affine-covariant extension of integration on the real line

We average on the **functionals**, not on the original functions, so no
measurability of any orbit is needed. Every extension is bounded at a fixed
local function by the integral of the same interval majorant. The first
average is over all translations. The second is over positive dilations,
normalized by their Jacobian; these preserve translation invariance.
-/

noncomputable section

namespace AffineInt12

open MeasureTheory DiscreteBox

/-- A positive integral extension with the same change-of-variable laws as
Lebesgue integration for translations and positive dilations. -/
structure CovExt extends Ext where
  trans : ∀ {f}, Local f → ∀ s : ℝ, toFun (fun x => f (x + s)) = toFun f
  dil : ∀ {f}, Local f → ∀ r : ℝ, 0 < r → toFun (fun x => f (r * x)) = r⁻¹ * toFun f

/-- A fixed local function has a local integrable majorant, independently of
which extension will be evaluated at it. -/
private theorem exists_majorant {f : ℝ → ℝ} (hf : Local f) :
    ∃ g : ℝ → ℝ, Local g ∧ Integrable g ∧ ∀ x, |f x| ≤ g x := by
  obtain ⟨R, M, hR, hM, hB, hS⟩ := hf
  let I := Set.Icc (-R) R
  let g := I.indicator (fun _ => M)
  have hI {x : ℝ} : x ∈ I ↔ |x| ≤ R := abs_le.symm
  refine ⟨g, ⟨R, M, hR, hM, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ I
    · simp [g, hx, abs_of_nonneg hM]
    · simp [g, hx, hM]
  · intro x hx
    exact Set.indicator_of_notMem (fun h => hx.not_ge (hI.mp h)) _
  · exact (integrableOn_const (μ := volume) (s := I) isCompact_Icc.measure_lt_top.ne).integrable_indicator
      measurableSet_Icc
  · intro x
    by_cases hx : x ∈ I
    · simpa [g, hx] using hB x
    · simp [g, hx, hS x (lt_of_not_ge (fun h => hx (hI.mpr h)))]

private theorem values_bdd {X : Type*} (A : X → Ext) {f : ℝ → ℝ} (hf : Local f) :
    Bdd (fun t => (A t).toFun f) := by
  obtain ⟨g, hg, hi, hfg⟩ := exists_majorant hf
  refine ⟨∫ x, g x, fun t => abs_le.mpr ?_⟩
  have h₁ := (A t).pos (hg.add hf) (fun x => (show 0 ≤ g x + f x by
    linarith [(abs_le.mp (hfg x)).1]))
  have h₂ := (A t).pos (hg.add hf.neg) (fun x => (show 0 ≤ g x + - f x by
    linarith [(abs_le.mp (hfg x)).2]))
  have hn := (A t).smul (-1) hf
  rw [neg_one_smul, neg_one_mul] at hn
  rw [(A t).add hg hf, (A t).regular hg hi] at h₁
  rw [(A t).add hg hf.neg, hn, (A t).regular hg hi] at h₂
  constructor <;> linarith

/-- An additive positive normalized mean is automatically homogeneous over the reals. -/
private theorem mean_const_mul {X : Type*} (m : Mean X) {f : X → ℝ} (hf : Bdd f) (c : ℝ) :
    m.eval (fun x => c * f x) = c * m.eval f := by
  obtain ⟨C, hC⟩ := hf
  have h (s : ℝ) (x : X) : |s * f x| ≤ C * |s| := by
    rw [abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg s)
  let L : ℝ →+ ℝ :=
    { toFun := fun s => m.eval (fun x => s * f x)
      map_zero' := by simp only [zero_mul, m.map_const]
      map_add' := fun a b => by
        simpa only [add_mul] using m.map_add (f := fun x => a * f x) (h := fun x => b * f x)
          ⟨_, h a⟩ ⟨_, h b⟩ }
  have hL : Continuous L := AddMonoidHomClass.continuous_of_bound L C fun s => by
    simpa [Real.norm_eq_abs, L] using m.eval_bound (h s)
  simpa [L, smul_eq_mul] using map_real_smul L hL c (1 : ℝ)

/-- The pointwise invariant average of any family of extensions is still an
extension. Values at non-local functions are unconstrained throughout. -/
private def average {G : Type*} [CommMonoid G] (A : G → Ext) : Ext where
  toFun f := (DiscreteBox.commMean G).eval (fun t => (A t).toFun f)
  add {f g} hf hg := by
    simp only [fun t => (A t).add hf hg]
    exact (DiscreteBox.commMean G).map_add (values_bdd A hf) (values_bdd A hg)
  smul c {f} hf := by
    simp only [fun t => (A t).smul c hf]
    exact mean_const_mul (DiscreteBox.commMean G) (values_bdd A hf) c
  pos {f} hf hpos := by
    simpa only [(DiscreteBox.commMean G).map_const] using
      (DiscreteBox.commMean G).map_mono (bdd_const 0) (values_bdd A hf) (fun t => (A t).pos hf hpos)
  regular {f} hf hi := by simp only [fun t => (A t).regular hf hi, Mean.map_const]

private def translated (e : Ext) (s : ℝ) : Ext where
  toFun f := e.toFun (fun x => f (x + s))
  add {_ _} hf hg := e.add (hf.trans s) (hg.trans s)
  smul c {_} hf := e.smul c (hf.trans s)
  pos {_} hf hpos := e.pos (hf.trans s) (fun x => hpos (x + s))
  regular {f} hf hi := (e.regular (hf.trans s)
    ((measurePreserving_add_right volume s).integrable_comp_of_integrable hi)).trans
    (integral_add_right_eq_self f s)

private def translationAverage (e : Ext) : Ext :=
  average (fun s : Multiplicative ℝ => translated e s.toAdd)

private theorem translationAverage_trans (e : Ext) {f : ℝ → ℝ} (hf : Local f) (s : ℝ) :
    (translationAverage e).toFun (fun x => f (x + s)) = (translationAverage e).toFun f := by
  change (DiscreteBox.commMean (Multiplicative ℝ)).eval
    (fun t => e.toFun (fun x => f ((x + t.toAdd) + s))) = _
  simp_rw [add_assoc]
  exact commMean_shift (values_bdd (fun t : Multiplicative ℝ => translated e t.toAdd) hf)
    (Multiplicative.ofAdd s)

private abbrev Scale := {r : ℝ // 0 < r}

/-- The Jacobian factor is essential: after normalization, regular functions
retain their original integral, regardless of the scale. -/
private def dilated (e : Ext) (r : Scale) : Ext where
  toFun f := r.1 * e.toFun (fun x => f (r.1 * x))
  add {f g} hf hg := (congrArg (r.1 * ·) (e.add (hf.dil r r.2.ne') (hg.dil r r.2.ne'))).trans (mul_add ..)
  smul c {f} hf := (congrArg (r.1 * ·) (e.smul c (hf.dil r r.2.ne'))).trans (mul_left_comm ..)
  pos {f} hf hpos := mul_nonneg r.2.le (e.pos (hf.dil r r.2.ne') fun x => hpos (r.1 * x))
  regular {f} hf hi := by
    rw [e.regular (hf.dil r r.2.ne') (hi.comp_mul_left' r.2.ne'), Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.mpr r.2), smul_eq_mul, mul_inv_cancel_left₀ r.2.ne']

private def dilationAverage (e : Ext) : Ext := average (dilated e)

private theorem dilationAverage_trans (e : Ext)
    (ht : ∀ {f}, Local f → ∀ s : ℝ, e.toFun (fun x => f (x + s)) = e.toFun f)
    {f : ℝ → ℝ} (hf : Local f) (s : ℝ) :
    (dilationAverage e).toFun (fun x => f (x + s)) = (dilationAverage e).toFun f := by
  apply congrArg (DiscreteBox.commMean Scale).eval
  funext r
  apply congrArg (r.1 * ·)
  calc
    _ = e.toFun (fun x => f (r.1 * (x + s / r.1))) := by
      apply congrArg e.toFun
      funext x
      apply congrArg f
      field_simp [r.2.ne']
    _ = _ := ht (hf.dil r r.2.ne') (s / r.1)

private theorem dilationAverage_dil (e : Ext) {f : ℝ → ℝ} (hf : Local f) (r : ℝ) (hr : 0 < r) :
    (dilationAverage e).toFun (fun x => f (r * x)) = r⁻¹ * (dilationAverage e).toFun f := by
  apply (eq_inv_mul_iff_mul_eq₀ hr.ne').2
  let a : Scale := ⟨r, hr⟩
  calc
    _ = (DiscreteBox.commMean Scale).eval (fun b => r * (dilated e b).toFun (fun x => f (r * x))) :=
      (mean_const_mul _ (values_bdd (dilated e) (hf.dil r hr.ne')) r).symm
    _ = (DiscreteBox.commMean Scale).eval (fun b => (dilated e (b * a)).toFun f) := by
      apply congrArg (DiscreteBox.commMean Scale).eval
      funext b
      change r * (b.1 * e.toFun (fun x => f (r * (b.1 * x)))) =
        (b.1 * r) * e.toFun (fun x => f ((b.1 * r) * x))
      have h (x : ℝ) : r * (b.1 * x) = (b.1 * r) * x := by ac_rfl
      simp only [h]
    _ = _ := commMean_shift (values_bdd (dilated e) hf) a

/-- Make any positive extension affine-covariant. -/
def Ext.covariantize (e : Ext) : CovExt where
  toExt := dilationAverage (translationAverage e)
  trans := dilationAverage_trans _ (translationAverage_trans e)
  dil := dilationAverage_dil _

/-- Existence of an affine-covariant positive extension of integration. -/
theorem exists_covExt : Nonempty CovExt := exists_ext.map Ext.covariantize

end AffineInt12
