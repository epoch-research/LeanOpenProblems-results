import Submission.Replica17.Radial.Local12
import Submission.Replica17.Radial.Mean

/-!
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

private theorem values_bdd {X : Type*} (A : X → Ext) {f : ℝ → ℝ} (hf : Local f) :
    Bdd (fun t => (A t).toFun f) := by
  obtain ⟨g, hg, hi, hfg⟩ := hf.exists_integrable_majorant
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

/-- The pointwise invariant average of any family of extensions is still an
extension. Values at non-local functions are unconstrained throughout. -/
private def average {G : Type*} [CommMonoid G] (A : G → Ext) : Ext where
  toFun f := (DiscreteBox.commMean G).eval (fun t => (A t).toFun f)
  add {f g} hf hg := by
    simp only [fun t => (A t).add hf hg]
    exact (DiscreteBox.commMean G).map_add (values_bdd A hf) (values_bdd A hg)
  smul c {f} hf := by
    simp only [fun t => (A t).smul c hf]
    exact Mean.map_const_mul (DiscreteBox.commMean G) (values_bdd A hf) c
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
      (Mean.map_const_mul _ (values_bdd (dilated e) (hf.dil r hr.ne')) r).symm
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
