import Submission.TaggedDegree
open Filter Complex Erdos104.TaggedDegree
namespace Erdos104.ScalarAxis
noncomputable section
variable {L : Type*} [Field L] [Algebra ℂ L]
def a (t : ℝ) : ℂ := (1 - (t:ℂ)*I)/2
def b (t : ℝ) : ℂ := (1 + (t:ℂ)*I)/2
def val (t : ℝ) (z w : L) : L := lin (a t) (b t) z w
theorem b_ne (t : ℝ) : b t ≠ 0 := by
  intro he
  have := congrArg Complex.re he
  simp [b] at this
def zeroRead (z w : L) : L := (z+w)/2
def slope (z w : L) : L := (w-z)*algebraMap ℂ L I/2
theorem val_eq (t : ℝ) (z w : L) : val t z w = zeroRead z w + algebraMap ℂ L (t : ℂ)*slope z w := by
  norm_num [val,lin,a,b,zeroRead,slope,map_ofNat]; ring
lemma reconstruct (z w : L) : zeroRead z w + algebraMap ℂ L I * slope z w = z ∧
    zeroRead z w - algebraMap ℂ L I * slope z w = w := by
  have := Algebra.charZero_of_charZero ℂ L
  have hI : algebraMap ℂ L I ^ 2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  constructor <;> dsimp [zeroRead,slope]
  · field_simp; linear_combination (w-z)*hI
  · field_simp; linear_combination (z-w)*hI
lemma injective_of_slope_ne (z w : L) (h : slope z w ≠ 0) : Function.Injective (fun t : ℝ ↦ val t z w) := by
  intro s t he
  simp only [val_eq,add_right_inj,mul_left_inj' h] at he
  exact Complex.ofReal_injective ((algebraMap ℂ L).injective he)
theorem nonzero_generic (z w : L) (h : z ≠ 0 ∨ w ≠ 0) : ∀ᶠ t in cofinite, val t z w ≠ 0 := by
  by_cases hs : slope z w = 0
  · have hor : zeroRead z w ≠ 0 := by
      intro he
      have eq := reconstruct z w
      simp only [he,hs,mul_zero,add_zero,sub_zero] at eq
      exact h.elim (fun hh ↦ hh eq.1.symm) (fun hh ↦ hh eq.2.symm)
    exact .of_forall fun t ↦ by simpa only [val_eq,hs,mul_zero,add_zero] using hor
  · apply (Filter.eventually_cofinite.mpr ?_)
    apply Set.Subsingleton.finite
    intro c hc d hd
    exact injective_of_slope_ne z w hs ((not_not.mp hc).trans (not_not.mp hd).symm)
theorem transcendental_generic (z w : L) (h : Transcendental ℂ z ∨ Transcendental ℂ w) :
    ∀ᶠ t in cofinite, Transcendental ℂ (val t z w) := by
  apply Filter.eventually_cofinite.mpr
  apply Set.Subsingleton.finite
  intro s hs t ht
  by_contra hst
  have hs' : IsAlgebraic ℂ (zeroRead z w + algebraMap ℂ L (s:ℂ)*slope z w) := val_eq s z w ▸ not_not.mp hs
  have ht' : IsAlgebraic ℂ (zeroRead z w + algebraMap ℂ L (t:ℂ)*slope z w) := val_eq t z w ▸ not_not.mp ht
  let c := algebraMap ℂ L ((s:ℂ) - (t:ℂ))
  have hn : c ≠ 0 := (map_ne_zero (algebraMap ℂ L)).mpr (sub_ne_zero.mpr (Complex.ofReal_injective.ne hst))
  have e : slope z w = ((zeroRead z w + algebraMap ℂ L (s:ℂ)*slope z w) -
      (zeroRead z w + algebraMap ℂ L (t:ℂ)*slope z w)) * c⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hn]; dsimp [c]; rw [map_sub]; ring
  have hd : IsAlgebraic ℂ (slope z w) := e ▸ (hs'.sub ht').mul (isAlgebraic_algebraMap _).inv
  have hz : IsAlgebraic ℂ (zeroRead z w) := by
    simpa only [add_sub_cancel_right] using hs'.sub ((isAlgebraic_algebraMap (A := L) (s:ℂ)).mul hd)
  have eq := reconstruct z w
  exact h.elim (fun hh ↦ hh (eq.1 ▸ hz.add ((isAlgebraic_algebraMap I).mul hd)))
    (fun hh ↦ hh (eq.2 ▸ hz.sub ((isAlgebraic_algebraMap I).mul hd)))
lemma val_physical (t : ℝ) (z : ℂ) : val t z (star z) = ((z.re + t*z.im : ℝ) : ℂ) := by
  rw [val_eq]
  apply Complex.ext <;> simp [zeroRead,slope,Complex.mul_re,Complex.mul_im]
lemma separates {z w : ℂ} (hw : z ≠ w) : ∀ᶠ t in cofinite, z.re + t*z.im ≠ w.re + t*w.im := by
  filter_upwards [nonzero_generic (z-w) (star (z-w)) (.inl (sub_ne_zero.mpr hw))] with t ht
  intro e
  apply ht
  rw [val_physical]; norm_cast
  rw [Complex.sub_re, Complex.sub_im]; linarith
end
end Erdos104.ScalarAxis
