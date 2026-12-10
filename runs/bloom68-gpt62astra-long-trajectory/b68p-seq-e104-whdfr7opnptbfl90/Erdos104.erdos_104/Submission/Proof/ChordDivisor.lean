import Submission.Proof.ChordDivisorUnit
import Submission.Proof.ChordDivisorSheets

/-! # The nonsquare chord theorem for the actual two relative closures

The only independence input about the original clocks is transcendence of
`y` over `k(x)`. Coefficients, both plane points and the square root being
tested belong to the indicated fields, not arbitrary lifts in the ambient
algebraic closure. For a real form, the two center coordinates are conjugate. -/
namespace Audit104.ChordDivisor
noncomputable section
open IntermediateField Polynomial
variable {k Ω L : Type*} [Field k] [Field Ω] [Field L] [Algebra k Ω] [Algebra k L]

theorem trans_of_nonconstant [IsAlgClosed k] {z : L} (hz : ∀ c : k, z ≠ algebraMap k L c) :
    Transcendental k z := by
  intro h
  have hb := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k L)
  obtain ⟨c,hc⟩ := mem_bot.mp (hb ▸ mem_algebraicClosure_iff.mpr h)
  exact hz c hc.symm

/-- A generic point on a translated unit graph determines both constants.
Eliminate its second coordinate, then evaluate the resulting *zero polynomial*
at the first center coordinate. -/
theorem center_unique {s r : L} (hs : Transcendental k s) {h l h' l' : k}
    (ha : OnUnit s r h l) (hb : OnUnit s r h' l') : h = h' ∧ l = l' := by
  let p := algebraMap k L
  let P : k[X] := C (l-l')*(X-C h)*(X-C h') + C (h-h')
  have hp : P = 0 := transcendental_iff.mp hs P (by
    simp only [P,map_add,map_mul,aeval_C,map_sub,aeval_X]
    unfold OnUnit at ha hb
    linear_combination (s-p h)*hb - (s-p h')*ha)
  have hh := congrArg (eval h) hp
  have he : h = h' := by simpa [P,sub_eq_zero] using hh
  subst h'
  have hn : s - p h ≠ 0 := left_ne_zero_of_mul_eq_one ha
  have he' := mul_left_cancel₀ hn (ha.trans hb.symm)
  exact ⟨rfl,p.injective (sub_right_injective he')⟩

/-- Algebraic endpoint; no real form is needed for the sharper two-constant
classification. `Ω` can be larger than the algebraic closure of `k(x,y)`. -/
theorem closures_iff [IsAlgClosed k] [IsAlgClosed Ω] [CharZero k] {x y : Ω}
    (hx : Transcendental k x) (hy : Transcendental k⟮x⟯ y)
    {s r : curveField k x} {t w : curveField k y}
    (hs : Transcendental k s) (hr : Transcendental k r) (ht : Transcendental k t)
    (hw : Transcendental k w) : IsSquare (chord s r t w) ↔ SharedUnit s r t w := by
  have := curveField_closed (k := k) x
  have hA := clock_parameter hx
  have hB := clock_parameter (hy.of_tower_top k)
  exact square_iff_sharedUnit (separate_closures hy) (hA.change hs) (hA.change hr) (hB.change ht) (hB.change hw)

/-- On these input fields the nonsquare obstruction is always detected by a
simple order on a normalized place trivial on both relative closures. -/
theorem closures_mixed_iff [IsAlgClosed k] [IsAlgClosed Ω] [CharZero k] {x y : Ω}
    (hx : Transcendental k x) (hy : Transcendental k⟮x⟯ y)
    {s r : curveField k x} {t w : curveField k y}
    (hs : Transcendental k s) (hr : Transcendental k r) (ht : Transcendental k t)
    (hw : Transcendental k w) :
    MixedOdd (curveField k x) (curveField k y) (chord s r t w) ↔ ¬ IsSquare (chord s r t w) := by
  have := curveField_closed (k := k) x
  have hA := clock_parameter hx
  have hB := clock_parameter (hy.of_tower_top k)
  rw [closures_iff hx hy hs hr ht hw]
  exact mixedOdd_iff_not_sharedUnit (separate_closures hy) (hA.change hs) (hA.change hr)
    (hB.change ht) (hB.change hw)

private theorem onUnit_val {A : IntermediateField k Ω} {s r : A} {h l : k} :
    OnUnit (s : Ω) (r : Ω) h l ↔ OnUnit s r h l := by
  change A.val ((s-algebraMap k A h)*(r-algebraMap k A l)) = A.val 1 ↔ _
  exact A.val.injective.eq_iff

/-- Real isotropic coordinates: only the `+` coordinates need to be supplied
as nonconstant. In a conjugation-stable field of constants the center found
by the mixed-divisor proof is itself a real plane center. -/
theorem real_closures_iff [IsAlgClosed k] [IsAlgClosed Ω] [CharZero k] {x y : Ω}
    (hx : Transcendental k x) (hy : Transcendental k⟮x⟯ y)
    (σ : Ω →+* Ω) (hσ : Function.Involutive σ) (τ : k →+* k)
    (hc : ∀ c : k, σ (algebraMap k Ω c) = algebraMap k Ω (τ c))
    {s r : curveField k x} {t w : curveField k y}
    (hr : (r : Ω) = σ s) (hw : (w : Ω) = σ t)
    (hs : ∀ c : k, (s : Ω) ≠ algebraMap k Ω c) (ht : ∀ c : k, (t : Ω) ≠ algebraMap k Ω c) :
    IsSquare (chord s r t w) ↔ ∃ h : k,
      ((s : Ω)-algebraMap k Ω h)*(σ s-σ (algebraMap k Ω h)) = 1 ∧
      ((t : Ω)-algebraMap k Ω h)*(σ t-σ (algebraMap k Ω h)) = 1 := by
  have hn {z : Ω} (hz : ∀ c : k, z ≠ algebraMap k Ω c) : ∀ c : k, σ z ≠ algebraMap k Ω c := by
    intro c h; exact hz (τ c) ((hσ z).symm.trans ((congrArg σ h).trans (hc c)))
  have pull {A : IntermediateField k Ω} {u : A} (hu : Transcendental k (u : Ω)) : Transcendental k u :=
    fun h ↦ hu (h.algHom A.val)
  have hs' := trans_of_nonconstant hs
  rw [closures_iff hx hy (pull hs') (pull (hr ▸ trans_of_nonconstant (hn hs)))
    (pull (trans_of_nonconstant ht)) (pull (hw ▸ trans_of_nonconstant (hn ht)))]
  constructor
  · rintro ⟨h,l,ha,hb⟩
    have ha' := onUnit_val.mpr ha
    have hb' := onUnit_val.mpr hb
    have hconj : OnUnit (s : Ω) (r : Ω) (τ l) (τ h) := by
      have e := congrArg σ ha'
      change σ (((s : Ω)-algebraMap k Ω h)*((r : Ω)-algebraMap k Ω l)) = σ 1 at e
      simpa only [OnUnit,map_mul,map_sub,map_one,hc,hr,hσ (s : Ω),mul_comm] using e
    have he := (center_unique hs' ha' hconj).2
    exact ⟨h,by simpa only [OnUnit,he,hr,hc] using ha',by simpa only [OnUnit,he,hw,hc] using hb'⟩
  · rintro ⟨h,ha,hb⟩
    exact ⟨h,τ h,onUnit_val.mp (by simpa only [OnUnit,hr,hc] using ha),
      onUnit_val.mp (by simpa only [OnUnit,hw,hc] using hb)⟩

end
end Audit104.ChordDivisor
