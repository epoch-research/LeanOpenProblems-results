import Submission.Proof.ChordDivisorDescent
import Submission.Proof.ChordDivisorModels

/-! # The chord splits exactly on a shared translated unit hyperbola

All constants and both coordinates of each center are over `k`. This is an
algebraic classification before imposing a real structure. -/
namespace Audit104.ChordDivisor
noncomputable section
open IntermediateField
variable {k Ω L : Type*} [Field k] [Field Ω] [Field L] [Algebra k Ω] [Algebra k L]
variable {A B : IntermediateField k Ω}

def OnUnit (s r : L) (h l : k) : Prop := (s-algebraMap k L h)*(r-algebraMap k L l) = 1

def SharedUnit (s r : A) (t w : B) : Prop := ∃ h l : k, OnUnit s r h l ∧ OnUnit t w h l

private theorem shift_ne_zero {s : L} (hs : Transcendental k s) (h : k) :
    s-algebraMap k L h ≠ 0 := fun e ↦ hs (sub_eq_zero.mp e ▸ isAlgebraic_algebraMap h)

private theorem affine_fraction (s : L) (a b d : k) :
    (algebraMap k L a*s+algebraMap k L b)/(algebraMap k L 0*s+algebraMap k L d) =
      algebraMap k L (a/d)*s+algebraMap k L (b/d) := by simp [div_eq_mul_inv]; ring

private theorem centered_fraction {s : L} (hs : Transcendental k s) (a b c d : k) (hc : c ≠ 0) :
    (algebraMap k L a*s+algebraMap k L b)/(algebraMap k L c*s+algebraMap k L d) -
      algebraMap k L (a/c) = algebraMap k L ((b*c-a*d)/c^2)/(s-algebraMap k L (-d/c)) := by
  let p := algebraMap k L
  have hcn : p c ≠ 0 := (map_ne_zero p).mpr hc
  have hsn := shift_ne_zero hs (-d/c)
  have den : p c*s+p d = p c*(s-p (-d/c)) := by simp only [map_div₀,map_neg]; field_simp; ring
  change (p a*s+p b)/(p c*s+p d)-p (a/c) = p ((b*c-a*d)/c^2)/(s-p (-d/c))
  have hd : p c*s+p d ≠ 0 := den ▸ mul_ne_zero hcn hsn
  apply (eq_div_iff hsn).mpr
  have he : s-algebraMap k L (-d/c) = (p c*s+p d)/p c :=
    (eq_div_iff hcn).mpr (by rw [den,mul_comm])
  rw [he,sub_mul,div_mul_div_cancel₀ hd]
  simp only [map_div₀,map_pow,map_sub,map_mul]
  field_simp; ring

theorem sharedUnit_of_no_mixed [IsAlgClosed k] [CharZero k] [IsAlgClosed A]
    (ind : Separate A B) {s r : A} {t w : B}
    (hs : Parameter k s) (hr : Parameter k r) (ht : Parameter k t) (hw : Parameter k w)
    (no : ¬ MixedOdd A B (chord s r t w)) : SharedUnit s r t w := by
  have hm : ¬ MixedOdd A B (chord r s w t) := chord_swap s r t w ▸ no
  obtain ⟨a,b,c,d,_,hA,hB⟩ := common_mobius_of_agreement hs hr ht hw
    (agreement_of_no_mixed ind ht no) (agreement_of_no_mixed ind hw hm)
  rcases eq_or_ne c 0 with rfl | hc
  · rw [affine_fraction] at hA hB
    have hm : a/d ≠ 0 := fun e ↦ hr.trans (by simpa [e,hA] using isAlgebraic_algebraMap (A := A) (b/d))
    apply False.elim (no ?_)
    rw [hA,hB]; exact affine_mixed ind hs.trans ht hm (b/d)
  let h := -d/c
  let l := a/c
  let q := (b*c-a*d)/c^2
  have eA : r-algebraMap k A l = algebraMap k A q/(s-algebraMap k A h) := by
    rw [hA]; exact centered_fraction hs.trans _ _ _ _ hc
  have eB : w-algebraMap k B l = algebraMap k B q/(t-algebraMap k B h) := by
    rw [hB]; exact centered_fraction ht.trans _ _ _ _ hc
  have hq : q ≠ 0 := by
    intro e; rw [e,map_zero,zero_div] at eA
    exact hr.trans (sub_eq_zero.mp eA ▸ isAlgebraic_algebraMap l)
  have hunit : q = 1 := by
    by_contra hn
    apply no
    rw [← chord_translate s r t w h l,eA,eB]
    exact reciprocal_mixed ind (trans_sub_const hs.trans h) (ht.change (trans_sub_const ht.trans h)) hq hn
  refine ⟨h,l,?_,?_⟩
  · rw [OnUnit,eA,hunit,map_one]; exact mul_one_div_cancel (shift_ne_zero hs.trans h)
  · rw [OnUnit,eB,hunit,map_one]; exact mul_one_div_cancel (shift_ne_zero ht.trans h)

theorem sharedUnit_of_square [IsAlgClosed k] [CharZero k] [IsAlgClosed A]
    (ind : Separate A B) {s r : A} {t w : B}
    (hs : Parameter k s) (hr : Parameter k r) (ht : Parameter k t) (hw : Parameter k w)
    (sq : IsSquare (chord s r t w)) : SharedUnit s r t w :=
  sharedUnit_of_no_mixed ind hs hr ht hw (fun H ↦ H.not_square sq)

private theorem square_on_unit {F : Type*} [Field F] (i : F) (hi : i^2 = -1)
    {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    let d := (s-t)*(s⁻¹-t⁻¹); IsSquare ((4-d)/d) := by
  dsimp only
  rcases eq_or_ne s t with rfl | h
  · simp
  have hst := sub_ne_zero.mpr h
  have hD : (s-t)*(s⁻¹-t⁻¹) = -(s-t)^2/(s*t) := by field_simp; ring
  rw [hD]; refine ⟨i*((s+t)/(s-t)),?_⟩
  field_simp
  linear_combination -(s+t)^2 * hi

/-- Sharpness, with the square root in the compositum (not just in `Ω`). -/
theorem square_of_sharedUnit [IsAlgClosed k] {s r : A} {t w : B} (h : SharedUnit s r t w) :
    IsSquare (chord s r t w) := by
  obtain ⟨u,v,ha,hb⟩ := h
  rw [OnUnit] at ha hb
  have ea := eq_inv_of_mul_eq_one_right ha
  have eb := eq_inv_of_mul_eq_one_right hb
  rw [← chord_translate s r t w u v,ea,eb,chord,distance,map_inv₀,map_inv₀]
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:k) (n := 2) (by decide)
  apply square_on_unit (algebraMap k ↥(A ⊔ B) i) (by rw [← map_pow,hi,map_neg,map_one])
  · exact (map_ne_zero _).mpr (left_ne_zero_of_mul_eq_one ha)
  · exact (map_ne_zero _).mpr (left_ne_zero_of_mul_eq_one hb)

theorem square_iff_sharedUnit [IsAlgClosed k] [CharZero k] [IsAlgClosed A]
    (ind : Separate A B) {s r : A} {t w : B}
    (hs : Parameter k s) (hr : Parameter k r) (ht : Parameter k t) (hw : Parameter k w) :
    IsSquare (chord s r t w) ↔ SharedUnit s r t w :=
  ⟨sharedUnit_of_square ind hs hr ht hw,square_of_sharedUnit⟩

/-- Strong form: an actual normalized dominating place, including on the
line and nonunit-circle graphs, instead of just abstract nonsquareness. -/
theorem mixedOdd_iff_not_sharedUnit [IsAlgClosed k] [CharZero k] [IsAlgClosed A]
    (ind : Separate A B) {s r : A} {t w : B}
    (hs : Parameter k s) (hr : Parameter k r) (ht : Parameter k t) (hw : Parameter k w) :
    MixedOdd A B (chord s r t w) ↔ ¬ SharedUnit s r t w :=
  ⟨fun h hu ↦ h.not_square (square_of_sharedUnit hu), fun h ↦ not_not.mp fun hn ↦
    h (sharedUnit_of_no_mixed ind hs hr ht hw hn)⟩

end
end Audit104.ChordDivisor
