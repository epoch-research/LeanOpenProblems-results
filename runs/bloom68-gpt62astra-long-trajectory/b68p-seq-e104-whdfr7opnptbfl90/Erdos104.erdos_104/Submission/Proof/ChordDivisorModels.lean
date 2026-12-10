import Submission.Proof.ChordDivisorPlace
import Submission.Proof.ChordDivisorFields
import Mathlib.Algebra.QuadraticDiscriminant

/-! # The two normal forms of a Möbius graph

These charts are again embeddings of the *full compositum*. For the reciprocal
model `q` is squared radius, not radius. No positivity or real parametrization
is required to detect its exceptional value. -/
namespace Audit104.ChordDivisor
noncomputable section
open IntermediateField
variable {k Ω L : Type*} [Field k] [Field Ω] [Field L] [Algebra k Ω] [Algebra k L]
variable {A B : IntermediateField k Ω}

theorem trans_sub_const {s : L} (hs : Transcendental k s) (c : k) :
    Transcendental k (s-algebraMap k L c) := by
  intro h; apply hs; simpa using h.add (isAlgebraic_algebraMap c)

theorem trans_add_const {s : L} (hs : Transcendental k s) (c : k) :
    Transcendental k (s+algebraMap k L c) := by simpa using trans_sub_const hs (-c)

theorem trans_mul_const {s : L} (hs : Transcendental k s) {v : k} (hv : v ≠ 0) :
    Transcendental k (algebraMap k L v * s) := by
  intro h; apply hs
  simpa [← mul_assoc,hv] using (isAlgebraic_algebraMap (A := L) v⁻¹).mul h

theorem chord_translate (s r : A) (t w : B) (h l : k) :
    chord (s-algebraMap k A h) (r-algebraMap k A l) (t-algebraMap k B h) (w-algebraMap k B l) =
      chord s r t w := by simp only [chord,distance,map_sub,AlgHom.commutes,sub_sub_sub_cancel_right]

variable [IsAlgClosed k] [CharZero k] [IsAlgClosed A]

/-- On an affine nonconstant graph choose `t=s+v`, `m*v²=4`. -/
theorem affine_mixed (ind : Separate A B) {s : A} {t : B} (hs : Transcendental k s)
    (ht : Parameter k t) {m : k} (hm : m ≠ 0) (n : k) :
    MixedOdd A B (chord s (algebraMap k A m*s+algebraMap k A n)
      t (algebraMap k B m*t+algebraMap k B n)) := by
  have := Algebra.charZero_of_charZero k A
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((4:k)/m) (n := 2) (by decide)
  have hh : m*v^2 = 4 := by rw [hv,mul_div_cancel₀ _ hm]
  have hv0 : v ≠ 0 := fun e ↦ by rw [e] at hh; norm_num at hh
  obtain ⟨b,hb⟩ := exists_sheet ht (trans_add_const hs v)
  obtain ⟨S⟩ := chart A B ht ind (AlgHom.id k A) b
  apply S.mixed_four (z := s+algebraMap k A v) hb.symm
  · simp only [AlgHom.id_apply,map_add,map_mul,b.commutes,hb]
    have he := congrArg (algebraMap k A) hh
    simp only [map_mul,map_pow,map_ofNat] at he
    linear_combination he
  · simp only [AlgHom.id_apply,map_add,map_mul,b.commutes,hb,Derivation.leibniz,
      Derivation.map_algebraMap,S.normalized,smul_eq_mul,mul_one,mul_zero,add_zero]
    have hne : 2 * algebraMap k A m * algebraMap k A v ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero ((map_ne_zero (algebraMap k A)).mpr hm)) ((map_ne_zero (algebraMap k A)).mpr hv0)
    convert hne using 1; ring

theorem affine_nonsquare (ind : Separate A B) {s : A} {t : B} (hs : Transcendental k s)
    (ht : Parameter k t) {m : k} (hm : m ≠ 0) (n : k) :
    ¬ IsSquare (chord s (algebraMap k A m*s+algebraMap k A n)
      t (algebraMap k B m*t+algebraMap k B n)) :=
  (affine_mixed ind hs ht hm n).not_square

omit [IsAlgClosed A] in
/-- A root of the mixed quadratic is never `0` or `1`; it is `-1` only at
squared radius one. In particular the derivative in the ratio direction survives. -/
theorem ratio_root {q : k} (hq : q ≠ 0) (hn : q ≠ 1) :
    ∃ v : k, q*(v-1)^2 + 4*v = 0 ∧ v ≠ 0 ∧ v^2 ≠ 1 := by
  obtain ⟨v,hv⟩ := exists_quadratic_eq_zero (b := 4-2*q) (c := q) hq
    (IsAlgClosed.exists_eq_mul_self _)
  have he : q*(v-1)^2 + 4*v = 0 := by linear_combination hv
  refine ⟨v,he,fun h ↦ hq (by simpa [h] using he),?_⟩
  intro h
  have h' : v^2 = (1:k)^2 := by simpa using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h1 | h1
  · rw [h1] at he; norm_num at he
  · apply hn; rw [h1] at he; linear_combination he / 4

private theorem reciprocal_jets {F : Type*} [Field F] {q v s : F} (hv : v ≠ 0) (hs : s ≠ 0) :
    (s-v*s)*(q/s-q/(v*s)) = -q*(v-1)^2/v ∧
    -(q/s-q/(v*s))- (-(q/(v*s)^2))*(s-v*s) = q*(1-v^2)/(s*v^2) := by
  constructor <;> field_simp <;> ring

/-- The reciprocal model on the original, independently covered fields. -/
theorem reciprocal_mixed (ind : Separate A B) {s : A} {t : B} (hs : Transcendental k s)
    (ht : Parameter k t) {q : k} (hq : q ≠ 0) (hn : q ≠ 1) :
    MixedOdd A B (chord s (algebraMap k A q/s) t (algebraMap k B q/t)) := by
  have := Algebra.charZero_of_charZero k A
  obtain ⟨v,he,hv,hv1⟩ := ratio_root hq hn
  obtain ⟨b,hb⟩ := exists_sheet ht (trans_mul_const hs hv)
  obtain ⟨S⟩ := chart A B ht ind (AlgHom.id k A) b
  have hs0 : s ≠ 0 := fun e ↦ hs (e ▸ isAlgebraic_zero)
  have hv0 : algebraMap k A v ≠ 0 := (map_ne_zero (algebraMap k A)).mpr hv
  have hh := reciprocal_jets (q := algebraMap k A q) hv0 hs0
  apply S.mixed_four (z := algebraMap k A v*s) hb.symm
  · simp only [AlgHom.id_apply,map_div₀,b.commutes,hb,hh.1]
    apply (div_eq_iff hv0).mpr
    have e := congrArg (algebraMap k A) he
    simp only [map_add,map_mul,map_pow,map_sub,map_zero,map_one,map_ofNat] at e
    linear_combination -e
  · have hd : S.deriv (algebraMap k B q/t) = -(algebraMap k B q/t^2) := by
      rw [Derivation.leibniz_div,Derivation.map_algebraMap,S.normalized]
      simp [smul_eq_mul,div_eq_mul_inv,mul_comm]
    simp only [hd,AlgHom.id_apply,map_div₀,map_neg,map_pow,b.commutes,hb,hh.2]
    apply div_ne_zero (mul_ne_zero ((map_ne_zero (algebraMap k A)).mpr hq) ?_) (mul_ne_zero hs0 (pow_ne_zero _ hv0))
    exact sub_ne_zero.mpr fun h ↦ hv1 ((algebraMap k A).injective (by simpa only [map_pow,map_one] using h.symm))

theorem reciprocal_nonsquare (ind : Separate A B) {s : A} {t : B} (hs : Transcendental k s)
    (ht : Parameter k t) {q : k} (hq : q ≠ 0) (hn : q ≠ 1) :
    ¬ IsSquare (chord s (algebraMap k A q/s) t (algebraMap k B q/t)) :=
  (reciprocal_mixed ind hs ht hq hn).not_square

end
end Audit104.ChordDivisor
