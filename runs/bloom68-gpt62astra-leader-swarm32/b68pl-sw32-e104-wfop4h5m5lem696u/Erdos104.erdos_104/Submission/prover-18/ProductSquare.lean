import Submission.TaylorTensor

/-!
# A square-root obstruction across independent factors

If the formal split squared chord `d = (z₁-z₂)(w₁-w₂)` has `d(4-d)` square in
the product fraction field, all matched specializations of `z₁,z₂` must also
match `w₁,w₂`.  Taylor-expanding only the second factor has contact order one
in the matched coordinate and order zero in a mismatched coordinate. No
assumptions on smoothness of an affine model at the chosen pair are needed.
-/

open Finset PowerSeries Function
open scoped PowerSeries TensorProduct

namespace Erdos104.ProductSquare

open FormalTaylor

variable {k A B L : Type*} [Field k] [Field A] [Field B] [Field L]
  [Algebra k A] [Algebra k B] [Algebra k L] [CharZero L]

def gap (k : Type*) [Field k] [Algebra k A] [Algebra k B] (z : A) (s : B) : A ⊗[k] B :=
  z ⊗ₜ[k] (1:B) - (1:A) ⊗ₜ[k] s

def chord (k : Type*) [Field k] [Algebra k A] [Algebra k B] (z w : A) (s t : B) : A ⊗[k] B :=
  gap k z s * gap k w t

omit [CharZero L] in
private lemma odd_order {F G U V : L⟦X⟧} (hF : F.order = 1) (hG : G.order = 0)
    (hV : V ≠ 0) (he : U^2 = F*G*V^2) : False := by
  obtain ⟨v,hv⟩ := ENat.ne_top_iff_exists.mp (order_eq_top.not.mpr hV)
  have h := congrArg order he
  simp only [order_pow,order_mul,hF,hG,add_zero,two_nsmul,← hv] at h
  cases hu : U.order using ENat.recTopCoe with
  | top =>
    rw [hu,top_add] at h
    exact ENat.natCast_ne_top (1+(v+v)) (by simpa only [Nat.cast_add,Nat.cast_one] using h.symm)
  | coe u =>
    rw [hu] at h
    have : u+u=1+(v+v) := by exact_mod_cast h
    omega

variable (D : Derivation k B B) (σ : B →ₐ[k] L) (τ : A →ₐ[k] L)

lemma mixed_gap (z : A) (s : B) : mixed D σ τ (gap k z s) = C (τ z) - hom D σ s := by
  simp only [gap,map_sub,mixed_tmul,map_one,mul_one,one_mul]

private lemma order_gap {z : A} {s : B} (hz : τ z = σ s) (hs : D s ≠ 0) :
    (mixed D σ τ (gap k z s)).order = 1 := by
  rw [mixed_gap]
  change _ = ((1:ℕ) : ℕ∞)
  apply order_eq_nat.mpr
  constructor
  · simp [hom_apply,coeff_series,map_eq_zero_iff σ σ.injective,hs]
  · intro i hi
    obtain rfl : i=0 := by omega
    simp [hz]

lemma agree (hD : ExactConstants D) (z w : A) (s t : B) (hz : τ z = σ s) (hs : D s ≠ 0)
    {u v : A ⊗[k] B} (hv : v ≠ 0) (he : u^2 = chord k z w s t * (4-chord k z w s t) * v^2) :
    τ w = σ t := by
  by_contra hwt
  let F := mixed D σ τ
  let d := chord k z w s t
  have zd : (F d).order = 1 := by
    have ng : (F (gap k w t)).order = ((0:ℕ):ℕ∞) := order_eq_nat.mpr (by
      simp [F, mixed_gap, sub_ne_zero.mpr hwt])
    change (F (gap k z s * gap k w t)).order = 1
    rw [map_mul,order_mul,ng, order_gap D σ τ hz hs]
    rfl
  have cz : constantCoeff (F d) = 0 := by simp [F,d,chord,mixed_gap,hz]
  have nz : ((4:L⟦X⟧) - F d).order = ((0:ℕ):ℕ∞) := order_eq_nat.mpr (by
    simp [coeff_zero_eq_constantCoeff,cz]
    change (PowerSeries.constantCoeff (R:=L)) (4:L⟦X⟧) ≠ 0
    rw [map_ofNat]; exact_mod_cast (show (4:ℕ)≠0 by decide))
  apply odd_order zd nz ((map_eq_zero_iff F (mixed_injective D σ τ hD)).not.mpr hv) (U:=F u)
  simpa only [map_pow,map_mul,map_sub,map_ofNat,F,d] using congrArg F he

/-- Fraction-field form; the tensor product may be presented inside any model
of its fraction field. -/
theorem agree_of_square (hD : ExactConstants D) (z w : A) (s t : B) (hz : τ z = σ s) (hs : D s ≠ 0)
    {E : Type*} [Field E] [Algebra (A ⊗[k] B) E] [IsFractionRing (A ⊗[k] B) E]
    (hsq : IsSquare (algebraMap (A ⊗[k] B) E (chord k z w s t * (4-chord k z w s t)))) :
    τ w = σ t := by
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hsq
  obtain ⟨u,v,hv,huv⟩ := IsFractionRing.div_surjective (A ⊗[k] B) r
  have hn : v ≠ 0 := nonZeroDivisors.ne_zero hv
  have hn' : algebraMap (A ⊗[k] B) E v ≠ 0 := (map_eq_zero_iff _ (IsFractionRing.injective ..)).not.mpr hn
  apply agree D σ τ hD z w s t hz hs hn (u:=u)
  apply IsFractionRing.injective (A ⊗[k] B) E
  rw [map_pow,map_mul,hr,← huv,div_pow,map_pow]
  field_simp

end Erdos104.ProductSquare
