import Submission.ExteriorTag
import Submission.TensorIsDomain
import Submission.ContactCount
namespace Erdos104.ExteriorSpare
noncomputable section
open Polynomial UnaryCurve SupportMonodromy SplitFoldJet
open scoped TensorProduct
variable {k : Type*} [Field k]
theorem product_isDomain [IsAlgClosed k] {f : k[X][X]} (hf : Irreducible f)
    (hd : 0 < f.natDegree) : IsDomain (ProductRing f) := by
  have := genericFact hf hd
  exact ProductExtraction.tensor_isDomain k (A f) (A f)
private theorem X_mul_not_square {K : Type*} [Field K] {B : PowerSeries K}
    (hb : PowerSeries.constantCoeff B ≠ 0) :
    ¬ IsSquare (algebraMap _ (ArcFrac K) (PowerSeries.X * B)) := by
  intro h
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).1 h
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := PowerSeries K) (by decide : 0 < 2) (hx ▸ isIntegral_algebraMap)
  have he : PowerSeries.X * B = y^2 := (IsFractionRing.injective _ (ArcFrac K)) (hx.trans (map_pow _ _ _).symm)
  have h0 := congrArg PowerSeries.constantCoeff he
  have hy : PowerSeries.constantCoeff y = 0 := by simpa using h0.symm
  have h1 := congrArg (PowerSeries.coeff 1) he
  rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_one_pow, hy] at h1
  exact hb (by simpa using h1)
private theorem map_onCurve {R S : Type*} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (i : R →ₐ[k] S) {f : k[X][X]} {z w : R} (h : OnCurve f z w) : OnCurve f (i z) (i w) := by
  let g := (nest k).symm f
  have e : nest k g = f := (nest k).apply_symm_apply _
  unfold OnCurve at h ⊢
  rw [← e,eval_nest] at h ⊢
  rw [← map_val,h,map_zero]
private theorem independent_shift {K : Type*} [Field K] [CharZero K] [Algebra k K]
    {z : K} (hz : Transcendental k z) :
    AlgebraicIndependent k ![PowerSeries.C z,PowerSeries.C z + PowerSeries.X] := by
  let b := PowerSeries.C z + (PowerSeries.X : PowerSeries K)
  have hb : Transcendental K b := transcendental_of_derivation (PowerSeries.derivative K) (by simp [b])
  have hl := (algebraicIndependent_unique_type_iff (ι := Unit) (x := fun _ ↦ z)).2 hz
  have hr := (algebraicIndependent_unique_type_iff (ι := Unit) (x := fun _ ↦ b)).2 hb
  let v : Fin 2 → Unit ⊕ Unit := ![Sum.inr (),Sum.inl ()]
  have hv : Function.Injective v := by intro i j; fin_cases i <;> fin_cases j <;> decide
  convert (hl.sumElim_comp hr).comp v hv using 1
  ext i; fin_cases i <;> rfl
private theorem two_ordinates [CharZero k] {f : k[X][X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    let K := AlgebraicClosure (RatFunc k)
    let z : K := algebraMap (RatFunc k) K RatFunc.X
    ∃ a b : K, a ≠ b ∧ OnCurve f z a ∧ OnCurve f z b ∧ (specialize f z).derivative.eval b ≠ 0 := by
  let K := AlgebraicClosure (RatFunc k)
  let j := IsScalarTower.toAlgHom k (RatFunc k) K
  let z := j RatFunc.X
  let p := genericPoly f
  have hp : p.Separable := (irreducible_genericPoly hf (by omega)).separable
  have hs : p.map (algebraMap (RatFunc k) K) = specialize f z := by
    ext n
    simp only [p,genericPoly,specialize,coeff_map]
    exact ((aeval_algHom_apply j RatFunc.X _).trans (congrArg j (RatFunc.aeval_X_left_eq_algebraMap _))).symm
  have hc := card_rootSet_eq_natDegree (K := K) hp (IsAlgClosed.splits _)
  have hm : p.natDegree = f.natDegree := natDegree_map_eq_of_injective (RatFunc.algebraMap_injective k) f
  have : Nontrivial (p.rootSet K) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,b,hn⟩ := exists_pair_ne (p.rootSet K)
  have root (x : p.rootSet K) : (specialize f z).eval (x : K) = 0 := by
    rw [← hs,eval_map_algebraMap]; exact aeval_eq_zero_of_mem_rootSet x.property
  have on (x : p.rootSet K) : OnCurve f z (x : K) := by
    simpa only [specialize,eval_map,OnCurve] using root x
  refine ⟨a,b,(mt Subtype.ext hn),on a,on b,?_⟩
  have H : (specialize f z).Separable := hs ▸ hp.map
  change (specialize f z).derivative.eval (b : K) ≠ 0
  simpa using
    H.aeval_derivative_ne_zero (show aeval (b : K) (specialize f z) = 0 by simpa using root b)
private theorem lift_ordinate {K : Type*} [Field K] [Algebra k K] {f : k[X][X]} {z b : K}
    (h : OnCurve f z b) (hs : (specialize f z).derivative.eval b ≠ 0) :
    ∃ s : PowerSeries K, OnCurve f (PowerSeries.C z + PowerSeries.X) s ∧ PowerSeries.constantCoeff s = b := by
  let x := PowerSeries.C z + (PowerSeries.X : PowerSeries K)
  let P := f.map (aeval x).toRingHom
  let r : PowerSeries K →ₐ[k] K := { PowerSeries.constantCoeff with commutes' _ := rfl }
  have hx : r x = z := by change PowerSeries.constantCoeff (PowerSeries.C z + PowerSeries.X) = z; simp
  have he : red P = specialize f z := by
    ext n
    simp only [red,P,specialize,coeff_map]
    exact (aeval_algHom_apply r x _).symm.trans (congrArg (fun c : K ↦ aeval c (f.coeff n)) hx)
  obtain ⟨s,hs',h0⟩ := series_hensel P (a := b) (he ▸ (show (specialize f z).IsRoot b by
    rwa [IsRoot.def,specialize,eval_map])) (he ▸ hs)
  exact ⟨s,by simpa only [IsRoot.def,P,eval_map,OnCurve] using hs',h0⟩
theorem discriminant_not_square [CharZero k] [IsAlgClosed k] {f : k[X][X]}
    (hf : Irreducible f) (hd : 2 ≤ f.natDegree) : ¬ IsSquare (discriminant f) := by
  have := genericFact hf (by omega)
  have := product_isDomain hf (by omega)
  let K := AlgebraicClosure (RatFunc k)
  let z := algebraMap (RatFunc k) K RatFunc.X
  have hz : Transcendental k z := (transcendental_algebraMap_iff (algebraMap (RatFunc k) K).injective).2 RatFunc.transcendental_X
  obtain ⟨a,b,hab,ha,hb,hs⟩ := two_ordinates hf hd
  obtain ⟨s,hs',h0⟩ := lift_ordinate hb hs
  let j := IsScalarTower.toAlgHom k (PowerSeries K) (ArcFrac K)
  let x := PowerSeries.C z
  let y := x + PowerSeries.X
  have hi : AlgebraicIndependent k ![j x,j y] := by
    convert (independent_shift hz).map (f := j) (IsFractionRing.injective _ _).injOn using 1
    funext i; fin_cases i <;> rfl
  have hl : OnCurve f (j x) (j (PowerSeries.C a)) :=
    map_onCurve j (map_onCurve (IsScalarTower.toAlgHom k K (PowerSeries K)) ha)
  let l := place f (hi.transcendental 0) hl
  let r := place f (hi.transcendental 1) (map_onCurve j hs')
  have hi' : AlgebraicIndependent k ![l (u f), r (u f)] := by simpa [l,r] using hi
  let g := CurveProduct.lift l r hi'
  let B := s - PowerSeries.C a
  let D := PowerSeries.X * B
  have hlz : g (left f (u f)) = j x := by simp [g,left,l]
  have hrz : g (right f (u f)) = j y := by simp [g,right,r]
  have hlw : g (left f (v f)) = j (PowerSeries.C a) := by simp [g,left,l]
  have hrw : g (right f (v f)) = j s := by simp [g,right,r]
  have hd' : g (distance f) = j D := by simp only [distance,Wgap,map_mul,map_sub,hlz,hrz,hlw,hrw,D,B,y,map_add]; ring
  have he : g (discriminant f) = j (PowerSeries.X * (B*(D-4))) := by
    have e : PowerSeries.X * (B*(D-4)) = D*(D-4) := (mul_assoc ..).symm
    simp only [discriminant,e,map_mul,map_sub,map_ofNat,hd']
  intro h
  have h' := IsSquare.map g h
  rw [he] at h'
  apply X_mul_not_square (B := B*(D-4)) _ h'
  simp [D,B,h0,sub_ne_zero.mpr hab.symm,map_ofNat]
section Sheets
variable {L : Type*} [Field L] [Algebra k L] {f : k[X][X]}
section Ordinary
variable [CharZero k]
variable [Algebra (CenterField k) L]
variable [IsScalarTower k (CenterField k) L]
end Ordinary
end Sheets
end
end Erdos104.ExteriorSpare
