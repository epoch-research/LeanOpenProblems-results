import Submission.TaggedDegree
import Submission.StableCline
import Submission.AsymptoticBezout
open Polynomial Erdos104.UnaryCurve Erdos104.TaggedDegree Erdos104.StableCline
open scoped ComplexConjugate
namespace Erdos104.RealSplit
noncomputable section
abbrev P (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k
abbrev Poly := ℂ[X][X]
abbrev plane := Bivariate.equivMvPolynomial ℂ
def deg (f : Poly) := (plane f).totalDegree
section Linear
open MvPolynomial
private def sub : Fin 2 → P ℂ := ![MvPolynomial.C ((2:ℂ)⁻¹)*(MvPolynomial.X 0+MvPolynomial.X 1), MvPolynomial.C ((2*Complex.I)⁻¹)*(MvPolynomial.X 0-MvPolynomial.X 1)]
def nested (p : P ℝ) : Poly := plane.symm (bind₁ sub (map Complex.ofRealHom p))
private theorem dsub (i : Fin 2) : (sub i).totalDegree ≤ 1 := by
  have H {q : P ℂ} (h : q.totalDegree ≤ 1) (c : ℂ) : (MvPolynomial.C c*q).totalDegree ≤ 1 :=
    (totalDegree_mul ..).trans (by simpa using h)
  have d (i : Fin 2) : (MvPolynomial.X i : P ℂ).totalDegree ≤ 1 := by simp
  fin_cases i
  · exact H ((totalDegree_add ..).trans (max_le (d 0) (d 1))) _
  · exact H ((totalDegree_sub ..).trans (max_le (d 0) (d 1))) _
private theorem deg_linear (q : P ℂ) : (bind₁ sub q).totalDegree ≤ q.totalDegree := by
  classical
  conv_lhs => arg 1; rw [q.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le; intro m hm
  rw [bind₁_monomial]
  calc
    _ ≤ (MvPolynomial.C (σ := Fin 2) (MvPolynomial.coeff m q)).totalDegree + (∏ i ∈ m.support, sub i ^ m i).totalDegree := totalDegree_mul ..
    _ ≤ ∑ i ∈ m.support, (sub i ^ m i).totalDegree := by simpa using totalDegree_finsetProd m.support _
    _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ ↦ (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (dsub i))
    _ ≤ _ := le_totalDegree hm
theorem degree_nested (p : P ℝ) : deg (nested p) ≤ p.totalDegree := by
  rw [deg,nested,AlgEquiv.apply_symm_apply]
  exact (deg_linear _).trans (Finset.sup_mono (MvPolynomial.support_map_subset ..))
theorem eval_nested (p : P ℝ) (z : ℂ) :
    (nested p).eval₂ (Polynomial.aeval z).toRingHom (conj z) = (MvPolynomial.eval ![z.re,z.im] p : ℝ) := by
  rw [← toPlane_eval, nested, AlgEquiv.apply_symm_apply, MvPolynomial.aeval_eq_eval₂Hom, eval₂Hom_bind₁]
  change MvPolynomial.eval _ (map Complex.ofRealHom p) = _
  rw [show ((MvPolynomial.eval ![z.re,z.im] p:ℝ):ℂ) = Complex.ofRealHom (MvPolynomial.eval ![z.re,z.im] p) from rfl, MvPolynomial.map_eval]
  congr 2
  funext i; fin_cases i
  · simp [sub,Complex.add_conj]
  · simp [sub,Complex.sub_conj]; field_simp; simp
theorem nested_ne_zero {p : P ℝ} (hp : p ≠ 0) : nested p ≠ 0 := by
  intro h
  apply hp
  apply MvPolynomial.funext
  intro x
  have H := eval_nested p (⟨x 0,x 1⟩ : ℂ)
  rw [h,Polynomial.eval₂_zero] at H
  have he : ![x 0,x 1] = x := by funext i; fin_cases i <;> rfl
  change (0:ℂ) = ((MvPolynomial.eval ![x 0,x 1] p : ℝ):ℂ) at H
  rw [he] at H
  exact Complex.ofReal_injective (by simpa only [map_zero,Complex.ofReal_zero] using H.symm)
end Linear
private def starEquiv : Poly ≃+* Poly := Bivariate.swap.toRingEquiv.trans (mapEquiv (mapEquiv starRingAut))
theorem irreducible_fstar {f : Poly} (hf : Irreducible f) : Irreducible (fstar f) :=
  (MulEquiv.irreducible_iff starEquiv).mpr hf
private theorem ev_on (f : Poly) (z w : ℂ) : OnCurve f z w ↔ f.evalEval z w = 0 := by
  rw [OnCurve,← eval₂_evalRingHom]; rfl
theorem on_fstar {f : Poly} {z : ℂ} (h : OnCurve f z (conj z)) : OnCurve (fstar f) z (conj z) := by
  rw [ev_on] at h ⊢
  rw [fstar]
  have hs : (Bivariate.swap f).evalEval (conj z) z = f.evalEval z (conj z) := by
    simpa only [coe_aevalAeval_eq_evalEval] using Bivariate.aevalAeval_swap (conj z) z f
  have he := map_mapRingHom_evalEval (starRingEnd ℂ) (Bivariate.swap f) (conj z) z
  rwa [Complex.conj_conj, hs, h, map_zero] at he
theorem fstar_degree (f : Poly) : (fstar f).natDegree = (Bivariate.swap f).natDegree :=
  natDegree_map_eq_of_injective (mapEquiv (starRingAut : ℂ ≃+* ℂ)).injective _
theorem equal_degrees {f : Poly} (hf : Irreducible f) (h : Associated f (fstar f)) :
    (Bivariate.swap f).natDegree = f.natDegree := by
  rw [← fstar_degree]; exact le_antisymm (natDegree_le_of_dvd h.dvd' hf.ne_zero)
    (natDegree_le_of_dvd h.dvd (irreducible_fstar hf).ne_zero)
theorem pos_degree {f : Poly} (hf : Irreducible f) (h : Associated f (fstar f)) : 0 < f.natDegree := by
  by_contra! e
  have he := equal_degrees hf h
  obtain ⟨r,rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero e)
  rw [Bivariate.swap_C,natDegree_map_eq_of_injective C_injective,natDegree_C] at he
  obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp he
  have hc : c ≠ 0 := fun hh ↦ hf.ne_zero (by simp [hh])
  exact hf.not_isUnit (((isUnit_iff_ne_zero.mpr hc).map C).map C)
theorem coeff_degree_le (f : Poly) (i : ℕ) : (f.coeff i).natDegree ≤ (Bivariate.swap f).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro j hj
  have hc (p : Poly) (i j : ℕ) : ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp,hq]
    | monomial n p => rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul,coeff_X_pow,coeff_monomial]; split <;> simp_all [eq_comm]
  rw [← hc f j i,coeff_eq_zero_of_natDegree_lt (p := Bivariate.swap f) hj,coeff_zero]
theorem thin_component {f : Poly} (hf : Irreducible f) (hne : ¬Associated f (fstar f)) {D : ℕ} (hd : deg f ≤ D) :
    ∃ B : Finset ℂ, B.card ≤ 2*D^2 ∧ ∀ z : ℂ, OnCurve f z (conj z) → z ∈ B := by
  have hb := degrees f
  have h1 := (AsymptoticBezout.bidegrees_le_totalDegree f).2
  have hs : (Bivariate.swap (fstar f)).natDegree = f.natDegree := by
    rw [fstar_eq_swap_map,Bivariate.swap_swap_apply]
    exact natDegree_map_eq_of_injective (mapEquiv (starRingAut : ℂ ≃+* ℂ)).injective _
  have h₂ i := (coeff_degree_le (fstar f) i).trans (hs.le.trans (hb.2.trans hd))
  obtain ⟨B,hB,h⟩ := AsymptoticBezout.exists_abscissae_of_bidegrees hf (irreducible_fstar hf) hne (hb.2.trans hd)
    ((fstar_degree f).le.trans (hb.1.trans hd)) (fun i ↦ (h1 i).trans hd) h₂
  exact ⟨B,hB,fun z hz ↦ h z _ hz (on_fstar hz)⟩
end
end Erdos104.RealSplit
