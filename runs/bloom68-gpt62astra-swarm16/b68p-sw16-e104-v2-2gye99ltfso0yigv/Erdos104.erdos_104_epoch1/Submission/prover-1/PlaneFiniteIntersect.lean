import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Plane partition: PlaneFiniteIntersect -/
noncomputable section
namespace Erdos104.Polar
open Polynomial
open scoped Polynomial.Bivariate
attribute [local instance low] Classical.propDecidable
variable {k : Type*} [Field k]
private abbrev iter : MvPolynomial (Fin 2) k ≃ₐ[k] k[X][Y] :=
  (Bivariate.equivMvPolynomial k).symm
private abbrev fiber (p : k[X][Y]) (x : k) : k[X] := p.map (evalRingHom x)
private theorem eval_iter (P : MvPolynomial (Fin 2) k) (v : Fin 2 → k) :
    (fiber (iter P) (v 0)).eval (v 1) = MvPolynomial.eval v P := by
  rw [fiber, map_evalRingHom_eval]
  induction P using MvPolynomial.induction_on with
  | C a => simp [iter]
  | add p q hp hq => simp only [map_add, evalEval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, evalEval_mul, map_mul, hp]
    fin_cases i <;> simp [iter, evalEval_C]
private theorem coprime_fraction (p q : k[X][Y]) : IsRelPrime p q →
    IsCoprime (p.map (algebraMap k[X] (RatFunc k))) (q.map (algebraMap k[X] (RatFunc k))) := by
  let F := algebraMap k[X] (RatFunc k)
  change IsRelPrime p q → IsCoprime (p.map F) (q.map F)
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    intro h
    rw [Polynomial.map_zero, isCoprime_zero_left]
    exact (isRelPrime_zero_left.mp h).map (mapRingHom F)
  | unit u hu =>
    intro _
    exact isRelPrime_iff_isCoprime.mp (hu.map (mapRingHom F)).isRelPrime_left
  | mul a i _ hi ih =>
    intro h
    rw [Polynomial.map_mul]
    refine IsCoprime.mul_left ?_ (ih h.of_mul_left_right)
    by_cases hy : i.natDegree = 0
    · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hy
      have hc : c ≠ 0 := fun he => hi.ne_zero (by simp [he])
      have hF : Function.Injective F := IsFractionRing.injective _ _
      rw [Polynomial.map_C]
      exact isRelPrime_iff_isCoprime.mp
        (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff F hF).mpr hc))).isRelPrime_left
    · have hpr := hi.isPrimitive hy
      have hir := (hpr.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).mp hi
      apply (hir.isCoprime_or_dvd (q.map F)).resolve_right
      intro hd
      exact hi.not_isUnit (h.of_mul_left_left.isUnit_of_dvd
        ((hpr.dvd_iff_fraction_map_dvd_fraction_map _).mpr hd))
private theorem resultant_ne {p q : k[X][Y]} (h : IsRelPrime p q) : p.resultant q ≠ 0 := by
  let F := algebraMap k[X] (RatFunc k)
  have hf : Function.Injective F := IsFractionRing.injective _ _
  have hr := resultant_ne_zero _ _ (coprime_fraction p q h)
  intro hz
  apply hr
  change (p.map F).resultant (q.map F) (p.map F).natDegree (q.map F).natDegree = 0
  rw [natDegree_map_eq_of_injective hf, natDegree_map_eq_of_injective hf, resultant_map_map,
    hz, map_zero]
private theorem vertical_dvd {p : k[X][Y]} {x : k} (hp : fiber p x = 0) : C (X - C x) ∣ p := by
  refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => dvd_iff_isRoot.mpr ?_
  simpa only [fiber, coeff_map, coeff_zero, coe_evalRingHom, IsRoot.def] using
    congrArg (fun r : k[X] => r.coeff i) hp
private theorem other_fiber_ne {p q : k[X][Y]} (h : IsRelPrime p q) {x : k}
    (hp : fiber p x = 0) : fiber q x ≠ 0 := fun hq =>
  not_isUnit_X_sub_C x (isUnit_C.mp (h (vertical_dvd hp) (vertical_dvd hq)))
private theorem commonRoot {p q : k[X][Y]} (h : IsRelPrime p q) {x y : k}
    (hp : (fiber p x).IsRoot y) (hq : (fiber q x).IsRoot y) : (p.resultant q).IsRoot x := by
  by_cases hd : p.natDegree ≠ 0 ∨ q.natDegree ≠ 0
  · obtain ⟨u, v, -, -, he⟩ := exists_mul_add_mul_eq_C_resultant p q le_rfl le_rfl hd
    apply_fun (fun r => (fiber r x).eval y) at he
    change (p.map (evalRingHom x)).eval y = 0 at hp
    change (q.map (evalRingHom x)).eval y = 0 at hq
    simpa only [fiber, Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hp, hq,
      zero_mul, add_zero, Polynomial.map_C, eval_C, coe_evalRingHom, IsRoot.def] using he.symm
  · 
    push Not at hd
    obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hd.1
    obtain ⟨b, rfl⟩ := natDegree_eq_zero.mp hd.2
    simp only [fiber, Polynomial.map_C, IsRoot.def, eval_C, coe_evalRingHom] at hp hq
    exact False.elim (other_fiber_ne h (x := x) (by simp [fiber, hp]) (by simp [fiber, hq]))
private def chosenFiber (p q : k[X][Y]) (x : k) : k[X] :=
  if fiber p x = 0 then fiber q x else fiber p x
private def candidates (p q : k[X][Y]) : Finset (Fin 2 → k) :=
  (p.resultant q).roots.toFinset.biUnion fun x =>
    (chosenFiber p q x).roots.toFinset.image fun y => ![x, y]
private theorem common_subset (P Q : MvPolynomial (Fin 2) k) (h : IsRelPrime P Q) :
    {v : Fin 2 → k | MvPolynomial.eval v P = 0 ∧ MvPolynomial.eval v Q = 0} ⊆
      (candidates (iter P) (iter Q) : Set (Fin 2 → k)) := by
  intro v hv
  have hh : IsRelPrime (iter P) (iter Q) := by
    apply IsRelPrime.of_map (Bivariate.equivMvPolynomial k)
    simpa only [iter, AlgEquiv.apply_symm_apply] using h
  have hp := (eval_iter P v).trans hv.1
  have hq := (eval_iter Q v).trans hv.2
  refine Finset.mem_biUnion.mpr ⟨v 0, Multiset.mem_toFinset.mpr
    ((mem_roots (resultant_ne hh)).mpr (commonRoot hh hp hq)), ?_⟩
  refine Finset.mem_image.mpr ⟨v 1, Multiset.mem_toFinset.mpr ?_, ?_⟩
  · unfold chosenFiber
    split
    · rename_i hz
      exact (mem_roots (other_fiber_ne hh hz)).mpr hq
    · rename_i hn
      exact (mem_roots hn).mpr hp
  · funext i; fin_cases i <;> rfl
theorem finite_meet {k : Type*} [Field k] (P Q : MvPolynomial (Fin 2) k) (h : IsRelPrime P Q) :
    {x : Fin 2 → k | MvPolynomial.eval x P = 0 ∧ MvPolynomial.eval x Q = 0}.Finite :=
  (candidates (iter P) (iter Q)).finite_toSet.subset (common_subset P Q h)
open Finset
open scoped BigOperators
end Erdos104.Polar
