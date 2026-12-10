import Submission.Proof.JetDeformPlace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Specializing a polynomial identity over even larger fields

The coefficients of a later wall may live in the algebraically closed field
*above* the horizontal curve. Normalize at a dominant valuation subring
(no discrete value group upstairs is assumed). If desired, descend the
resulting equation to the actual physical field, without changing the degree
bound. No map from the larger field to the physical field is used.
-/
namespace Audit104.JetDeform
noncomputable section
open MvPolynomial Audit104.Height Audit104.LayerWall IsLocalRing

variable {Ω τ : Type*} [Field Ω]

/-- Primitive coefficient model over any valuation subring. A coefficient is
exactly `1` before and after reduction. -/
theorem primitive_polynomial (V : ValuationSubring Ω) {p : MvPolynomial τ Ω} (hp : p ≠ 0) :
    ∃ (c : Ω) (q : MvPolynomial τ V), c ≠ 0 ∧ map (SubringClass.subtype V) q = C c * p ∧
      (∃ m, q.coeff m = 1) ∧ q.totalDegree ≤ p.totalDegree := by
  classical
  obtain ⟨m,hm,hmax⟩ := p.support.exists_max_image (fun n ↦ V.valuation (p.coeff n)) (support_nonempty.mpr hp)
  let r := p.coeff m
  have hr : r ≠ 0 := mem_support_iff.mp hm
  have hval (n : τ →₀ ℕ) : V.valuation (p.coeff n) ≤ V.valuation r := by
    by_cases hn : n ∈ p.support
    · exact hmax n hn
    · simp [notMem_support_iff.mp hn]
  let a (n : τ →₀ ℕ) : V := ⟨p.coeff n / r,V.mem_of_valuation_le_one _
    (by rw [map_div₀]; exact div_le_one_of_le₀ (hval n) zero_le)⟩
  let q : MvPolynomial τ V := ∑ n ∈ p.support, monomial n (a n)
  have hc (n) : q.coeff n = a n := by
    by_cases hn : n ∈ p.support
    · simp [q,coeff_sum,coeff_monomial,hn]
    · have hz : a n = 0 := Subtype.ext (by change p.coeff n / r = 0; rw [notMem_support_iff.mp hn,zero_div])
      simp [q,coeff_sum,coeff_monomial,hn,hz]
  refine ⟨r⁻¹,q,inv_ne_zero hr,?_,⟨m,?_⟩,?_⟩
  · ext n; rw [coeff_map,hc,coeff_C_mul]; change p.coeff n / r = _; rw [div_eq_mul_inv,mul_comm]
  · rw [hc]; exact Subtype.ext (div_self hr)
  · exact totalDegree_finsetSum_le fun n hn ↦ (totalDegree_monomial_le ..).trans (le_totalDegree hn)

/-- Specialize *one common equation*, not one new polynomial per row. -/
theorem specialize_over_valuation (V : ValuationSubring Ω) {p : MvPolynomial τ Ω} (hp : p ≠ 0) :
    ∃ q : MvPolynomial τ (ResidueField V), q ≠ 0 ∧ q.totalDegree ≤ p.totalDegree ∧
      ∀ z : τ → V, eval (fun i ↦ (z i : Ω)) p = 0 → eval (fun i ↦ residue V (z i)) q = 0 := by
  obtain ⟨_,g,_,hg,⟨m,hm⟩,hd⟩ := primitive_polynomial V hp
  refine ⟨map (residue V) g,fun h ↦ one_ne_zero (by simpa only [coeff_map,hm,map_one,coeff_zero] using congrArg (coeff m) h),
    (Finset.sup_mono (support_map_subset _ _)).trans hd,?_⟩
  intro z he
  have hz : eval z g = 0 := by
    apply Subtype.ext; change (SubringClass.subtype V) (eval z g) = 0
    rw [map_eval,hg,map_mul,eval_C]; exact mul_eq_zero_of_right _ he
  simpa only [map_eval,map_zero,Function.comp_def] using congrArg (residue V) hz

/-- Descend an equation on old-field tuples by a *linear functional* on
coefficients. No algebraically closed hypothesis, residue retraction, or
finiteness of the point set is needed. -/
theorem descend_polynomial {E B : Type*} [Field E] [Field B] (j : E →+* B)
    {p : MvPolynomial τ B} (hp : p ≠ 0) : ∃ q : MvPolynomial τ E, q ≠ 0 ∧ q.totalDegree ≤ p.totalDegree ∧
      ∀ z : τ → E, eval (j ∘ z) p = 0 → eval z q = 0 := by
  classical
  let : Algebra E B := j.toAlgebra
  obtain ⟨m,hm⟩ := support_nonempty.mpr hp
  obtain ⟨lin,hlin⟩ := Module.Projective.exists_dual_eq_one E (mem_support_iff.mp hm)
  let q : MvPolynomial τ E := ∑ n ∈ p.support, monomial n (lin (p.coeff n))
  have hq : coeff m q = 1 := by simp [q,coeff_sum,coeff_monomial,hm,hlin]
  refine ⟨q,fun he ↦ one_ne_zero (by simpa only [he,coeff_zero] using hq.symm),
    totalDegree_finsetSum_le (fun n hn ↦ (totalDegree_monomial_le ..).trans (le_totalDegree hn)),?_⟩
  intro z he
  have he' := congrArg lin he
  rw [eval_eq,map_sum,map_zero] at he'
  change eval z (∑ n ∈ p.support, monomial n _) = 0
  rw [map_sum]; convert he' using 1
  apply Finset.sum_congr rfl; intro n _
  rw [eval_monomial]; change lin (p.coeff n) * (∏ i ∈ n.support, z i ^ n i) = _
  simp only [Function.comp_apply, ← map_pow, ← map_prod]
  rw [mul_comm (p.coeff n)]; exact (mul_comm ..).trans (lin.map_smul (∏ i ∈ n.support, z i ^ n i) (p.coeff n)).symm

/-- Direct, field-valued client: polynomial over any receiving coefficient
field, slots read at a single downstairs place. The resulting nonzero wall
is over the original physical field, of no greater degree. -/
theorem specialize_physical {E K L : Type*} [Field E] [Field K] [Field L] [Algebra K L]
    (P : Place K L) (j : L →+* Ω) (ι : E →+* K) {p : MvPolynomial τ Ω} (hp : p ≠ 0) :
    ∃ q : MvPolynomial τ E, q ≠ 0 ∧ q.totalDegree ≤ p.totalDegree ∧ ∀ (x : τ → L) (a : τ → E),
      (∀ i, Reads P (x i) (ι (a i))) → eval (j ∘ x) p = 0 → eval a q = 0 := by
  obtain ⟨W⟩ := exists_overPlace P j
  obtain ⟨r,hr,hd,he⟩ := specialize_over_valuation W.ring hp
  obtain ⟨q,hq,hqd,heq⟩ := descend_polynomial (W.includeResidue.comp ι) hr
  refine ⟨q,hq,hqd.trans hd,fun x a h hpx ↦ ?_⟩
  choose z hz hz' using fun i ↦ W.reads (h i)
  apply heq
  convert he z (by simpa only [Function.comp_def,hz] using hpx) using 1
  exact congrArg (fun v ↦ eval v r) (funext fun i ↦ (hz' i).symm)
end
end Audit104.JetDeform
