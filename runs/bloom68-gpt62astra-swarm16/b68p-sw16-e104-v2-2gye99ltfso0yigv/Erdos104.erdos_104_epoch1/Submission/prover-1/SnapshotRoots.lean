import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuing a simple real root

Only polynomial IVT in the value field is needed. In particular, no completeness,
Archimedean hypothesis, or order-preserving extension of a field embedding is used.
-/

open Set Filter Polynomial
open scoped Topology Polynomial.Bivariate

namespace Erdos104.Snapshot

/-- The strict sign-change version of the polynomial intermediate value property. -/
class PolynomialIVT (U : Type*) [Field U] [LinearOrder U] : Prop where
  exists_root (p : U[X]) {a b : U} (hab : a < b) (hs : p.eval a * p.eval b < 0) :
    ∃ y ∈ Ioo a b, p.eval y = 0

instance : PolynomialIVT ℝ where
  exists_root p _ _ hab hs := by
    rcases mul_neg_iff.mp hs with h | h
    · exact intermediate_value_Ioo' hab.le p.continuous.continuousOn ⟨h.2, h.1⟩
    · exact intermediate_value_Ioo hab.le p.continuous.continuousOn ⟨h.1, h.2⟩

section Roots

variable {U : Type*} [Field U] [LinearOrder U] [IsStrictOrderedRing U]
  [TopologicalSpace U] [OrderTopology U]

/-- A polynomial changes sign arbitrarily close to a simple root in an ordered field.
No IVT assumption is needed for this direction. -/
theorem sign_change_at_simple_root (p : U[X]) {y : U} (hroot : p.eval y = 0)
    (hsimple : p.derivative.eval y ≠ 0) {N : Set U} (hN : N ∈ 𝓝 y) :
    ∃ a b, a < y ∧ y < b ∧ Ioo a b ⊆ N ∧ p.eval a * p.eval b < 0 := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hroot
  have hq : q.eval y ≠ 0 := by simpa [derivative_mul] using hsimple
  have same : ∀ᶠ z in 𝓝 y, 0 < q.eval z * q.eval y :=
    continuousAt_const.eventually_lt (q.continuousAt.mul continuousAt_const) (mul_self_pos.mpr hq)
  obtain ⟨l, r, ⟨hly, hyr⟩, hI⟩ := (same.and hN).exists_Ioo_subset
  obtain ⟨a, hla, hay⟩ := exists_between hly
  obtain ⟨b, hyb, hbr⟩ := exists_between hyr
  have ha := (hI ⟨hla, hay.trans hyr⟩).1
  have hb := (hI ⟨hly.trans hyb, hbr⟩).1
  refine ⟨a, b, hay, hyb, fun z hz ↦ (hI ⟨hla.trans hz.1, hz.2.trans hbr⟩).2, ?_⟩
  have hqab : 0 < q.eval a * q.eval b := by
    rcases mul_pos_iff.mp ha with h | h <;> rcases mul_pos_iff.mp hb with k | k
    · exact mul_pos h.1 k.1
    · exact False.elim (asymm h.2 k.2)
    · exact False.elim (asymm h.2 k.2)
    · exact mul_pos_of_neg_of_neg h.1 k.1
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  rw [mul_mul_mul_comm]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hay) (sub_pos.mpr hyb)) hqab

variable [PolynomialIVT U]

/-- If each fixed-ordinate evaluation is continuous in the parameter at `t`, a simple root
at `t` persists for all nearby parameters. The root can be kept in any prescribed neighborhood. -/
theorem eventually_root_of_simple {V : Type*} [TopologicalSpace V]
    (P : V → U[X]) {t : V} (hc : ∀ z : U, ContinuousAt (fun s ↦ (P s).eval z) t)
    {y : U} (hr : (P t).eval y = 0) (hd : (P t).derivative.eval y ≠ 0)
    {N : Set U} (hN : N ∈ 𝓝 y) : ∀ᶠ s in 𝓝 t, ∃ z ∈ N, (P s).eval z = 0 := by
  obtain ⟨a, b, hay, hyb, hsub, hab⟩ := sign_change_at_simple_root (P t) hr hd hN
  filter_upwards [((hc a).mul (hc b)).eventually_lt continuousAt_const hab] with s hs
  obtain ⟨z, hz, hroot⟩ := PolynomialIVT.exists_root (P s) (hay.trans hyb) hs
  exact ⟨z, hsub hz, hroot⟩

/-- The bivariate polynomial case, in mathlib's `P.evalEval t y` convention (`Y` outermost). -/
theorem eventually_bivariate_root (P : U[X][Y]) {t y : U} (hr : P.evalEval t y = 0)
    (hd : P.derivative.evalEval t y ≠ 0) {N : Set U} (hN : N ∈ 𝓝 y) :
    ∀ᶠ s in 𝓝 t, ∃ z ∈ N, P.evalEval s z = 0 := by
  simpa only [map_evalRingHom_eval] using
    eventually_root_of_simple (fun s ↦ P.map (evalRingHom s))
      (t := t) (fun z ↦ by simpa only [map_evalRingHom_eval] using (P.eval (C z)).continuousAt)
      (y := y) (by simpa only [map_evalRingHom_eval] using hr)
      (by simpa only [derivative_map, map_evalRingHom_eval] using hd) hN

end Roots

/-- Topology-free interval statement for direct application in an ordered ultrapower. -/
theorem bivariate_root_interval {U : Type*} [Field U] [LinearOrder U] [IsStrictOrderedRing U]
    [PolynomialIVT U] (P : U[X][Y]) {t y l r : U} (hr : P.evalEval t y = 0)
    (hd : P.derivative.evalEval t y ≠ 0) (hy : y ∈ Ioo l r) :
    ∃ a b, t ∈ Ioo a b ∧ ∀ s ∈ Ioo a b, ∃ z ∈ Ioo l r, P.evalEval s z = 0 := by
  let := Preorder.topology U
  let : OrderTopology U := ⟨rfl⟩
  exact (eventually_bivariate_root P hr hd (Ioo_mem_nhds hy.1 hy.2)).exists_Ioo_subset

section Rational

variable {k U : Type*} [Field k] [Field U] [Algebra k U]

/-- Coefficientwise rational specialization. It is totalized using field division; when
used analytically at a point we require nonvanishing of the finitely many denominators there. -/
noncomputable def specialize (P : (RatFunc k)[X]) (s : U) : U[X] :=
  P.sum fun n a ↦ C (aeval s a.num / aeval s a.denom) * X ^ n

/-- At a transcendental parameter specialization agrees with the field embedding. -/
noncomputable def ratHom (s : U) (hs : Transcendental k s) : RatFunc k →ₐ[k] U :=
  (IntermediateField.adjoin k {s}).val.comp (RatFunc.algEquivOfTranscendental s hs).toAlgHom

@[simp] theorem ratHom_X (s : U) (hs : Transcendental k s) : ratHom s hs RatFunc.X = s :=
  RatFunc.algEquivOfTranscendental_X s hs

theorem ratHom_apply (s : U) (hs : Transcendental k s) (a : RatFunc k) :
    ratHom s hs a = aeval s a.num / aeval s a.denom :=
  RatFunc.algEquivOfTranscendental_apply s hs a

theorem specialize_eq_map (P : (RatFunc k)[X]) (s : U) (hs : Transcendental k s) :
    specialize P s = P.map (ratHom s hs).toRingHom := by
  conv_rhs => rw [← P.sum_C_mul_X_pow_eq]
  simp [specialize, Polynomial.sum_def, Polynomial.map_sum, ratHom_apply]

variable [LinearOrder U] [IsStrictOrderedRing U] [TopologicalSpace U] [OrderTopology U]

/-- Continuity requires no `k`-topology, since all coefficients enter as constants. -/
theorem continuousAt_specialize_eval (P : (RatFunc k)[X]) {t : U}
    (hd : ∀ n ∈ P.support, aeval t (P.coeff n).denom ≠ 0) (y : U) :
    ContinuousAt (fun s ↦ (specialize P s).eval y) t := by
  simp only [specialize, Polynomial.sum_def, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact tendsto_finsetSum _ fun n hn ↦
    (((P.coeff n).num.continuousAt_aeval.div (P.coeff n).denom.continuousAt_aeval
      (hd n hn)).mul continuousAt_const).tendsto

/-- Rational-presentation version: no common denominator or choice of a reduced model
for the whole equation is needed. In particular this applies at any transcendental `t`. -/
theorem eventually_rational_root [PolynomialIVT U] (P : (RatFunc k)[X]) {t y : U}
    (hD : ∀ n ∈ P.support, aeval t (P.coeff n).denom ≠ 0)
    (hr : (specialize P t).eval y = 0) (hd : (specialize P t).derivative.eval y ≠ 0)
    {N : Set U} (hN : N ∈ 𝓝 y) : ∀ᶠ s in 𝓝 t, ∃ z ∈ N, (specialize P s).eval z = 0 :=
  eventually_root_of_simple (specialize P) (continuousAt_specialize_eval P hD) hr hd hN

end Rational

/-- Interval statement for regular rational presentations at an arbitrary (not necessarily
transcendental) parameter. -/
theorem rational_root_interval {k U : Type*} [Field k] [Field U] [Algebra k U] [LinearOrder U]
    [IsStrictOrderedRing U] [PolynomialIVT U] (P : (RatFunc k)[X]) {t y l r : U}
    (hD : ∀ n ∈ P.support, aeval t (P.coeff n).denom ≠ 0)
    (hr : (specialize P t).eval y = 0) (hd : (specialize P t).derivative.eval y ≠ 0)
    (hy : y ∈ Ioo l r) :
    ∃ a b, t ∈ Ioo a b ∧ ∀ s ∈ Ioo a b,
      (∀ n ∈ P.support, aeval s (P.coeff n).denom ≠ 0) ∧ ∃ z ∈ Ioo l r, (specialize P s).eval z = 0 := by
  let := Preorder.topology U
  let : OrderTopology U := ⟨rfl⟩
  have hreg : ∀ᶠ s in 𝓝 t, ∀ n ∈ P.support, aeval s (P.coeff n).denom ≠ 0 :=
    P.support.eventually_all.mpr fun n hn ↦ (P.coeff n).denom.continuousAt_aeval.eventually_ne (hD n hn)
  exact (hreg.and (eventually_rational_root P hD hr hd (Ioo_mem_nhds hy.1 hy.2))).exists_Ioo_subset

end Erdos104.Snapshot
