import Submission.FoldMatcherKernel
noncomputable section
open Polynomial
open scoped PowerSeries
namespace Erdos104.FoldMatcher
theorem first_eval₂ {D R : Type*} [CommRing D] [CommRing R] (f : D →+* R⟦X⟧)
    (hf : ∀ x, PowerSeries.coeff 1 (f x) = 0) (z : R⟦X⟧) (P : D[X]) :
    PowerSeries.coeff 1 (P.eval₂ f z) = PowerSeries.coeff 1 z *
      P.derivative.eval₂ (PowerSeries.constantCoeff.comp f) (PowerSeries.constantCoeff z) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [eval₂_add, map_add, hP, hQ, derivative_add, eval₂_add, mul_add]
  | monomial n x =>
    rw [eval₂_monomial, PowerSeries.coeff_one_mul, hf, zero_mul, zero_add,
      PowerSeries.coeff_one_pow, derivative_monomial, eval₂_monomial, map_mul, map_natCast,
      RingHom.comp_apply]
    ring
private lemma irreducible_relation {D S : Type*} [CommRing D] [WfDvdMonoid D] [CommRing S] [IsDomain S]
    (f : D →+* S) (x : D) (hx : x ≠ 0) (h : f x = 0) : ∃ y : D, Irreducible y ∧ f y = 0 := by
  induction x using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu => exact ((hu.map f).ne_zero h).elim
  | mul a i ha hi ih =>
    rw [map_mul, mul_eq_zero] at h
    exact h.elim (fun h => ⟨i, hi, h⟩) (ih ha)
theorem series_pairIndependent {k R : Type*} [Field k] [CharZero k] [Field R] [Algebra k R]
    {b c : R⟦X⟧} (ht : Transcendental k (PowerSeries.constantCoeff b))
    (hb : PowerSeries.coeff 1 b = 0) (hc : PowerSeries.coeff 1 c ≠ 0) : PairIndependent k b c := by
  let f := eval₂RingHom (algebraMap k R⟦X⟧) b
  let g := (PowerSeries.constantCoeff : R⟦X⟧ →+* R).comp f
  have hg : g = (aeval (R := k) (PowerSeries.constantCoeff b)).toRingHom := by
    ext <;> simp [g, f, PowerSeries.algebraMap_apply]
  have hinj : Function.Injective g := hg ▸ transcendental_iff_injective.mp ht
  have hbase (r : k) : PowerSeries.coeff 1 (algebraMap k R⟦X⟧ r) = 0 := by
    simp [PowerSeries.algebraMap_apply]
  have hstat (r : k[X]) : PowerSeries.coeff 1 (f r) = 0 := by
    rw [show f r = r.eval₂ _ b from rfl, first_eval₂ _ hbase, hb, zero_mul]
  apply (pairIndependent_iff b c).mpr
  change Function.Injective (eval₂RingHom f c)
  apply (injective_iff_map_eq_zero _).mpr
  intro P hz
  by_contra hn
  obtain ⟨Q, hir, hQ⟩ := irreducible_relation (eval₂RingHom f c) P hn hz
  change Q.eval₂ f c = 0 at hQ
  have hres : Q.eval₂ g (PowerSeries.constantCoeff c) = 0 := by
    simpa only [hom_eval₂, map_zero] using congrArg PowerSeries.constantCoeff hQ
  have hder : Q.derivative.eval₂ g (PowerSeries.constantCoeff c) = 0 := by
    have he := first_eval₂ f hstat c Q
    rw [hQ, map_zero, eq_comm, mul_eq_zero] at he
    exact he.resolve_left hc
  have hd := (eval₂_eq_zero_iff_dvd hinj _ hir hres Q.derivative).mp hder
  have hdeg := natDegree_ne_zero_of_root hinj hir.ne_zero hres
  exact (natDegree_derivative_lt hdeg).not_ge (natDegree_le_of_dvd hd (mt derivative_eq_zero.mp hdeg))
theorem pairIndependent_map {k S T : Type*} [CommRing k] [CommRing S] [CommRing T] [Algebra k S]
    [Algebra k T] (f : S →ₐ[k] T) (hf : Function.Injective f) {x y : S}
    (h : PairIndependent k x y) : PairIndependent k (f x) (f y) := by
  apply (pairIndependent_iff _ _).mpr
  have he := comp_eval2 f.toRingHom (algebraMap k S) x y
  have hbase : f.toRingHom.comp (algebraMap k S) = algebraMap k T := f.comp_algebraMap
  rw [hbase] at he
  change Function.Injective (eval2 (algebraMap k T) (f.toRingHom x) (f.toRingHom y))
  rw [← he]
  exact hf.comp ((pairIndependent_iff _ _).mp h)
end Erdos104.FoldMatcher
