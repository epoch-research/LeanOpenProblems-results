import Submission.JetSeparator

/-! # Interpolation on a plane complete intersection

If two bivariate polynomials have no common irreducible factor, every common
rational point is an isolated component, regardless of its multiplicity. The
bounded separator on this point is therefore available in twice the maximum
total degree. No extension of the ground field is needed.
-/

namespace Erdos1083.PlaneCISelectors
open MvPolynomial
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial (Fin 2) k

private lemma no_three (p q r s : PrimeSpectrum R) (ha : p<q) (hb : q<r) (hc : r<s) : False := by
  let A : LTSeries (PrimeSpectrum R) := RelSeries.singleton _ p
  let B : LTSeries (PrimeSpectrum R) := A.snoc q ha
  have eB : B.last = q := RelSeries.last_snoc A q ha
  let C : LTSeries (PrimeSpectrum R) := B.snoc r (show B.last < r from eB ▸ hb)
  have eC : C.last = r := RelSeries.last_snoc _ _ _
  let D : LTSeries (PrimeSpectrum R) := C.snoc s (show C.last < s from eC ▸ hc)
  have hh := Order.LTSeries.length_le_krullDim D
  change ((3:ℕ) : WithBot ℕ∞) ≤ ringKrullDim R at hh
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field] at hh
  norm_num at hh

/-- Coprime plane equations isolate every rational common point. -/
theorem minimalPrime_of_no_common_factor (f g : R) (hf : f ≠ 0)
    (hc : ∀h : R, Irreducible h → h ∣ f → ¬h ∣ g) {p : Fin 2 → k}
    (hfp : eval p f = 0) (hgp : eval p g = 0) :
    vanishingIdeal k {p} ∈ (Ideal.span ({f,g} : Set R)).minimalPrimes := by
  classical
  let m : Ideal R := vanishingIdeal k {p}
  have hm : m.IsPrime := (inferInstance : (vanishingIdeal k {p}).IsPrime)
  have hI : Ideal.span ({f,g} : Set R) ≤ m := by
    apply Ideal.span_le.mpr
    intro a ha
    rcases ha with rfl | ha
    · exact (mem_vanishingIdeal_singleton_iff _ _).mpr hfp
    · obtain rfl := Set.mem_singleton_iff.mp ha
      exact (mem_vanishingIdeal_singleton_iff _ _).mpr hgp
  refine ⟨⟨hm,hI⟩,?_⟩
  rintro Q ⟨hQ,hIQ⟩ hQm
  by_contra hn
  have hlt : Q < m := lt_of_le_not_ge hQm hn
  obtain ⟨t,hti,hta⟩ := WfDvdMonoid.exists_factors f hf
  have hh' := Q.mem_of_dvd hta.dvd' (hIQ (Ideal.subset_span (by simp : f ∈ ({f,g} : Set R))))
  obtain ⟨h,hmem,hhQ⟩ := (hQ.multiset_prod_mem_iff_exists_mem _).mp hh'
  have hhi := hti h hmem
  have hpr : (Ideal.span {h}).IsPrime := (Ideal.span_singleton_prime hhi.ne_zero).mpr hhi.prime
  have hp0 : (⊥ : Ideal R) < Ideal.span {h} := bot_lt_iff_ne_bot.mpr
    (fun he => hhi.ne_zero (Ideal.span_singleton_eq_bot.mp he))
  have hpQ : Ideal.span {h} < Q := by
    refine lt_of_le_not_ge ((Ideal.span_singleton_le_iff_mem Q).mpr hhQ) (fun he => ?_)
    exact hc h hhi ((Multiset.dvd_prod hmem).trans hta.dvd) (Ideal.mem_span_singleton.mp
      (he (hIQ (Ideal.subset_span (by simp : g ∈ ({f,g}:Set R))))))
  exact no_three ⟨⊥,Ideal.isPrime_bot⟩ ⟨_,hpr⟩ ⟨Q,hQ⟩ ⟨m,hm⟩ hp0 hpQ hlt

/-- A degree-`2D` polynomial singles out any specified point among the rational
common roots of the two coprime plane equations of degree at most `D`. -/
theorem exists_selector (f g : R) (hf : f ≠ 0) (hc : ∀h : R, Irreducible h → h ∣ f → ¬h ∣ g)
    {D : ℕ} (hdf : f.totalDegree ≤ D) (hdg : g.totalDegree ≤ D) {p : Fin 2 → k}
    (hfp : eval p f = 0) (hgp : eval p g = 0) :
    ∃ T : R, T.totalDegree ≤ 2*D ∧ eval p T = 1 ∧
      ∀ q : Fin 2 → k, eval q f = 0 → eval q g = 0 → q ≠ p → eval q T = 0 := by
  classical
  let F : Fin 2 → R := ![f,g]
  have hr : Set.range F = ({f,g} : Set R) := Matrix.range_cons_cons_empty f g ![]
  have hp := minimalPrime_of_no_common_factor f g hf hc hfp hgp
  have hD (i : Fin 2) : (F i).totalDegree ≤ D := by fin_cases i <;> assumption
  obtain ⟨T,hT,h1,h0⟩ := Jets.bounded_separator_of_isolated F D hD (p:=p) (hr.symm ▸ hp)
  refine ⟨T,by simpa using hT,h1,fun q hqf hqg hne => h0 q ?_ hne⟩
  rw [hr,zeroLocus_span]; intro h hh
  rcases hh with rfl | hh
  · exact hqf
  · obtain rfl := Set.mem_singleton_iff.mp hh; exact hqg
end Erdos1083.PlaneCISelectors
