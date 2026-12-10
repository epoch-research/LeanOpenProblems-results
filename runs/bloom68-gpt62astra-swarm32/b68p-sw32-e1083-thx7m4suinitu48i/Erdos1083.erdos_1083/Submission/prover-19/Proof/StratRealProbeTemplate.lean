import Submission.Proof.ProbeTemplate
import Submission.Proof.TraceCoeffDescent

/-! .                                                 

                                                                                     
                                                                                      
                                                                                      
-/

open MvPolynomial Finset
noncomputable section

namespace Erdos1083.Trace

/-- .                                                                             
                                                                                  -/
theorem exists_nonzero_relation_descent {K L σ : Type*} [Field K] [Field L] [Algebra K L]
    (q : MvPolynomial σ L) (hq : q ≠ 0) :
    ∃ p : MvPolynomial σ K, p ≠ 0 ∧ p.totalDegree ≤ q.totalDegree ∧
      ∀ x : σ → K, eval (algebraMap K L ∘ x) q = 0 → eval x p = 0 := by
  obtain ⟨r, _, b, g, hb, hd, he⟩ := exists_coeff_packets (K := K) q
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ 0 := by
    by_contra! hall
    exact hq (he.trans (by simp [hall]))
  refine ⟨g i, hi, hd i, fun x hx => ?_⟩
  have hall : ∀ t, eval x (g t) = 0 := by
    apply Fintype.linearIndependent_iff.mp hb
    rw [he] at hx
    simpa only [map_sum, map_mul, eval_C, ← MvPolynomial.map_eval, Algebra.smul_def,
      mul_comm] using hx
  exact hall i

end Erdos1083.Trace

namespace Erdos1083.Strat

private lemma comp_specPol {P R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (u : P → R) : φ.comp (specPol u) = specPol (φ ∘ u) := by
  ext i <;> simp [specPol]

/-- .                                                                             
                                                                             -/
theorem template_real_probe_relation {P J : Type*} [Finite P] [Fintype J] {n : ℕ}
    (b : Block (Fin n) (MvPolynomial P ℤ))
    (g : J → MvPolynomial (Fin n) (MvPolynomial P ℤ)) (hn : n < Fintype.card J + b.k) :
    ∃ D, ∀ u : P → ℝ, ∃ p : MvPolynomial J ℝ, p ≠ 0 ∧ p.totalDegree ≤ D ∧
      ∀ x : Fin n → ℝ, (b.mapCoeff (specPol u)).ValidAt (eval x) →
        eval (fun i => eval x (MvPolynomial.map (specPol u) (g i))) p = 0 := by
  obtain ⟨D, hD⟩ := template_probe_relation b g hn
  refine ⟨D, fun u => ?_⟩
  let ι := algebraMap ℝ ℂ
  let w := ι ∘ u
  let K := Subfield.closure (Set.range w)
  have : Countable K := Cardinal.mk_le_aleph0_iff.mp <|
    (Subfield.cardinalMk_closure_le_max (Set.range w)).trans <|
      max_le (Cardinal.mk_le_aleph0_iff.mpr (Set.countable_range w)) le_rfl
  let v (a : P) : K := ⟨w a, Subfield.subset_closure (Set.mem_range_self a)⟩
  have hspec : (algebraMap K ℂ).comp (specPol v) = ι.comp (specPol u) :=
    (comp_specPol _ v).trans (comp_specPol ι u).symm
  have ev (x : Fin n → ℝ) (f : MvPolynomial (Fin n) (MvPolynomial P ℤ)) :
      aeval (ι ∘ x) (MvPolynomial.map (specPol v) f) =
        ι (eval x (MvPolynomial.map (specPol u) f)) := by
    rw [aeval_def, eval₂_map, hspec, eval₂_comp, eval₂_map]
  obtain ⟨q, hq, hd, hz⟩ := hD K v
  obtain ⟨p, hp, hpq, hzero⟩ := Trace.exists_nonzero_relation_descent (K := ℝ) q hq
  refine ⟨p, hp, hpq.trans hd, fun x hx => hzero _ ?_⟩
  have hv : (b.mapCoeff (specPol v)).ValidAt (aeval (ι ∘ x)).toRingHom := by
    constructor
    · intro r
      change aeval (ι ∘ x) (MvPolynomial.map (specPol v) (b.eqn r)) = 0
      rw [ev]
      exact (congrArg ι (hx.1 r)).trans ι.map_zero
    · change aeval (ι ∘ x) (b.mapCoeff (specPol v)).minor ≠ 0
      rw [Block.mapCoeff_minor, ev, ← Block.mapCoeff_minor]
      exact (map_ne_zero ι).mpr hx.2
  change eval (fun i => ι (eval x (MvPolynomial.map (specPol u) (g i)))) q = 0
  simpa only [ev, aeval_eq_eval] using hz (ι ∘ x) hv

end Erdos1083.Strat
end
