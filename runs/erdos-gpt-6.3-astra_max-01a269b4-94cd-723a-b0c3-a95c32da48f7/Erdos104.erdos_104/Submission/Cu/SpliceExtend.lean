import Submission.Cu.SpliceDeform

/-! Extending a prescribed pair of embeddings together with a choice of square root. -/

noncomputable section
namespace Erdos104.Cu.Splice

variable {K R : Type} [Field K] [CommRing R]

/-- Evaluation at either square root gives an embedding of the same abstract ring. -/
private theorem quadratic_embedding {d : R} (hd : Nonsquare d) (f : R →+* K)
    (hf : Function.Injective f) {t : K} (ht : t ^ 2 = f d) :
    ∃ φ : QuadraticAlgebra R d 0 →+* K, Function.Injective φ ∧
      ∀ u v : R, φ ⟨u,v⟩ = f u + f v * t := by
  let : Algebra R K := f.toAlgebra
  have h : t * t = d • (1 : K) + (0 : R) • t := by
    rw [zero_smul, add_zero, Algebra.smul_def, mul_one, ← sq]
    exact ht
  let φ := (QuadraticAlgebra.lift (a := d) (b := 0) ⟨t, h⟩).toRingHom
  have he (u v : R) : φ ⟨u, v⟩ = f u + f v * t := by
    change u • (1 : K) + v • t = _
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    rfl
  refine ⟨φ, ?_, he⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨u,v⟩ e
  rw [he] at e
  have hv : v = 0 := by
    by_contra hn
    apply hd u v hn
    apply hf
    rw [map_pow, map_mul, map_pow, eq_neg_of_add_eq_zero_left e, neg_sq, mul_pow, ht]
  rw [hv, map_zero, zero_mul, add_zero] at e
  rw [hv, hf (e.trans (map_zero f).symm)]
  rfl

variable [IsAlgClosed K] [Uncountable K] [Countable R]

open Cardinal in
private theorem match_algebras {L : Type} [Field L] [IsAlgClosed L] [Uncountable L]
    [Nontrivial R] [Algebra R K] [Algebra R L] [FaithfulSMul R K] [FaithfulSMul R L]
    (h : #K = #L) : ∃ e : K ≃+* L, ∀ c : R, e (algebraMap R K c) = algebraMap R L c := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have hst : #s = #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
          mk_le_aleph0 aleph0_lt_mk,
        ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
          mk_le_aleph0 aleph0_lt_mk, h]
  obtain ⟨e⟩ := Cardinal.eq.mp hst
  let φ := (hs.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv R e)).trans ht.1.aevalEquiv
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨IsAlgClosure.equivOfEquiv K L φ.toRingEquiv, fun c ↦ ?_⟩
  exact (IsAlgClosure.equivOfEquiv_algebraMap K L φ.toRingEquiv (algebraMap R _ c)).trans
    (congrArg (algebraMap _ L) (φ.commutes c))

private theorem match_embeddings (f g : R →+* K) (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ e : K ≃+* K, ∀ c, e (f c) = g c := by
  have := RingHom.domain_nontrivial f
  exact @match_algebras K R _ _ _ _ _ K _ _ _ _ f.toAlgebra g.toAlgebra
    ((@faithfulSMul_iff_algebraMap_injective R K _ _ f.toAlgebra).mpr hf)
    ((@faithfulSMul_iff_algebraMap_injective R K _ _ g.toAlgebra).mpr hg) rfl

/-- A nonsquare lets us prescribe the image of a chosen square root without imposing
any compatibility beyond the equations of the two roots. -/
theorem extend_quadratic {k : Subfield K} [Algebra k R] {d : R} (hd : Nonsquare d)
    (f g : R →ₐ[k] K) (hf : Function.Injective f) (hg : Function.Injective g)
    {t s : K} (ht : t ^ 2 = f d) (hs : s ^ 2 = g d) :
    ∃ σ : Aut k, (∀ c : R, σ (f c) = g c) ∧ σ t = s := by
  obtain ⟨F, hi, hF⟩ := quadratic_embedding hd f.toRingHom hf ht
  obtain ⟨G, hj, hG⟩ := quadratic_embedding hd g.toRingHom hg hs
  have : Countable (QuadraticAlgebra R d 0) := (QuadraticAlgebra.equivProd d 0).injective.countable
  obtain ⟨e, he⟩ := match_embeddings F G hi hj
  have hc (c : R) : e (f c) = g c := by
    simpa only [hF, hG, map_zero, zero_mul, add_zero] using! he ⟨c,0⟩
  have hk (r : k) : e (algebraMap k K r) = algebraMap k K r := by
    simpa only [f.commutes, g.commutes] using hc (algebraMap k R r)
  refine ⟨AlgEquiv.ofRingEquiv hk, hc, ?_⟩
  change e t = s
  simpa only [hF, hG, map_zero, map_one, one_mul, zero_add] using he ⟨0,1⟩

end Erdos104.Cu.Splice
