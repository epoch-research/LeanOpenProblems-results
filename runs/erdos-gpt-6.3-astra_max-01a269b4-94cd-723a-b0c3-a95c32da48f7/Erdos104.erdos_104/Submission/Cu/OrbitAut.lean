import Submission.Cu.Base

/-! Extension of maps from countable rings and genericity for an incidence. -/
noncomputable section
namespace Erdos104.Cu.Orbit
open Polynomial

variable {K : Type} [Field K] [IsAlgClosed K] [Uncountable K]

open Cardinal in
theorem countablePoly {R : Type} [Semiring R] [Countable R] : Countable R[X] :=
  mk_le_aleph0_iff.mp (Polynomial.cardinalMk_le_max.trans (max_le mk_le_aleph0 le_rfl))

attribute [local instance] countablePoly

open Cardinal in
private theorem extend_aux {R L : Type} [CommRing R] [Nontrivial R] [Countable R]
    [Field L] [IsAlgClosed L] [Uncountable L]
    [Algebra R K] [FaithfulSMul R K] [Algebra R L] [FaithfulSMul R L] (he : #K = #L) :
    ∃ e : K ≃+* L, ∀ r : R, e (algebraMap R K r) = algebraMap R L r := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have hst : #s = #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
        mk_le_aleph0 aleph0_lt_mk,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
        mk_le_aleph0 aleph0_lt_mk]
    exact he
  obtain ⟨e⟩ := Cardinal.eq.mp hst
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let f := (hs.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv R e)).trans ht.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv K L f.toRingEquiv, fun r ↦ ?_⟩
  exact (IsAlgClosure.equivOfEquiv_algebraMap K L f.toRingEquiv (algebraMap R _ r)).trans
    (congrArg (algebraMap _ L) (f.commutes r))

/-- Two embeddings of a countable ring into the ambient field are conjugate. -/
theorem extend {R : Type} [CommRing R] [Countable R] (f g : R →+* K)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ e : K ≃+* K, ∀ r, e (f r) = g r := by
  have := RingHom.domain_nontrivial f
  exact @extend_aux K _ _ _ R K _ _ _ _ _ _ f.toAlgebra
    ((@faithfulSMul_iff_algebraMap_injective R K _ _ f.toAlgebra).mpr hf) g.toAlgebra
    ((@faithfulSMul_iff_algebraMap_injective R K _ _ g.toAlgebra).mpr hg) rfl

/-- Two maps into the ambient field with the same relations are conjugate. -/
theorem extend_ker {R : Type} [CommRing R] [Countable R] (f g : R →+* K)
    (h : ∀ r, f r = 0 ↔ g r = 0) : ∃ e : K ≃+* K, ∀ r, e (f r) = g r := by
  have he : RingHom.ker f = RingHom.ker g := Ideal.ext fun r ↦ h r
  have : Countable (R ⧸ RingHom.ker f) :=
    (Ideal.Quotient.mk_surjective (I := RingHom.ker f)).countable
  let i := Ideal.quotientEquivAlgOfEq R he
  obtain ⟨e, he⟩ := extend f.kerLift (g.kerLift.comp i.toRingHom) f.kerLift_injective
    (g.kerLift_injective.comp i.injective)
  exact ⟨e, fun r ↦ he (Ideal.Quotient.mk _ r)⟩

variable {k : Subfield K} {x y : K}

theorem move [Countable k] (hx : ¬ Alg k x) (hy : ¬ Alg k y) : ∃ σ : Aut k, σ x = y := by
  obtain ⟨e, he⟩ := extend (aeval (R := k) x).toRingHom (aeval (R := k) y).toRingHom
    (transcendental_iff_injective.mp hx) (transcendental_iff_injective.mp hy)
  change ∀ r : k[X], e (aeval x r) = aeval y r at he
  refine ⟨{ toRingEquiv := e, commutes' := fun r ↦ ?_ }, ?_⟩
  · change e (algebraMap k K r) = algebraMap k K r
    simpa only [aeval_C] using he (C r)
  · change e x = y
    simpa only [aeval_X] using he X

section
omit [IsAlgClosed K] [Uncountable K]

theorem mem_k {S : Set K} {z : K} (hz : z ∈ k) : z ∈ Adj k S :=
  Subfield.subset_closure (.inl hz)

theorem mem_s {S : Set K} {z : K} (hz : z ∈ S) : z ∈ Adj k S :=
  Subfield.subset_closure (.inr hz)

open Cardinal in
theorem countableAdj [Countable k] {S : Set K} (hS : S.Countable) : Countable (Adj k S) := by
  have hk : (k : Set K).Countable := Set.countable_coe_iff.mp (by infer_instance)
  exact mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max _).trans
    (max_le (le_aleph0_iff_set_countable.mpr (hk.union hS)) le_rfl))

theorem fix (σ : Aut k) {z : K} (hz : z ∈ k) : σ z = z := σ.commutes ⟨z, hz⟩

theorem restrict {l : Subfield K} (h : k ≤ l) (σ : Aut l) :
    ∃ τ : Aut k, ∀ z, τ z = σ z :=
  ⟨{ toRingEquiv := σ.toRingEquiv, commutes' := fun r ↦ fix σ (h r.2) }, fun _ ↦ rfl⟩

end

variable [CharZero K] {a b p : Pt K}

theorem alg_finite [Countable k] {S : Set K} (hS : S.Finite) (h : ∀ σ : Aut k, σ x ∈ S) :
    Alg k x := by
  by_contra hx
  have hm (n : ℕ) : x + n ∈ S := by
    have hn : ¬ Alg k (x + n) := fun hn ↦ hx ((alg_iff_der _ _).mpr fun D hD ↦ by
      simpa using (alg_iff_der _ _).mp hn D hD)
    obtain ⟨σ, hσ⟩ := move hx hn
    exact hσ ▸ h σ
  exact Set.infinite_univ ((hS.subset (t := (fun n : ℕ ↦ x + n) '' Set.univ)
    (by rintro _ ⟨n, -, rfl⟩; exact hm n)).of_finite_image
      (by intro i _ j _ h; exact Nat.cast_injective (add_left_cancel h)))

omit [IsAlgClosed K] [Uncountable K]

/-- Differentiation over an adjoined set. -/
theorem kills {D : Derivation ℚ K K} {S : Set K} (hk : ∀ z ∈ k, D z = 0)
    (hS : ∀ z ∈ S, D z = 0) : ∀ z ∈ Adj k S, D z = 0 := by
  intro z hz
  induction hz using Subfield.closure_induction with
  | mem z hz => exact hz.elim (hk z) (hS z)
  | one => exact D.map_one_eq_zero
  | add _ _ _ _ h g => rw [map_add, h, g, add_zero]
  | neg _ _ h => rw [map_neg, h, neg_zero]
  | inv _ _ h => rw [D.leibniz_inv, h, smul_zero]
  | mul _ _ _ _ h g => rw [D.leibniz, h, g, smul_zero, smul_zero, add_zero]

theorem diff {D : Derivation ℚ K K} (hk : ∀ z ∈ k, D z = 0)
    (h : Alg (Adj k {x}) y) (hx : D x = 0) : D y = 0 :=
  (alg_iff_der _ _).mp h D (kills hk (by simpa))

omit [CharZero K] in
theorem inc_eq (h : onC a p) : p.2 = a.2 + (p.1 - a.1)⁻¹ := by
  rw [inv_eq_of_mul_eq_one_right h]; ring

private theorem witness {k : Subfield K} {x : K} (hx : ¬ Alg k x) :
    ∃ D : Derivation ℚ K K, (∀ z ∈ k, D z = 0) ∧ D x ≠ 0 := by
  have h := mt (alg_iff_der k x).mpr hx
  push Not at h
  exact h

/-- The two coordinates of a center on the incidence cannot both be algebraic over k. -/
theorem one_generic (hp : plane k p) (hi : onC a p) : ¬ Alg k a.1 ∨ ¬ Alg k a.2 := by
  obtain ⟨D, hk, hD⟩ := witness hp.2
  have h1 : D p.1 = 0 := hk _ (mem_s rfl)
  by_contra! h
  apply hD
  have h' (z) (hz : z ∈ k) := hk z (mem_k hz)
  rw [inc_eq hi, map_add, D.leibniz_inv, map_sub, h1, (alg_iff_der _ _).mp h.1 D h',
    (alg_iff_der _ _).mp h.2 D h', sub_zero, smul_zero, add_zero]

/-- In an incidence, the free coordinate of the vertex remains transcendental over
both coordinates of the center: otherwise the two plane coordinates would be dependent. -/
theorem free (hp : plane k p) (hi : onC a p) (ha : Alg (Adj k {a.1}) a.2) :
    ¬ Alg (Adj k {a.1,a.2}) p.1 := by
  obtain ⟨D, hk, hD⟩ := witness hp.2
  have h1 : D p.1 = 0 := hk _ (mem_s rfl)
  have h' (z) (hz : z ∈ k) := hk z (mem_k hz)
  have hd : D a.1 ≠ 0 := by
    intro hd
    apply hD
    rw [inc_eq hi, map_add, D.leibniz_inv, map_sub, h1, hd, diff h' ha hd, sub_zero,
      smul_zero, add_zero]
  obtain ⟨E, he, hE⟩ := witness hp.1
  let T := D a.1 • E - E a.1 • D
  have ht (z) : T z = D a.1 * E z - E a.1 * D z := rfl
  have tk (z) (hz : z ∈ k) : T z = 0 := by rw [ht, he z hz, h' z hz]; ring
  have tx : T a.1 = 0 := by rw [ht]; ring
  have ty := diff tk ha tx
  intro h
  have eq := (alg_iff_der _ _).mp h T (kills tk (by simp [tx, ty]))
  rw [ht, h1, mul_zero, sub_zero] at eq
  exact mul_ne_zero hd hE eq

end Erdos104.Cu.Orbit
