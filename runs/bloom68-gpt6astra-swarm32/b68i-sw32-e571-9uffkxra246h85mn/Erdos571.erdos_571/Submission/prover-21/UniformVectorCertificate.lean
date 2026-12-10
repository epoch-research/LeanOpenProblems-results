import Submission.UniformCertificate

/-! Uniform polynomial certificates with finite vector inequalities. -/

namespace Erdos571.UniformCertificate

open Filter MvPolynomial

variable {A σ ρ τ ε ν K k : Type*} [Field K] [Field k]

/-- Abstract germ compactness: a relation whose solutions pass to germs has a uniform
polynomial certificate whenever every generic-coefficient germ fiber is finite. -/
theorem uniform_certificate_of_germ_stable [Finite τ] (φ : k →+* K)
    (R : (σ → K) → (ρ → K) → Set (τ → K))
    (W : (U : Ultrafilter ((σ → K) × (ρ → K))) →
      Set (τ → Germ (U : Filter ((σ → K) × (ρ → K))) K))
    (hstable : ∀ U : Ultrafilter ((σ → K) × (ρ → K)),
      ∀ x : ((σ → K) × (ρ → K)) → τ → K,
        (∀ᶠ z in (U : Filter ((σ → K) × (ρ → K))), x z ∈ R z.1 z.2) →
          tuple (U : Filter ((σ → K) × (ρ → K))) x ∈ W U)
    (hgeneric : ∀ U : Ultrafilter ((σ → K) × (ρ → K)),
      letI : Algebra k (Germ (U : Filter ((σ → K) × (ρ → K))) K) :=
        ((constantHom (K := K) (U : Filter ((σ → K) × (ρ → K)))).comp φ).toAlgebra
      AlgebraicIndependent k
        (tuple (U : Filter ((σ → K) × (ρ → K))) (fun z ↦ z.1)) → (W U).Finite) :
    ∃ P : MvPolynomial σ k, P ≠ 0 ∧ ∃ m : ℕ,
      ∀ c : σ → K, ∀ r : ρ → K, eval₂ φ c P ≠ 0 →
        ¬ Nonempty (Fin m ↪ R c r) := by
  classical
  by_contra h
  push Not at h
  let Param := (σ → K) × (ρ → K)
  let large (z : Param) (m : ℕ) : Prop :=
    Nonempty (Fin m ↪ R z.1 z.2)
  have hlarge_mono {z : Param} {m n : ℕ} (hmn : m ≤ n) (hn : large z n) : large z m := by
    obtain ⟨f⟩ := hn
    exact ⟨(Fin.castLEEmb hmn).trans f⟩
  let Index := {P : MvPolynomial σ k // P ≠ 0} × ℕ
  let basic (i : Index) : Set Param := {z | eval₂ φ z.1 i.1.1 ≠ 0 ∧ large z i.2}
  have hbasic : ∀ i : Index, (basic i).Nonempty := by
    rintro ⟨⟨P, hP⟩, m⟩
    obtain ⟨c, r, hc, hr⟩ := h P hP m
    exact ⟨(c, r), hc, hr⟩
  let B : FilterBasis Param := {
    sets := Set.range basic
    nonempty := ⟨basic (⟨1, one_ne_zero⟩, 0), ⟨_, rfl⟩⟩
    inter_sets := by
      rintro _ _ ⟨⟨P, m⟩, rfl⟩ ⟨⟨Q, n⟩, rfl⟩
      refine ⟨basic (⟨P.1 * Q.1, mul_ne_zero P.2 Q.2⟩, max m n), ⟨_, rfl⟩, ?_⟩
      intro z hz
      have hzP : eval₂ φ z.1 P.1 ≠ 0 := by
        intro hP
        exact hz.1 (by simp [MvPolynomial.eval₂_mul, hP])
      have hzQ : eval₂ φ z.1 Q.1 ≠ 0 := by
        intro hQ
        exact hz.1 (by simp [MvPolynomial.eval₂_mul, hQ])
      exact ⟨⟨hzP, hlarge_mono (le_max_left _ _) hz.2⟩,
        ⟨hzQ, hlarge_mono (le_max_right _ _) hz.2⟩⟩ }
  have : NeBot B.filter := B.hasBasis.neBot_iff.mpr (by
    rintro s ⟨i, rfl⟩
    exact hbasic i)
  let U : Ultrafilter Param := Ultrafilter.of B.filter
  have hmem : ∀ i : Index, ∀ᶠ z in (U : Filter Param),
      eval₂ φ z.1 i.1.1 ≠ 0 ∧ large z i.2 := by
    intro i
    exact Ultrafilter.of_le B.filter (B.mem_filter_of_mem ⟨i, rfl⟩)
  let : Algebra k (Germ (U : Filter Param) K) := ((constantHom (K := K) (U : Filter Param)).comp φ).toAlgebra
  have hindep : AlgebraicIndependent k (tuple (U : Filter Param) (fun z : Param ↦ z.1)) := by
    apply algebraicIndependent_iff.2
    intro p hp
    by_contra hp0
    have havoid : ∀ᶠ z in (U : Filter Param), eval₂ φ z.1 p ≠ 0 :=
      (hmem (⟨p, hp0⟩, 0)).mono fun _ hz ↦ hz.1
    change eval₂ ((constantHom (K := K) (U : Filter Param)).comp φ) (tuple (U : Filter Param) (fun z : Param ↦ z.1)) p = 0 at hp
    rw [eval₂_tuple_comp] at hp
    have hzero := Germ.coe_eq.1 hp
    obtain ⟨z, hnz, hz⟩ := (havoid.and hzero).exists
    exact hnz hz
  have hfinite := hgeneric U hindep
  let Target := W U
  let : Fintype Target := hfinite.fintype
  let m := Fintype.card Target + 1
  let sol (i : Fin m) (z : Param) : τ → K :=
    if hz : large z m then (Classical.choice hz i).1 else 0
  have hsol (i : Fin m) :
      ∀ᶠ z in (U : Filter Param), sol i z ∈ R z.1 z.2 := by
    filter_upwards [hmem (⟨1, one_ne_zero⟩, m)] with z hz
    dsimp only [sol]
    rw [dif_pos hz.2]
    exact (Classical.choice hz.2 i).2
  let f : Fin m → Target := fun i ↦
    ⟨tuple (U : Filter Param) (sol i), hstable U (sol i) (hsol i)⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hcoord : ∀ t, ∀ᶠ z in (U : Filter Param), sol i z t = sol j z t := by
      intro t
      apply Germ.coe_eq.1
      exact congrFun (congrArg Subtype.val hij) t
    have hall : ∀ᶠ z in (U : Filter Param), sol i z = sol j z := by
      filter_upwards [Filter.eventually_all.2 hcoord] with z hz
      exact funext hz
    obtain ⟨z, hz, heq⟩ := ((hmem (⟨1, one_ne_zero⟩, m)).and hall).exists
    dsimp only [sol] at heq
    rw [dif_pos hz.2, dif_pos hz.2] at heq
    exact (Classical.choice hz.2).injective (Subtype.ext heq)
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  dsimp [m] at hcard
  omega

variable {ξ : Type*}

/-- Polynomial fibers with finite disjunctions of nonvanishing conditions. In particular,
vector inequalities expressing injectivity fit this form directly. -/
def vectorFiber {L : Type*} [CommSemiring L] (ι : k →+* L)
    (eqs : ε → MvPolynomial (σ ⊕ (ρ ⊕ τ)) k)
    (neqs : ν → ξ → MvPolynomial (σ ⊕ (ρ ⊕ τ)) k)
    (c : σ → L) (r : ρ → L) : Set (τ → L) :=
  {x | (∀ e, eval₂ ι (combine c r x) (eqs e) = 0) ∧
    ∀ j, ∃ i, eval₂ ι (combine c r x) (neqs j i) ≠ 0}

/-- Finite disjunctions of polynomial inequalities are preserved in an ultraproduct. -/
theorem tuple_mem_vectorFiber [Finite ξ] (φ : k →+* K) (U : Ultrafilter A)
    (eqs : ε → MvPolynomial (σ ⊕ (ρ ⊕ τ)) k)
    (neqs : ν → ξ → MvPolynomial (σ ⊕ (ρ ⊕ τ)) k)
    (c : A → σ → K) (r : A → ρ → K) (x : A → τ → K)
    (hx : ∀ᶠ a in (U : Filter A), x a ∈ vectorFiber φ eqs neqs (c a) (r a)) :
    tuple (K := K) U x ∈ vectorFiber ((constantHom (K := K) U).comp φ) eqs neqs
      (tuple (K := K) U c) (tuple (K := K) U r) := by
  have hc : combine (tuple (K := K) U c) (tuple (K := K) U r) (tuple (K := K) U x) =
      tuple (K := K) U (fun a ↦ combine (c a) (r a) (x a)) := by
    ext i
    rcases i with i | i <;> try rfl
    rcases i with i | i <;> rfl
  constructor
  · intro e
    rw [hc, eval₂_tuple_comp]
    apply Germ.coe_eq.2
    filter_upwards [hx] with a ha
    exact ha.1 e
  · intro j
    have hj : ∀ᶠ a in (U : Filter A), ∃ i,
        eval₂ φ (combine (c a) (r a) (x a)) (neqs j i) ≠ 0 :=
      hx.mono fun _ ha ↦ ha.2 j
    obtain ⟨i, hi⟩ := (Ultrafilter.eventually_exists_iff (f := U)).1 hj
    refine ⟨i, ?_⟩
    rw [hc, eval₂_tuple_comp]
    intro h
    have heq := Germ.coe_eq.1 h
    obtain ⟨a, hna, hea⟩ := (hi.and heq).exists
    exact hna hea

/-- Uniform coefficient certificate for polynomial equations and vector inequalities.
This avoids separate charts for the coordinate witnessing each vector inequality. -/
theorem exists_uniform_vector_certificate [Finite τ] [Finite ξ] (φ : k →+* K)
    (eqs : ε → MvPolynomial (σ ⊕ (ρ ⊕ τ)) k)
    (neqs : ν → ξ → MvPolynomial (σ ⊕ (ρ ⊕ τ)) k)
    (hgeneric : ∀ U : Ultrafilter ((σ → K) × (ρ → K)),
      letI : Algebra k (Germ (U : Filter ((σ → K) × (ρ → K))) K) :=
        ((constantHom (K := K) (U : Filter ((σ → K) × (ρ → K)))).comp φ).toAlgebra
      AlgebraicIndependent k
        (tuple (U : Filter ((σ → K) × (ρ → K))) (fun z ↦ z.1)) →
        (vectorFiber ((constantHom (K := K) (U : Filter ((σ → K) × (ρ → K)))).comp φ)
          eqs neqs (tuple (U : Filter ((σ → K) × (ρ → K))) (fun z ↦ z.1))
          (tuple (U : Filter ((σ → K) × (ρ → K))) (fun z ↦ z.2))).Finite) :
    ∃ P : MvPolynomial σ k, P ≠ 0 ∧ ∃ m : ℕ,
      ∀ c : σ → K, ∀ r : ρ → K, eval₂ φ c P ≠ 0 →
        ¬ Nonempty (Fin m ↪ vectorFiber φ eqs neqs c r) := by
  apply uniform_certificate_of_germ_stable φ (vectorFiber φ eqs neqs)
    (fun U ↦ vectorFiber ((constantHom (K := K) (U : Filter ((σ → K) × (ρ → K)))).comp φ)
      eqs neqs (tuple (U : Filter ((σ → K) × (ρ → K))) Prod.fst)
        (tuple (U : Filter ((σ → K) × (ρ → K))) Prod.snd))
  · intro U x hx
    exact tuple_mem_vectorFiber φ U eqs neqs Prod.fst Prod.snd x hx
  · exact hgeneric

end Erdos571.UniformCertificate
