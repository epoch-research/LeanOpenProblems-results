import FormalConjecturesUtil

/-! A germ compactness lemma for uniform bounds on algebraic fibers. -/

namespace Erdos571.UniformCertificate

open Filter MvPolynomial

variable {A σ ρ τ ε ν K k : Type*} [Field K] [Field k]

/-- Constant embedding into the germ field. -/
noncomputable def constantHom (l : Filter A) : K →+* Germ l K :=
  (Germ.coeRingHom l).comp (Pi.constRingHom A K)

/-- Coordinatewise germ of a tuple-valued family. -/
def tuple (l : Filter A) (f : A → σ → K) (i : σ) : Germ l K :=
  Germ.ofFun (fun a ↦ f a i)

/-- Evaluation commutes with passage to germs. -/
theorem eval₂_tuple (l : Filter A) (f : A → σ → K) (p : MvPolynomial σ K) :
    eval₂ (constantHom (K := K) l) (tuple (K := K) l f) p =
      Germ.ofFun (fun a ↦ eval (f a) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      simp only [MvPolynomial.eval₂_C, MvPolynomial.eval_C]
      rfl
  | add p q hp hq =>
      simp only [MvPolynomial.eval₂_add, hp, hq, map_add]
      rfl
  | mul_X p i hp =>
      simp only [MvPolynomial.eval₂_mul, hp, MvPolynomial.eval₂_X, map_mul,
        MvPolynomial.eval_X]
      rfl

/-- Evaluation over a subfield also commutes with passage to germs. -/
theorem eval₂_tuple_comp (φ : k →+* K) (l : Filter A) (f : A → σ → K)
    (p : MvPolynomial σ k) :
    eval₂ ((constantHom (K := K) l).comp φ) (tuple l f) p =
      Germ.ofFun (fun a ↦ eval₂ φ (f a) p) := by
  rw [← MvPolynomial.eval₂_map φ (tuple l f) (constantHom (K := K) l), eval₂_tuple]
  simp only [MvPolynomial.eval₂_eq_eval_map]

/-- Combine coefficient, parameter, and solution tuples. -/
def combine {L : Type*} (c : σ → L) (r : ρ → L) (x : τ → L) : σ ⊕ (ρ ⊕ τ) → L :=
  Sum.elim c (Sum.elim r x)

/-- A polynomial-equation/inequation fiber. -/
def fiber {L : Type*} [CommSemiring L] (ι : k →+* L)
    (eqs : ε → MvPolynomial (σ ⊕ (ρ ⊕ τ)) k)
    (neqs : ν → MvPolynomial (σ ⊕ (ρ ⊕ τ)) k)
    (c : σ → L) (r : ρ → L) : Set (τ → L) :=
  {x | (∀ e, eval₂ ι (combine c r x) (eqs e) = 0) ∧
    ∀ j, eval₂ ι (combine c r x) (neqs j) ≠ 0}

/-- An eventual polynomial fiber relation also holds between generic tuples. -/
theorem tuple_mem_fiber (φ : k →+* K) (U : Ultrafilter A)
    (eqs : ε → MvPolynomial (σ ⊕ (ρ ⊕ τ)) k)
    (neqs : ν → MvPolynomial (σ ⊕ (ρ ⊕ τ)) k)
    (c : A → σ → K) (r : A → ρ → K) (x : A → τ → K)
    (hx : ∀ᶠ a in (U : Filter A), x a ∈ fiber φ eqs neqs (c a) (r a)) :
    tuple (K := K) U x ∈ fiber ((constantHom (K := K) U).comp φ) eqs neqs (tuple (K := K) U c) (tuple (K := K) U r) := by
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
  · intro j h
    rw [hc, eval₂_tuple_comp] at h
    have heq := Germ.coe_eq.1 h
    obtain ⟨a, ha, heqa⟩ := (hx.and heq).exists
    exact ha.2 j heqa

/-- A polynomial coefficient certificate and uniform cardinal bound follow from finiteness
of the fiber at every generic germ point. The conclusion forbids an injective list of `m`
solutions, so it remains meaningful even when the ambient base field is infinite. -/
theorem exists_uniform_certificate [Finite τ] (φ : k →+* K)
    (eqs : ε → MvPolynomial (σ ⊕ (ρ ⊕ τ)) k)
    (neqs : ν → MvPolynomial (σ ⊕ (ρ ⊕ τ)) k)
    (hgeneric : ∀ U : Ultrafilter ((σ → K) × (ρ → K)),
      letI : Algebra k (Germ (U : Filter ((σ → K) × (ρ → K))) K) :=
        ((constantHom (K := K) (U : Filter ((σ → K) × (ρ → K)))).comp φ).toAlgebra
      AlgebraicIndependent k
        (tuple (U : Filter ((σ → K) × (ρ → K))) (fun z ↦ z.1)) →
        (fiber ((constantHom (K := K) (U : Filter ((σ → K) × (ρ → K)))).comp φ) eqs neqs
          (tuple (U : Filter ((σ → K) × (ρ → K))) (fun z ↦ z.1))
          (tuple (U : Filter ((σ → K) × (ρ → K))) (fun z ↦ z.2))).Finite) :
    ∃ P : MvPolynomial σ k, P ≠ 0 ∧ ∃ m : ℕ,
      ∀ c : σ → K, ∀ r : ρ → K, eval₂ φ c P ≠ 0 →
        ¬ Nonempty (Fin m ↪ fiber φ eqs neqs c r) := by
  classical
  by_contra h
  push Not at h
  let Param := (σ → K) × (ρ → K)
  let large (z : Param) (m : ℕ) : Prop :=
    Nonempty (Fin m ↪ fiber φ eqs neqs z.1 z.2)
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
  let Target := fiber ((constantHom (K := K) (U : Filter Param)).comp φ) eqs neqs (tuple (U : Filter Param) (fun z : Param ↦ z.1)) (tuple (U : Filter Param) (fun z : Param ↦ z.2))
  let : Fintype Target := hfinite.fintype
  let m := Fintype.card Target + 1
  let sol (i : Fin m) (z : Param) : τ → K :=
    if hz : large z m then (Classical.choice hz i).1 else 0
  have hsol (i : Fin m) :
      ∀ᶠ z in (U : Filter Param), sol i z ∈ fiber φ eqs neqs z.1 z.2 := by
    filter_upwards [hmem (⟨1, one_ne_zero⟩, m)] with z hz
    dsimp only [sol]
    rw [dif_pos hz.2]
    exact (Classical.choice hz.2 i).2
  let f : Fin m → Target := fun i ↦
    ⟨tuple (U : Filter Param) (sol i), tuple_mem_fiber φ U eqs neqs Prod.fst Prod.snd (sol i) (hsol i)⟩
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

end Erdos571.UniformCertificate
