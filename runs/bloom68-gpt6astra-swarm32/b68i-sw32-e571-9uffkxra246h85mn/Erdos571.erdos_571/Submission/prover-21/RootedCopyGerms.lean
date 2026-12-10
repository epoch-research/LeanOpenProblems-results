import Submission.UniformVectorCertificate

/-! Rooted polynomial-graph copy fibers commute with field homomorphisms and germs. -/

namespace Erdos571.RootedCopyGerms

open Filter MvPolynomial
open Erdos571.UniformCertificate

variable {M η κ V A K L k : Type*} [Fintype M] [Field K] [Field L] [Field k]

/-- Evaluate a finite monomial expansion from its coefficient vector. -/
def value {K : Type*} [CommSemiring K] (mon : M → (η →₀ ℕ)) (c : M → K) (x : η → K) : K :=
  ∑ m, c m * (mon m).prod (fun i n ↦ x i ^ n)

/-- The corresponding polynomial, without any choice of a basis. -/
noncomputable def polynomial {K : Type*} [CommSemiring K] (mon : M → (η →₀ ℕ)) (c : M → K) : MvPolynomial η K :=
  ∑ m, MvPolynomial.monomial (mon m) (c m)

@[simp] theorem eval_polynomial (mon : M → (η →₀ ℕ)) (c : M → K) (x : η → K) :
    eval x (polynomial mon c) = value mon c x := by
  simp [polynomial, value, MvPolynomial.eval_monomial]

/-- Evaluation of a fixed finite monomial expansion commutes with field embeddings. -/
theorem value_map (φ : K →+* L) (mon : M → (η →₀ ℕ)) (c : M → K) (x : η → K) :
    value mon (φ ∘ c) (φ ∘ x) = φ (value mon c x) := by
  simp [value, Finsupp.prod, map_sum, map_mul, map_prod, map_pow]

/-- Evaluation also commutes with coordinatewise germs of coefficients and points. -/
theorem value_tuple (l : Filter A) (mon : M → (η →₀ ℕ))
    (c : A → M → K) (x : A → η → K) :
    value mon (tuple l c) (tuple l x) = Germ.ofFun (fun a ↦ value mon (c a) (x a)) := by
  classical
  change _ = (Germ.coeRingHom l) (fun a ↦ value mon (c a) (x a))
  have hfun : (fun a ↦ value mon (c a) (x a)) =
      ∑ m, (fun a ↦ c a m) * ∏ i ∈ (mon m).support, (fun a ↦ x a i) ^ (mon m i) := by
    ext a
    simp [value, Finsupp.prod]
  rw [hfun, map_sum]
  unfold value
  apply Finset.sum_congr rfl
  intro m _
  rw [map_mul, map_prod]
  congr 1

abbrev RootCoord (R : Set V) (η : Type*) := R × η
abbrev FreeCoord (R : Set V) (η : Type*) := {v : V // v ∉ R} × η

/-- Reassemble the point vectors from fixed roots and variable nonroots. -/
noncomputable def coordinates (R : Set V) (r : RootCoord R η → K)
    (x : FreeCoord R η → K) (v : V) (i : η) : K := by
  classical
  exact if hv : v ∈ R then r (⟨v, hv⟩, i) else x (⟨v, hv⟩, i)

@[simp] theorem coordinates_map (φ : K →+* L) (R : Set V)
    (r : RootCoord R η → K) (x : FreeCoord R η → K) (v : V) (i : η) :
    coordinates R (φ ∘ r) (φ ∘ x) v i = φ (coordinates R r x v i) := by
  classical
  by_cases hv : v ∈ R <;> simp [coordinates, hv]

omit [Field K] in
@[simp] theorem coordinates_tuple (l : Filter A) (R : Set V)
    (r : A → RootCoord R η → K) (x : A → FreeCoord R η → K) (v : V) (i : η) :
    coordinates R (tuple l r) (tuple l x) v i =
      Germ.ofFun (fun a ↦ coordinates R (r a) (x a) v i) := by
  classical
  by_cases hv : v ∈ R <;> simp [coordinates, hv, tuple]

/-- List edge coordinates in left-to-right order, according to a Boolean coloring. -/
def edgePoint (side : V → Bool) (x : V → η → K) (u v : V) : (η ⊕ η) → K :=
  if side u then Sum.elim (x v) (x u) else Sum.elim (x u) (x v)

@[simp] theorem edgePoint_map (φ : K →+* L) (side : V → Bool)
    (x : V → η → K) (u v : V) :
    edgePoint side (fun w ↦ φ ∘ x w) u v = φ ∘ edgePoint side x u v := by
  ext i
  cases h : side u <;> cases i <;> simp [edgePoint, h]

/-- An oriented rooted-copy fiber in the graph cut out by the coefficient polynomials. -/
def colorFiber (G : SimpleGraph V) (R : Set V)
    (mon : M → ((η ⊕ η) →₀ ℕ)) (side : V → Bool)
    (c : κ × M → K) (r : RootCoord R η → K) : Set (FreeCoord R η → K) :=
  {x | (∀ u v, G.Adj u v → side u ≠ side v) ∧
    (∀ u v, side u = side v → coordinates R r x u = coordinates R r x v → u = v) ∧
    ∀ u v, G.Adj u v → ∀ j : κ,
      value mon (fun m ↦ c (j, m)) (edgePoint side (coordinates R r x) u v) = 0}

/-- All finitely many Boolean orientations are included in the same fiber. -/
def copyFiber (G : SimpleGraph V) (R : Set V)
    (mon : M → ((η ⊕ η) →₀ ℕ)) (c : κ × M → K) (r : RootCoord R η → K) :
    Set (FreeCoord R η → K) :=
  {x | ∃ side : V → Bool, x ∈ colorFiber G R mon side c r}

/-- Field embeddings preserve rooted-copy fibers, including point-vector injectivity. -/
theorem mem_colorFiber_map (φ : K →+* L) (G : SimpleGraph V) (R : Set V)
    (mon : M → ((η ⊕ η) →₀ ℕ)) (side : V → Bool)
    {c : κ × M → K} {r : RootCoord R η → K} {x : FreeCoord R η → K}
    (hx : x ∈ colorFiber G R mon side c r) :
    φ ∘ x ∈ colorFiber G R mon side (φ ∘ c) (φ ∘ r) := by
  refine ⟨hx.1, ?_, ?_⟩
  · intro u v huv heq
    apply hx.2.1 u v huv
    ext i
    apply φ.injective
    simpa using congrFun heq i
  · intro u v huv j
    have hc : coordinates R (φ ∘ r) (φ ∘ x) =
        fun w ↦ φ ∘ coordinates R r x w := by
      ext w i
      exact coordinates_map φ R r x w i
    rw [hc, edgePoint_map]
    change value mon (φ ∘ (fun m ↦ c (j, m))) (φ ∘ _) = 0
    rw [value_map, hx.2.2 u v huv j, map_zero]

theorem mem_copyFiber_map (φ : K →+* L) (G : SimpleGraph V) (R : Set V)
    (mon : M → ((η ⊕ η) →₀ ℕ))
    {c : κ × M → K} {r : RootCoord R η → K} {x : FreeCoord R η → K}
    (hx : x ∈ copyFiber G R mon c r) :
    φ ∘ x ∈ copyFiber G R mon (φ ∘ c) (φ ∘ r) := by
  obtain ⟨side, hside⟩ := hx
  exact ⟨side, mem_colorFiber_map φ G R mon side hside⟩

/-- Mapping a fiber to a field extension is itself injective. -/
def fiberMap (φ : K →+* L) (G : SimpleGraph V) (R : Set V)
    (mon : M → ((η ⊕ η) →₀ ℕ)) (c : κ × M → K) (r : RootCoord R η → K) :
    copyFiber G R mon c r ↪ copyFiber G R mon (φ ∘ c) (φ ∘ r) where
  toFun x := ⟨φ ∘ x.1, mem_copyFiber_map φ G R mon x.2⟩
  inj' x y h := by
    apply Subtype.ext
    ext i
    apply φ.injective
    exact congrFun (congrArg Subtype.val h) i

/-- An eventually realized rooted copy with fixed coloring passes to the germ field. -/
theorem tuple_mem_colorFiber [Finite η] (U : Ultrafilter A) (G : SimpleGraph V) (R : Set V)
    (mon : M → ((η ⊕ η) →₀ ℕ)) (side : V → Bool)
    (c : A → κ × M → K) (r : A → RootCoord R η → K) (x : A → FreeCoord R η → K)
    (hx : ∀ᶠ a in (U : Filter A), x a ∈ colorFiber G R mon side (c a) (r a)) :
    tuple U x ∈ colorFiber G R mon side (tuple U c) (tuple U r) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hx.exists
    exact ha.1
  · intro u v huv heq
    have hcoord : ∀ i, ∀ᶠ a in (U : Filter A),
        coordinates R (r a) (x a) u i = coordinates R (r a) (x a) v i := by
      intro i
      apply Germ.coe_eq.1
      simpa using congrFun heq i
    have hall : ∀ᶠ a in (U : Filter A),
        coordinates R (r a) (x a) u = coordinates R (r a) (x a) v := by
      filter_upwards [Filter.eventually_all.2 hcoord] with a ha
      exact funext ha
    obtain ⟨a, ha, heqa⟩ := (hx.and hall).exists
    exact ha.2.1 u v huv heqa
  · intro u v huv j
    have he : edgePoint side (coordinates R (tuple U r) (tuple U x)) u v =
        tuple U (fun a ↦ edgePoint side (coordinates R (r a) (x a)) u v) := by
      ext i
      cases h : side u <;> cases i <;> simp [edgePoint, h, tuple]
    rw [he]
    change value mon (tuple (U : Filter A) (fun a m ↦ c a (j, m)))
      (tuple U (fun a ↦ edgePoint side (coordinates R (r a) (x a)) u v)) = 0
    rw [value_tuple]
    apply Germ.coe_eq.2
    exact hx.mono fun _ ha ↦ ha.2.2 u v huv j

/-- Finitely many Boolean colorings can be selected uniformly on an ultrafilter. -/
theorem tuple_mem_copyFiber [Finite V] [Finite η] (U : Ultrafilter A)
    (G : SimpleGraph V) (R : Set V) (mon : M → ((η ⊕ η) →₀ ℕ))
    (c : A → κ × M → K) (r : A → RootCoord R η → K) (x : A → FreeCoord R η → K)
    (hx : ∀ᶠ a in (U : Filter A), x a ∈ copyFiber G R mon (c a) (r a)) :
    tuple U x ∈ copyFiber G R mon (tuple U c) (tuple U r) := by
  obtain ⟨side, hs⟩ := (Ultrafilter.eventually_exists_iff (f := U)).1 hx
  exact ⟨side, tuple_mem_colorFiber U G R mon side c r x hs⟩


/-- Uniform polynomial certificate for all orientations of rooted injective copies.
The only substantive input is generic-fiber finiteness. -/
theorem exists_rooted_copy_certificate [Finite V] [Finite η] (φ : k →+* K)
    (G : SimpleGraph V) (R : Set V) (mon : M → ((η ⊕ η) →₀ ℕ))
    (hgeneric : ∀ U : Ultrafilter (((κ × M) → K) × (RootCoord R η → K)),
      letI : Algebra k (Germ (U : Filter (((κ × M) → K) × (RootCoord R η → K))) K) :=
        ((constantHom (K := K)
          (U : Filter (((κ × M) → K) × (RootCoord R η → K)))).comp φ).toAlgebra
      AlgebraicIndependent k
        (tuple (U : Filter (((κ × M) → K) × (RootCoord R η → K))) (fun z ↦ z.1)) →
        (copyFiber G R mon
          (tuple (U : Filter (((κ × M) → K) × (RootCoord R η → K))) (fun z ↦ z.1))
          (tuple (U : Filter (((κ × M) → K) × (RootCoord R η → K))) (fun z ↦ z.2))).Finite) :
    ∃ P : MvPolynomial (κ × M) k, P ≠ 0 ∧ ∃ m : ℕ,
      ∀ c : κ × M → K, ∀ r : RootCoord R η → K, eval₂ φ c P ≠ 0 →
        ¬ Nonempty (Fin m ↪ copyFiber G R mon c r) := by
  apply uniform_certificate_of_germ_stable φ (copyFiber G R mon)
    (fun U ↦ copyFiber G R mon
      (tuple (U : Filter (((κ × M) → K) × (RootCoord R η → K))) Prod.fst)
      (tuple (U : Filter (((κ × M) → K) × (RootCoord R η → K))) Prod.snd))
  · intro U x hx
    exact tuple_mem_copyFiber U G R mon Prod.fst Prod.snd x hx
  · exact hgeneric

/-- A coefficient certificate over one field also bounds fibers in every embedded subfield. -/
theorem no_embedding_of_extension_certificate (φ : K →+* L)
    (G : SimpleGraph V) (R : Set V) (mon : M → ((η ⊕ η) →₀ ℕ))
    (c : κ × M → K) (r : RootCoord R η → K) (m : ℕ)
    (h : ¬ Nonempty (Fin m ↪ copyFiber G R mon (φ ∘ c) (φ ∘ r))) :
    ¬ Nonempty (Fin m ↪ copyFiber G R mon c r) := by
  rintro ⟨f⟩
  exact h ⟨f.trans (fiberMap φ G R mon c r)⟩

end Erdos571.RootedCopyGerms
