import Submission.GoodReduction

/-!
# Pulling site frames back along old-to-new linear equivalences

`pulled C A ω e` lives in the old space: its coordinates are the `C`-coordinates
of the **forward** image under `A e ω`. A scalar defect in composition changes
this basis by a homothety, invisible to `Away` even at places dividing the scalar.
No choice of a strict linear cocycle or of a representative at the identity is needed.
-/

namespace E101PulledFrame19

open Module E101ArithmeticCut E101GoodReduction Set MeasureTheory

variable {K ι G Ω V U : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

noncomputable def pulled (C : Basis ι K U) (A : G → Ω → V ≃ₗ[K] U) (ω : Ω) (e : G) :
    Basis ι K V := C.map (A e ω).symm

@[simp] theorem pulled_equivFun [Finite ι] (C : Basis ι K U) (A : G → Ω → V ≃ₗ[K] U)
    (ω : Ω) (e : G) (x : V) : (pulled C A ω e).equivFun x = C.equivFun (A e ω x) := rfl

theorem standard_coords [Finite ι] (A : G → Ω → V ≃ₗ[K] (ι → K)) (ω : Ω) (e : G) (x : V) :
    (pulled (Pi.basisFun K ι) A ω e).equivFun x = A e ω x := by
  rw [pulled_equivFun, Pi.basisFun_equivFun, LinearEquiv.refl_apply]

theorem away_of_comp_smul {P Γ W : Type*} [LinearOrderedCommGroupWithZero Γ]
    [AddCommGroup W] [Module K W] (v : P → Valuation K Γ) (S : Finset P) (C : Basis ι K W)
    {E : U ≃ₗ[K] W} {D : V ≃ₗ[K] U} {F : V ≃ₗ[K] W} {u : Kˣ}
    (h : ∀ x, E (D x) = (u : K) • F x) :
    Away v S (C.map E.symm) ((C.map F.symm).map D) := by
  intro p _
  refine ⟨u, fun x ↦ ?_⟩
  change InLattice (v p) C (E x) ↔ InLattice (v p) C (F (D.symm ((u : K) • x)))
  rw [map_smul, map_smul, ← h (D.symm x), D.apply_symm_apply]

theorem move [Add G] [NumberField K] (C : Basis ι K V) {A : G → Ω → V ≃ₗ[K] V}
    {T : G → Ω → Ω} {g e : G} {ω : Ω}
    (h : ∃ u : Kˣ, ∀ x, A e (T g ω) (A g ω x) = (u : K) • A (e + g) ω x) :
    Away placeVal ∅ (pulled C A (T g ω) e) ((pulled C A ω (e + g)).map (A g ω)) := by
  obtain ⟨u, hu⟩ := h
  exact away_of_comp_smul placeVal ∅ C hu

theorem move_ae [Add G] [NumberField K] [MeasurableSpace Ω] {μ : Measure Ω}
    (C : Basis ι K V) {A : G → Ω → V ≃ₗ[K] V} {T : G → Ω → Ω}
    (h : ∀ g e, ∀ᵐ ω ∂μ, ∃ u : Kˣ, ∀ x, A e (T g ω) (A g ω x) = (u : K) • A (e + g) ω x)
    (g e : G) : ∀ᵐ ω ∂μ,
      Away placeVal ∅ (pulled C A (T g ω) e) ((pulled C A ω (e + g)).map (A g ω)) :=
  (h g e).mono fun _ hu ↦ move C hu

section Measurability

variable [MeasurableSpace Ω]

theorem measurable_of_rep {P : Type*} [MeasurableSpace P] [DiscreteMeasurableSpace P]
    [MeasurableSpace (Basis ι K V)] (C : Basis ι K U) (rep : P → V ≃ₗ[K] U)
    {p : G → Ω → P} {e : G} (hp : Measurable (p e)) :
    Measurable fun ω ↦ pulled C (fun g z ↦ rep (p g z)) ω e :=
  (Measurable.of_discrete (f := fun b : P ↦ C.map (rep b).symm)).comp hp

theorem measurable_of_equiv [MeasurableSpace (V ≃ₗ[K] U)] [DiscreteMeasurableSpace (V ≃ₗ[K] U)]
    [MeasurableSpace (Basis ι K V)] (C : Basis ι K U) {A : G → Ω → V ≃ₗ[K] U} {e : G}
    (hA : Measurable (A e)) : Measurable fun ω ↦ pulled C A ω e :=
  measurable_of_rep C id hA

theorem measurable_equiv_of_coord_fibers {δ : Type*} [Finite δ] [Finite ι] [Countable K]
    [MeasurableSpace (V ≃ₗ[K] U)] (D : Basis δ K V) (C : Basis ι K U) {F : Ω → V ≃ₗ[K] U}
    (h : ∀ i j c, MeasurableSet {ω | C.equivFun (F ω (D j)) i = c}) : Measurable F := by
  let code (a : V ≃ₗ[K] U) (j : δ) := C.equivFun (a (D j))
  have inj : Function.Injective code := fun a b hab ↦
    LinearEquiv.toLinearMap_injective (D.ext fun j ↦ C.equivFun.injective (congrFun hab j))
  let : Countable (V ≃ₗ[K] U) := inj.countable
  apply measurable_to_countable'
  intro a
  rw [show F ⁻¹' {a} = ⋂ j, ⋂ i, {ω | code (F ω) j i = code a j i} from by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun he j i ↦ he ▸ rfl, fun he ↦ inj (funext fun j ↦ funext (he j))⟩]
  exact .iInter fun j ↦ .iInter fun i ↦ h i j _

theorem measurable_of_coords [Finite ι] [NumberField K] [MeasurableSpace K] [MeasurableSingletonClass K]
    [MeasurableSpace (Basis ι K (ι → K))] (C : Basis ι K (ι → K))
    {A : G → Ω → (ι → K) ≃ₗ[K] (ι → K)} {e : G}
    (h : ∀ i j, Measurable fun ω ↦ A e ω (Pi.basisFun K ι j) i) :
    Measurable fun ω ↦ pulled C A ω e := by
  let : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let : MeasurableSpace ((ι → K) ≃ₗ[K] (ι → K)) := ⊤
  apply measurable_of_equiv C
  apply measurable_equiv_of_coord_fibers (Pi.basisFun K ι) (Pi.basisFun K ι)
  intro i j c
  simpa only [Pi.basisFun_equivFun, LinearEquiv.refl_apply] using
    (measurableSet_eq_fun (h i j) (measurable_const (a := c)))

end Measurability
end E101PulledFrame19
