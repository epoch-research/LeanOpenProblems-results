import Submission.ESRealization104
import Submission.ScalarProjection8

/-!
# Varying primary-support equations on a projecting sampler

For a stage ultrafilter `U`, `limitPoly U D P` of `Erdos104.ESCapture` assembles
one polynomial over the stage field from the coefficients of the *varying* `P i`.
`sampledEquation` evaluates that same polynomial at any pair of marked coordinates
on any ultrafilter `V` projecting to `U`. The map of coefficient fields must be
pullback on representatives; install `pullAlg π hπ` for the canonical choice.

No density, rank, or circle-intersection theorem is used here. In particular the
polynomial is chosen before the sampler, not separately at each sampled pair.
-/

set_option autoImplicit false
noncomputable section

namespace Erdos104.SamplerPolynomial8

open Filter MvPolynomial Erdos104.ESCapture
open scoped IntermediateField

variable {I J : Type*} {U : Ultrafilter I} {V : Ultrafilter J}

/-- Use, for instance, `project := H.project` from a sampler on `I × W`. -/
theorem tendsto_of_project {π : J → I} (project : V.map π = U) : Tendsto π V U :=
  (congrArg Ultrafilter.toFilter project).le

section Lift

variable {C : Type*} [Field C]

/-- Compatibility for an already installed stage-to-witness algebra. This is a condition only
on representatives, so it also works for an embedding supplied by another sampler API. -/
def Compatible (C : Type*) [Field C] (U : Ultrafilter I) (V : Ultrafilter J) (π : J → I)
    [Algebra (FieldAt U C) (FieldAt V C)] : Prop :=
  ∀ f : I → C, algebraMap (FieldAt U C) (FieldAt V C) (ofArray U f) = ofArray V (f ∘ π)

theorem compatible_pullAlg {π : J → I} (hπ : Tendsto π V U) :
    letI := pullAlg (α := C) π hπ
    Compatible C U V π := fun _ ↦ rfl

theorem Compatible.eq_pullAlg {π : J → I} [A : Algebra (FieldAt U C) (FieldAt V C)]
    (h : Compatible C U V π) (hπ : Tendsto π V U) : A = pullAlg (α := C) π hπ :=
  Algebra.algebra_ext _ _ fun a ↦ Germ.inductionOn a fun f ↦ h f

/-- The coefficient identification holds at *every* monomial under an eventual degree bound,
including the ones outside the support box. -/
theorem coeff_limitPoly_of_eventually_le {σ : Type*} [Finite σ] {D : ℕ}
    {P : I → MvPolynomial σ C} (hD : ∀ᶠ i in U, (P i).totalDegree ≤ D) (m : σ →₀ ℕ) :
    coeff m (limitPoly U D P) = ofArray U (fun i ↦ coeff m (P i)) := by
  by_cases hm : m.degree ≤ D
  · exact coeff_limitPoly U D P m hm
  · rw [limitPoly, coeff_map, coeff_bundle, if_neg hm]
    exact Germ.coe_eq.mpr <| hD.mono fun _ hi ↦
      (notMem_support_iff.mp fun hmem ↦ hm ((le_totalDegree hmem).trans hi)).symm

/-- Nonvanishing is already decided on the stage ultrafilter. It needs neither a witness
nor a single coefficient nonzero on *all* rows. -/
theorem limitPoly_ne_zero_iff {σ : Type*} [Finite σ] {D : ℕ} {P : I → MvPolynomial σ C}
    (hD : ∀ᶠ i in U, (P i).totalDegree ≤ D) : limitPoly U D P ≠ 0 ↔ ∀ᶠ i in U, P i ≠ 0 := by
  rw [limitPoly, ESCapture.map_ne_zero_iff]
  exact eventually_congr <| hD.mono fun i hi ↦ by rw [specialize, spec_bundle D P i hi]

/-- The support box bounds the lifted degree even without any goodness assumption on rows. -/
theorem totalDegree_limitPoly_le {σ : Type*} [Finite σ] (U : Ultrafilter I) (D : ℕ)
    (P : I → MvPolynomial σ C) : (limitPoly U D P).totalDegree ≤ D :=
  (Finset.sup_mono (support_map_subset _ _)).trans (bundle_degree_le D P)

/-- A relation in the *base* polynomial ring together with its value in the extension. -/
structure EquationAt {k L : Type*} [Field k] [Field L] [Algebra k L]
    (P : MvPolynomial (Fin 2) k) (D : ℕ) (x s : L) : Prop where
  ne_zero : P ≠ 0
  degree_le : P.totalDegree ≤ D
  aeval_zero : aeval ![x, s] P = 0

/-- Arbitrary varying row polynomials lift to one nonzero bounded polynomial. Coordinates
need only satisfy the given equation `V`-eventually. `V`, its index type and `π` are arbitrary.
With `letI := pullAlg π hπ`, the last argument is discharged by reflexivity. -/
theorem sampledEquation {π : J → I} (hπ : Tendsto π V U)
    [A : Algebra (FieldAt U C) (FieldAt V C)] {P : I → MvPolynomial (Fin 2) C}
    {D : ℕ} {x s : J → C} (hne : ∀ᶠ i in U, P i ≠ 0)
    (hD : ∀ᶠ i in U, (P i).totalDegree ≤ D)
    (heval : ∀ᶠ j in V, eval ![x j, s j] (P (π j)) = 0)
    (hc : Compatible C U V π := by intro f; rfl) :
    EquationAt (limitPoly U D P) D (ofArray V x) (ofArray V s) := by
  have hA := hc.eq_pullAlg hπ
  subst A
  let := pullAlg (α := C) π hπ
  let v (j : J) := ![x j, s j]
  obtain ⟨hn, hd, hv⟩ := limit_relation π hπ P v D hD hne heval
  have e : point V v = ![ofArray V x, ofArray V s] := by
    funext n; fin_cases n <;> rfl
  exact ⟨hn, hd, e ▸ hv⟩

end Lift

section Singleton
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {P : MvPolynomial (Fin 2) k} {D : ℕ} {x s : L}

/-- A genuine bivariate equation, not an assumed unary annihilator. Transcendence of the
first coordinate ensures that its specialization detects the second. -/
theorem EquationAt.isAlgebraic (h : EquationAt P D x s) (hx : Transcendental k x) :
    IsAlgebraic k⟮x⟯ s :=
  algebraic_second ![x, s] hx P h.ne_zero h.aeval_zero

/-- The same relation may be read in reverse if the *second* coordinate is transcendental. -/
theorem EquationAt.isAlgebraic_left (h : EquationAt P D x s) (hs : Transcendental k s) :
    IsAlgebraic k⟮s⟯ x := by
  let e := Equiv.swap (0 : Fin 2) 1
  have hv : ![s, x] ∘ e = ![x, s] := by funext i; fin_cases i <;> simp [e]
  exact algebraic_second ![s, x] hs (rename e P)
    (fun hz ↦ h.ne_zero (rename_injective _ e.injective (hz.trans (map_zero _).symm)))
    (by rw [aeval_rename, hv]; exact h.aeval_zero)
end Singleton

/-- Product-sampler entry with a real scalar, a complex wire and only the projection equality.
The polynomial and the singleton algebraicity assertion refer to the same germs. -/
theorem product_algebraicity {W : Type*} {V : Ultrafilter (I × W)} (project : V.map Prod.fst = U)
    {D : ℕ} {P : I → MvPolynomial (Fin 2) ℂ} {x : I × W → ℝ} {s : I × W → ℂ}
    (hne : ∀ᶠ i in U, P i ≠ 0) (hD : ∀ᶠ i in U, (P i).totalDegree ≤ D)
    (heval : ∀ᶠ j in V, eval ![(x j : ℂ), s j] (P j.1) = 0) :
    letI := pullAlg (α := ℂ) Prod.fst (tendsto_of_project project)
    let ξ := ofArray V fun j ↦ (x j : ℂ)
    let η := ofArray V s
    Transcendental (FieldAt U ℂ) ξ →
      EquationAt (limitPoly U D P) D ξ η ∧ IsAlgebraic (FieldAt U ℂ)⟮ξ⟯ η := by
  let := pullAlg (α := ℂ) Prod.fst (tendsto_of_project project)
  dsimp only
  intro hx
  have h := sampledEquation (tendsto_of_project project) hne hD heval
  exact ⟨h, h.isAlgebraic hx⟩

/-! ## From the finite scalar-projection certificates -/

open Erdos104.ScalarProjection8

local notation "Pt" => ℝ × ℝ
local notation "RP" => MvPolynomial (Fin 2) ℝ
local notation "CP" => MvPolynomial (Fin 2) ℂ

/-- One of the three `ScalarProjection8.EquationOn` certificates at each good stage. -/
theorem sampledEquationOn {π : J → I} (hπ : Tendsto π V U)
    [Algebra (FieldAt U ℂ) (FieldAt V ℂ)] {G : I → CP} {S : I → Set Pt}
    {u v : I → Pt → ℂ} {D : ℕ} {p : J → Pt}
    (H : ∀ᶠ i in U, EquationOn (G i) D (S i) (u i) (v i)) (hp : ∀ᶠ j in V, p j ∈ S (π j))
    (hc : Compatible ℂ U V π := by intro f; rfl) :
    EquationAt (limitPoly U D G) D (ofArray V fun j ↦ u (π j) (p j))
      (ofArray V fun j ↦ v (π j) (p j)) := by
  apply sampledEquation hπ (H.mono fun _ hi ↦ hi.ne_zero) (H.mono fun _ hi ↦ hi.degree_le) _ hc
  exact ((hπ.eventually H).and hp).mono fun j hj ↦ hj.1.eval_zero (p j) hj.2

/-- Sampled real scalar (viewed in the complex witness field). -/
abbrev ellGerm (V : Ultrafilter J) (π : J → I) (τ : I → ℝ) (p : J → Pt) :=
  ofArray V fun j ↦ (ell (τ (π j)) (p j) : ℂ)

/-- First split coordinate on a marked point. -/
abbrev zGerm (V : Ultrafilter J) (p : J → Pt) := ofArray V (z ∘ p)

/-- Second split coordinate on a marked point. -/
abbrev wGerm (V : Ultrafilter J) (p : J → Pt) := ofArray V (w ∘ p)

/-- The split equation uses only the stage field, degree bound and real support family;
there is no choice of marked point, projection scalar, or sampler in it. -/
abbrev splitPolynomial (U : Ultrafilter I) (D : ℕ) (F : I → RP) :=
  limitPoly U D fun i ↦ equationZW (F i)

/-- A genuine bounded split polynomial even before a sampler or marked wire is chosen. -/
theorem splitPolynomial_spec {D : ℕ} {F : I → RP} (hne : ∀ᶠ i in U, F i ≠ 0)
    (hD : ∀ᶠ i in U, (F i).totalDegree ≤ D) :
    splitPolynomial U D F ≠ 0 ∧ (splitPolynomial U D F).totalDegree ≤ D :=
  ⟨(limitPoly_ne_zero_iff (P := fun i ↦ equationZW (F i)) (by simpa using hD)).mpr
    (hne.mono fun _ hi ↦ equationZW_ne_zero hi), totalDegree_limitPoly_le ..⟩

/-- Lifted versions of the *actual* three primary polynomials at a single sampled point. -/
structure PrimaryAt (U : Ultrafilter I) (D : ℕ) (τ : I → ℝ) (F : I → RP)
    {L : Type*} [Field L] [Algebra (FieldAt U ℂ) L] (ℓ z w : L) : Prop where
  lz : EquationAt (limitPoly U D fun i ↦ equationLZ (τ i) (F i)) D ℓ z
  lw : EquationAt (limitPoly U D fun i ↦ equationLW (τ i) (F i)) D ℓ w
  zw : EquationAt (splitPolynomial U D F) D z w

/-- Both split coordinates are algebraic over the singleton scalar field. -/
theorem PrimaryAt.over_scalar {D : ℕ} {τ : I → ℝ} {F : I → RP} {L : Type*}
    [Field L] [Algebra (FieldAt U ℂ) L] {ℓ z w : L} (H : PrimaryAt U D τ F ℓ z w)
    (hℓ : Transcendental (FieldAt U ℂ) ℓ) :
    IsAlgebraic (FieldAt U ℂ)⟮ℓ⟯ z ∧ IsAlgebraic (FieldAt U ℂ)⟮ℓ⟯ w :=
  ⟨H.lz.isAlgebraic hℓ, H.lw.isAlgebraic hℓ⟩

variable {π : J → I} (hπ : Tendsto π V U) [Algebra (FieldAt U ℂ) (FieldAt V ℂ)]
variable {D : ℕ} {τ : I → ℝ} {F : I → RP} {p : J → Pt}
include hπ

/-- Read all three finite certificates at any marked point lying in the support `V`-eventually.
Neither a transcendence hypothesis nor a chosen density filter is needed for these equations. -/
theorem sampledPrimary {S : I → Set Pt} (H : ∀ᶠ i in U, PrimaryEquationsOn (τ i) (F i) D (S i))
    (hp : ∀ᶠ j in V, p j ∈ S (π j)) (hc : Compatible ℂ U V π := by intro f; rfl) :
    PrimaryAt U D τ F (ellGerm V π τ p) (zGerm V p) (wGerm V p) :=
  ⟨sampledEquationOn hπ (H.mono fun _ hi ↦ hi.lz) hp hc,
   sampledEquationOn hπ (H.mono fun _ hi ↦ hi.lw) hp hc,
   sampledEquationOn hπ (H.mono fun _ hi ↦ hi.zw) hp hc⟩

/-- Entry directly from varying, nonzero Cartesian support equations on actual points.
The finite projection certificates are obtained by substitution, not assumed. -/
theorem sampledPrimary_of_eval (hne : ∀ᶠ i in U, F i ≠ 0) (hD : ∀ᶠ i in U, (F i).totalDegree ≤ D)
    (heval : ∀ᶠ j in V, eval ![(p j).1, (p j).2] (F (π j)) = 0)
    (hc : Compatible ℂ U V π := by intro f; rfl) :
    PrimaryAt U D τ F (ellGerm V π τ p) (zGerm V p) (wGerm V p) := by
  apply sampledPrimary hπ (S := fun i ↦ {a | eval ![a.1, a.2] (F i) = 0}) _ heval hc
  exact (hne.and hD).mono fun i hi ↦ primaryEquationsOn (τ i) hi.1 hi.2 fun _ ha ↦ ha

/-- Role-indexed form, e.g. `Role := Fin 3`. Choose the role and the marked wire *after*
specifying the finite certificates. Reading two marks in one role uses the very same polynomials. -/
theorem sampledRoles {Role : Type*} {F : I → Role → RP} {S : I → Role → Set Pt}
    (H : ∀ᶠ i in U, ∀ r, PrimaryEquationsOn (τ i) (F i r) D (S i r)) (r : Role)
    (hp : ∀ᶠ j in V, p j ∈ S (π j) r) (hc : Compatible ℂ U V π := by intro f; rfl) :
    PrimaryAt U D τ (fun i ↦ F i r) (ellGerm V π τ p) (zGerm V p) (wGerm V p) :=
  sampledPrimary hπ (H.mono fun _ hi ↦ hi r) hp hc

end Erdos104.SamplerPolynomial8
