import Submission.VisitMask24
import Submission.MotionCurve29
import Submission.TauCeti.FieldTheory.FunctionField.Basic
/-! # A single curve-field register for the entire spatial motion diagram -/
noncomputable section
namespace Erdos101.CurveData24
open Filter MvPolynomial MotionGerm24 MaskModel24 MotionCurve29 VisitMask24 TauCeti
variable {I k σ : Type*} [Field k] [Finite σ]

/-- One choice of parameter, one field extension, one embedding, and a single
original copy on which *all* seed polynomial equations of the model still hold.
The map back is defined only on the polynomial ring, not on the function field. -/
structure Register (U : Ultrafilter I) (s : I → ℕ → σ → k) (d : ℕ) where
  v : ℕ
  M : IntermediateField (RatFunc (Constants (E U k) v)) (CurveClosure (Constants (E U k) v))
  finiteM : FiniteDimensional (RatFunc (Constants (E U k) v)) M
  ψ : seedField U s →ₐ[E U k] M
  keep : ∀ (r : ℕ) (u : Fin r → seedField U s), (∀ i, u i ∈ space U s d) →
    LinearIndependent (E U k) u → LinearIndependent (Constants (E U k) v) (fun i => ψ (u i))
  copy : ℕ
  faithful : ∀ q : MvPolynomial σ (E U k), aeval (generic U s) q = 0 → eval (ys U s copy) q = 0

/-- Construction by the actual `embed_space` and the simultaneous Noetherian
specialization; optional restrictions on the final actual copy are allowed
provided they hold on the copy ultrafilter. -/
theorem exists_register [IsAlgClosed k] (U : Ultrafilter I) (s : I → ℕ → σ → k) (d : ℕ)
    (Q : ℕ → Prop) (hQ : ∀ᶠ t in hyperfilter ℕ, Q t) : ∃ G : Register U s d, Q G.copy := by
  let : IsAlgClosed (E U k) := algClosed U
  let : FiniteDimensional (E U k) (space U s d) := Module.Finite.of_fg (space_fg U s d)
  obtain ⟨v,M,f,ψ,hψ⟩ := embed_space (space U s d)
  obtain ⟨t,ht,hq⟩ := ((specialize_polys (hyperfilter ℕ : Filter ℕ) (ys U s)).and hQ).exists
  exact ⟨⟨v,M,f,ψ,hψ,t,ht⟩,hq⟩

def chooseRegister [IsAlgClosed k] (U : Ultrafilter I) (s : I → ℕ → σ → k) (d : ℕ) : Register U s d :=
  (exists_register U s d (fun _ => True) (Eventually.of_forall fun _ => True.intro)).choose

variable {U : Ultrafilter I} {s : I → ℕ → σ → k} {d : ℕ}
namespace Register
abbrev L (G : Register U s d) := Constants (E U k) G.v
abbrev κ (G : Register U s d) := algebraMap (E U k) G.L
abbrev z (G : Register U s d) : σ → G.M := fun j => G.ψ (seedElt U s j)

/-- Low-degree representatives after the common generic curve embedding. -/
abbrev mover (G : Register U s d) {B : I → Type*} (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) :=
  moving U G.κ d G.z p

/-- Evaluation in the FUNCTION FIELD and evaluation on the ORIGINAL COPY use
the same coefficient ring, with the former at the one-curve seed w=ψ(ξ). -/
abbrev fn (G : Register U s d) : MvPolynomial σ (E U k) →+* G.M :=
  G.ψ.toRingHom.comp (aeval (seedElt U s)).toRingHom
abbrev actual (G : Register U s d) : MvPolynomial σ (E U k) →+* (E U k) := eval (ys U s G.copy)

/-- Explicit scalar transfer for arbitrary constant-field extension of the
spatial ultrapower. This tower need not be found definitionally by typeclass
search. -/
theorem tower (G : Register U s d) : IsScalarTower (E U k) G.L G.M :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a =>
    Subtype.ext (IsScalarTower.algebraMap_apply (E U k) G.L (CurveClosure G.L) a))

theorem scalar (G : Register U s d) (c : E U k) :
    G.ψ (algebraMap (E U k) (seedField U s) c) = algebraMap G.L G.M (G.κ c) := by
  let := G.tower
  exact (G.ψ.commutes c).trans (IsScalarTower.algebraMap_apply (E U k) G.L G.M c)

theorem fn_apply (G : Register U s d) (q : MvPolynomial σ (E U k)) :
    G.fn q = eval₂Hom ((algebraMap G.L G.M).comp G.κ) G.z q := by
  change G.ψ.toRingHom (aeval _ q) = _
  rw [map_aeval]
  have hh : G.ψ.toRingHom.comp (algebraMap (E U k) (seedField U s)) = (algebraMap G.L G.M).comp G.κ := RingHom.ext G.scalar
  rw [hh]; rfl

theorem fn_eq_zero (G : Register U s d) (q : MvPolynomial σ (E U k)) :
    G.fn q = 0 ↔ aeval (generic U s) q = 0 := by
  change G.ψ (aeval _ q) = 0 ↔ _
  have h : G.ψ (aeval (seedElt U s) q) = 0 ↔ aeval (seedElt U s) q = 0 :=
    ⟨fun e => G.ψ.injective (e.trans (map_zero G.ψ).symm),fun e => by rw [e,map_zero]⟩
  apply h.trans
  exact ⟨fun e => (coe_eval_seed U s q).symm.trans (congrArg Subtype.val e),fun e => Subtype.ext ((coe_eval_seed U s q).trans e)⟩

theorem specialize (G : Register U s d) (q : MvPolynomial σ (E U k)) (h : G.fn q = 0) : G.actual q = 0 :=
  G.faithful q ((G.fn_eq_zero q).mp h)

theorem const_fn (G : Register U s d) (c : E U k) : G.fn (C c) = algebraMap G.L G.M (G.κ c) := by
  change G.ψ (aeval _ (C c)) = _
  simpa only [aeval_C] using G.scalar c

@[simp] theorem const_actual (G : Register U s d) (c : E U k) : G.actual (C c) = c := eval_C c

theorem isFunctionField (G : Register U s d) : TauCeti.IsFunctionField G.L G.M :=
  TauCeti.isFunctionField_iff_functionField.mpr G.finiteM

private theorem algebraicallyClosed_constants {L M : Type*} [Field L] [IsAlgClosed L] [Field M] [Algebra L M] :
    IsIntegrallyClosedIn L M := by
  refine ⟨(algebraMap L M).injective,fun {x} => ⟨fun hx => ?_,?_⟩⟩
  · obtain ⟨c,h⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=L) (K:=integralClosure L M)).surjective ⟨x,hx⟩
    exact ⟨c,congrArg Subtype.val h⟩
  · rintro ⟨y,rfl⟩; exact isIntegral_algebraMap

theorem exact_constants (G : Register U s d) : IsIntegrallyClosedIn G.L G.M := algebraicallyClosed_constants

/-- ONE finite function catalogue is valid over the enlarged constant field
for all (possibly external sequences of) moving labels at once. -/
def catalog (G : Register U s d) : Finset G.M := by
  classical
  exact (exps σ d).image (mono G.z)

variable {B : I → Type*}
/-- Varying bounded expression polynomial, prior to either field evaluation. -/
abbrev poly (U : Ultrafilter I) (d : ℕ) (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) (b : ∀ i, B i) (j : Fin 3) : MvPolynomial σ (E U k) :=
  chart U d fun i => p i (b i) j

/-- Equality of row labels in the true spatial quotient implies literal equality
of the three polynomials, not just proportionality in the function field. -/
theorem poly_congr (U : Ultrafilter I) (d : ℕ) (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) (a b : ∀ i, B i)
    (h : ∀ᶠ i in U, a i = b i) : poly U d p a = poly U d p b := by
  classical
  funext j
  apply Finset.sum_congr rfl
  intro m _
  exact congrArg (monomial m) (Germ.coe_eq.mpr (h.mono (fun i he => congrArg (fun r => coeff m (p i r j)) he)))

/-- Tuple before the curve embedding: these coordinates have a genuine map
into the outer germ and a genuine (injective) map into the function field. -/
abbrev pre (U : Ultrafilter I) (s : I → ℕ → σ → k) (d : ℕ) (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) (b : ∀ i, B i) (j : Fin 3) : seedField U s :=
  aeval (seedElt U s) (poly U d p b j)

omit [Finite σ] in
theorem raw_scalar (U : Ultrafilter I) (s : I → ℕ → σ → k) (c : E U k) :
    (seedField U s).val (algebraMap (E U k) (seedField U s) c) = (Germ.const c : Omega U k) := rfl

theorem raw_pre (U : Ultrafilter I) (s : I → ℕ → σ → k) (d : ℕ) (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) (b : ∀ i, B i) (j : Fin 3)
    (hd : ∀ i, (p i (b i) j).totalDegree ≤ d) :
    (seedField U s).val (pre U s d p b j) = Germ.ofFun (fun t => (Germ.ofFun (fun i => eval (s i t) (p i (b i) j)) : E U k)) :=
  (coe_eval_seed U s _).trans (generic_chart U s hd)

@[simp] theorem image_pre (G : Register U s d) (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) (b : ∀ i, B i) (j : Fin 3) :
    G.ψ (pre U s d p b j) = G.mover p b j := (G.fn_apply _)

theorem copy_poly (G : Register U s d) (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) (b : ∀ i, B i) (j : Fin 3)
    (hd : ∀ i, (p i (b i) j).totalDegree ≤ d) :
    G.actual (poly U d p b j) = Germ.ofFun (fun i => eval (s i G.copy) (p i (b i) j)) := eval_chart (U : Filter I) hd _

theorem mem_catalog (G : Register U s d) (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) (b : ∀ i, B i) (j : Fin 3) :
    G.mover p b j ∈ Submodule.span G.L (G.catalog : Set G.M) := by
  classical
  unfold mover moving
  rw [eval₂_chart]
  apply Submodule.sum_mem
  intro m hm
  rw [RingHom.comp_apply, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hm))

/-- Every moving triple is non-linear over the *new constants* in the single
curve field shared by the entire template. Exactly the finite input cap of f303. -/
theorem independent_mover (G : Register U s d) (p : ∀ i, B i → Fin 3 → MvPolynomial σ k) (b : ∀ i, B i) (cap : ℕ)
    (hd : ∀ j i, (p i (b i) j).totalDegree ≤ d)
    (hc : ∀ (t : Finset ℕ), t.card = cap+1 → ∀ᶠ i in U,
      ∀ c : Fin 3 → k, c ≠ 0 → ∃ u ∈ t, ∑ j, c j * eval (s i u) (p i (b i) j) ≠ 0) :
    LinearIndependent G.L (G.mover p b) := by
  have h := G.keep 3 (pre U s d p b) (fun j => mem_space U s d _) (independent_seed U s hd cap hc)
  simpa only [G.image_pre] using h

end Register
end Erdos101.CurveData24
