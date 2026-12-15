import Submission.LowerTrdegCount
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Ultrapower compactness for open polynomial fibres

An algebraic ultrapower over the cofinite ultrafilter packages unboundedly
large finite fibres into a single infinite fibre. This gives a non-effective
uniform bound without an affine Bézout theorem.
-/

open Set Filter MvPolynomial
open scoped BigOperators

namespace E571LowerTrdeg

/-- The ultrapower of a field along a nonprincipal ultrafilter on `ℕ`. -/
abbrev UltraField (K : Type*) [Field K] :=
  Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) K

/-- A sequence determines its ultrapower class. -/
noncomputable def ultraSeq (K : Type*) [Field K] (f : ℕ → K) : UltraField K := f

/-- The quotient map from sequences to their ultrapower. -/
noncomputable def ultraSeqRingHom (K : Type*) [Field K] : (ℕ → K) →+* UltraField K where
  toFun := ultraSeq K
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The constant-sequence embedding. -/
noncomputable def ultraConst (K : Type*) [Field K] : K →+* UltraField K :=
  (ultraSeqRingHom K).comp (Pi.constRingHom ℕ K)

noncomputable instance (K : Type*) [Field K] : Algebra K (UltraField K) :=
  (ultraConst K).toAlgebra

/-- The quotient map is an algebra homomorphism for the constant-sequence
embedding. -/
noncomputable def ultraSeqAlgHom (K : Type*) [Field K] : (ℕ → K) →ₐ[K] UltraField K where
  toRingHom := ultraSeqRingHom K
  commutes' _ := rfl

/-- Evaluation of a polynomial in the ultrapower is the class of the sequence
of its pointwise evaluations. -/
theorem ultra_aeval {K σ : Type*} [Field K] (x : σ → ℕ → K) (p : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i => ultraSeq K (x i)) p =
      ultraSeq K (fun n => MvPolynomial.eval (fun i => x i n) p) := by
  calc
    _ = (ultraSeqAlgHom K) (MvPolynomial.aeval x p) :=
      (MvPolynomial.comp_aeval_apply x (ultraSeqAlgHom K) p).symm
    _ = ultraSeq K (fun n => MvPolynomial.eval (fun i => x i n) p) := by
      change ultraSeq K (MvPolynomial.aeval x p) = _
      congr 1
      funext n
      have h := MvPolynomial.comp_aeval_apply x (Pi.evalAlgHom K (fun _ : ℕ => K) n) p
      exact h

/-- Equality of ultrapower classes is eventual pointwise equality. -/
theorem ultraSeq_eq_iff {K : Type*} [Field K] (f g : ℕ → K) :
    ultraSeq K f = ultraSeq K g ↔ ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), f n = g n := by
  exact Filter.Germ.coe_eq

/-- A sequence represents zero exactly when it is eventually zero. -/
theorem ultraSeq_eq_zero_iff {K : Type*} [Field K] (f : ℕ → K) :
    ultraSeq K f = 0 ↔ ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), f n = 0 := by
  change ultraSeq K f = ultraSeq K 0 ↔ _
  exact ultraSeq_eq_iff f 0

/-- A family of polynomial equations and finite vector-nonvanishing
conditions, with a separate family of free parameters. The polynomials are
over `K`, but the parameters and solutions may lie in any extension of `K`. -/
def polynomialOpenFibre {K L P X E D B : Type*} [Field K] [Field L] [Algebra K L]
    (eqs : E → MvPolynomial (P ⊕ X) K)
    (neqs : D → B → MvPolynomial (P ⊕ X) K) (parameters : P → L) : Set (X → L) :=
  {x | (∀ e, MvPolynomial.aeval (Sum.elim parameters x) (eqs e) = 0) ∧
    (∀ d, ∃ k, MvPolynomial.aeval (Sum.elim parameters x) (neqs d k) ≠ 0)}

/-- Algebraic compactness for finite-dimensional open polynomial fibres.
If every fibre over the ultrapower is finite, then there is a single `N` such
that no fibre over the original field contains `N` distinct points. Parameter
and equation families may be infinite; only the visible coordinate type and
the coordinate sets in the vector-nonvanishing conditions must be finite. -/
theorem polynomialOpenFibre_uniform
    {K P X E D B : Type*} [Field K] [Finite X] [Finite B]
    (eqs : E → MvPolynomial (P ⊕ X) K)
    (neqs : D → B → MvPolynomial (P ⊕ X) K)
    (hfinite : ∀ parameters : P → UltraField K,
      (polynomialOpenFibre eqs neqs parameters).Finite) :
    ∃ N : ℕ, ∀ (parameters : P → K) (f : Fin N → X → K),
      Function.Injective f → ∃ i, f i ∉ polynomialOpenFibre eqs neqs parameters := by
  classical
  by_contra h
  push Not at h
  choose parameters f hfinj hfmem using h
  let v : ℕ → ℕ → X → K := fun i n x =>
    if hi : i < n then f n ⟨i, hi⟩ x else 0
  let p : P → UltraField K := fun a => ultraSeq K (fun n => parameters n a)
  let x : ℕ → X → UltraField K := fun i a => ultraSeq K (fun n => v i n a)
  have hlarge (i : ℕ) : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), i < n :=
    (Filter.eventually_gt_atTop i).filter_mono Nat.hyperfilter_le_atTop
  have heval (i : ℕ) (q : MvPolynomial (P ⊕ X) K) :
      MvPolynomial.aeval (Sum.elim p (x i)) q =
        ultraSeq K (fun n => MvPolynomial.eval (Sum.elim (parameters n) (v i n)) q) := by
    have h := ultra_aeval (fun a n => Sum.elim (parameters n) (v i n) a) q
    have heq : (fun a => ultraSeq K (fun n => Sum.elim (parameters n) (v i n) a)) =
        Sum.elim p (x i) := by
      funext a
      cases a <;> rfl
    rw [heq] at h
    exact h
  have hmem (i : ℕ) : x i ∈ polynomialOpenFibre eqs neqs p := by
    constructor
    · intro e
      rw [heval, ultraSeq_eq_zero_iff]
      filter_upwards [hlarge i] with n hi
      have h := (hfmem n ⟨i, hi⟩).1 e
      simpa [v, hi] using h
    · intro d
      by_contra h
      push Not at h
      have hall : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ∀ k,
          MvPolynomial.eval (Sum.elim (parameters n) (v i n)) (neqs d k) = 0 := by
        apply Filter.eventually_all.mpr
        intro k
        apply (ultraSeq_eq_zero_iff _).mp
        rw [← heval]
        exact h k
      obtain ⟨n, hn, hi⟩ := (hall.and (hlarge i)).exists
      obtain ⟨k, hk⟩ := (hfmem n ⟨i, hi⟩).2 d
      have hk' : MvPolynomial.eval (Sum.elim (parameters n) (v i n)) (neqs d k) ≠ 0 := by
        simpa [v, hi] using hk
      exact hk' (hn k)
  have hxinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    have hall : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ∀ a, v i n a = v j n a := by
      apply Filter.eventually_all.mpr
      intro a
      apply (ultraSeq_eq_iff _ _).mp
      exact congrFun hij a
    obtain ⟨n, hn, hi, hj⟩ := (hall.and ((hlarge i).and (hlarge j))).exists
    have heq : f n ⟨i, hi⟩ = f n ⟨j, hj⟩ := by
      funext a
      simpa [v, hi, hj] using hn a
    exact hne (congrArg Fin.val (hfinj n heq))
  have hinf := Set.infinite_range_of_injective hxinj
  exact hinf ((hfinite p).subset (Set.range_subset_iff.mpr hmem))

#print axioms ultra_aeval
#print axioms polynomialOpenFibre_uniform

end E571LowerTrdeg
