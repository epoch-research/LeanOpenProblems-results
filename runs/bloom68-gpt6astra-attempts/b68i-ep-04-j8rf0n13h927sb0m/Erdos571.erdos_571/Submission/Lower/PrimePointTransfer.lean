import Submission.Lower.PrimePointAlgebra

/-!
First-order specialization of a fixed integer-polynomial finite projection.
Only a universal finite-fiber sentence is transferred; its projection polynomials
are over the integers, so the image of a prime-field point stays in the prime field.
-/

noncomputable section

namespace Erdos571LowerAudit
namespace PrimePoint

open MvPolynomial FirstOrder FirstOrder.Language

/-- A ring-language term representing an integer polynomial. -/
def polynomialTerm {α : Type*} (f : MvPolynomial α ℤ) : Language.ring.Term α :=
  FirstOrder.Ring.termOfFreeCommRing ((freeCommRingEquivMvPolynomialInt α).symm f)

@[simp]
lemma realize_polynomialTerm {α K : Type*} [CommRing K] [FirstOrder.Ring.CompatibleRing K]
    (f : MvPolynomial α ℤ) (x : α → K) :
    (polynomialTerm f).realize x = eval₂ (Int.castRingHom K) x f := by
  rw [polynomialTerm, FirstOrder.Ring.realize_termOfFreeCommRing]
  have heq : (FreeCommRing.lift x).comp (freeCommRingEquivMvPolynomialInt α).symm.toRingHom =
      eval₂Hom (Int.castRingHom K) x := by
    ext i <;> simp [freeCommRingEquivMvPolynomialInt]
  exact DFunLike.congr_fun heq f

/-- Two of the displayed tuples coincide. -/
def collisionFormula (h B : ℕ) : Language.ring.Formula (Fin (B + 1) × Fin h) :=
  Formula.iSup fun ab : {ab : Fin (B + 1) × Fin (B + 1) // ab.1 ≠ ab.2} =>
    Formula.iInf fun i : Fin h =>
      (Term.var (ab.1.1, i)).equal (Term.var (ab.1.2, i))

lemma realize_collisionFormula {h B : ℕ} {K : Type*} [Language.ring.Structure K]
    (x : Fin (B + 1) × Fin h → K) :
    (collisionFormula h B).Realize x ↔ ¬ Function.Injective (fun l i => x (l, i)) := by
  simp only [collisionFormula, Formula.realize_iSup, Formula.realize_iInf,
    Formula.realize_equal, Term.realize_var, Subtype.exists]
  constructor
  · rintro ⟨⟨a, b⟩, hab, heq⟩ hinj
    exact hab (hinj (funext heq))
  · intro hn
    simp only [Function.Injective, not_forall] at hn
    obtain ⟨a, b, hab⟩ := hn
    obtain ⟨heq, hne⟩ := hab
    exact ⟨(a, b), hne, fun i => congrFun heq i⟩

/-- The quantifier-free part of the fixed finite-fiber sentence. -/
def fiberFormula {h d : ℕ} (S : Finset (MvPolynomial (Fin h) ℤ))
    (π : Fin d → MvPolynomial (Fin h) ℤ) (B : ℕ) :
    Language.ring.Formula (Fin (B + 1) × Fin h) :=
  (Formula.iInf fun l : Fin (B + 1) => Formula.iInf fun f : S =>
    ((polynomialTerm f.1).relabel (fun i => (l, i))).equal 0).imp
  ((Formula.iInf fun l : Fin (B + 1) => Formula.iInf fun j : Fin d =>
    ((polynomialTerm (π j)).relabel (fun i => (l, i))).equal
      ((polynomialTerm (π j)).relabel (fun i => (0, i)))).imp
    (collisionFormula h B))

lemma realize_fiberFormula {h d B : ℕ} (S : Finset (MvPolynomial (Fin h) ℤ))
    (π : Fin d → MvPolynomial (Fin h) ℤ) {K : Type*} [CommRing K]
    [FirstOrder.Ring.CompatibleRing K] (x : Fin (B + 1) × Fin h → K) :
    (fiberFormula S π B).Realize x ↔
      (∀ l, Equations S (fun i => x (l, i))) →
      (∀ l j, eval₂ (Int.castRingHom K) (fun i => x (l, i)) (π j) =
        eval₂ (Int.castRingHom K) (fun i => x (0, i)) (π j)) →
      ¬ Function.Injective (fun l i => x (l, i)) := by
  simp [fiberFormula, Formula.realize_imp, realize_collisionFormula, Equations,
    Function.comp_def]

/-- The universal sentence saying that the polynomial map has fibers of size at
most `B` on the fixed closed locus. -/
def fiberSentence {h d : ℕ} (S : Finset (MvPolynomial (Fin h) ℤ))
    (π : Fin d → MvPolynomial (Fin h) ℤ) (B : ℕ) : Language.ring.Sentence :=
  ((fiberFormula S π B).relabel
    (Sum.inr : Fin (B + 1) × Fin h → Empty ⊕ (Fin (B + 1) × Fin h))).iAlls _

lemma realize_fiberSentence {h d B : ℕ} (S : Finset (MvPolynomial (Fin h) ℤ))
    (π : Fin d → MvPolynomial (Fin h) ℤ) (K : Type*) [CommRing K]
    [FirstOrder.Ring.CompatibleRing K] :
    K ⊨ fiberSentence S π B ↔ FiberBound S π B K := by
  simp only [Sentence.Realize, fiberSentence, Formula.realize_iAlls, Formula.realize_relabel]
  constructor
  · intro hf x hx hsame
    exact (realize_fiberFormula S π (Function.uncurry x)).mp (hf (Function.uncurry x)) hx hsame
  · intro hb x
    apply (realize_fiberFormula S π x).mpr
    exact hb (fun l i => x (l, i))

lemma map_int_eval {α K L : Type*} [CommRing K] [CommRing L]
    (ι : K →+* L) (x : α → K) (f : MvPolynomial α ℤ) :
    ι (eval₂ (Int.castRingHom K) x f) = eval₂ (Int.castRingHom L) (ι ∘ x) f := by
  rw [eval₂_comp_left, RingHom.ext_int (ι.comp (Int.castRingHom K)) (Int.castRingHom L)]

/-- The fixed projection's fiber bound descends along an injective ring map. -/
theorem FiberBound.of_injective {h d B : ℕ} {S : Finset (MvPolynomial (Fin h) ℤ)}
    {π : Fin d → MvPolynomial (Fin h) ℤ} {K L : Type*} [CommRing K] [CommRing L]
    (hB : FiberBound S π B L) (ι : K →+* L) (hinj : Function.Injective ι) :
    FiberBound S π B K := by
  intro x hx hsame hxin
  apply hB (fun l => ι ∘ x l)
  · intro l f hf
    rw [← map_int_eval, hx l f hf, map_zero]
  · intro l j
    rw [← map_int_eval, ← map_int_eval, hsame l j]
  · intro l m hlm
    apply hxin
    funext i
    exact hinj (congrFun hlm i)

/-- Lefschetz transfers the fixed finite-fiber bound to all sufficiently large
prime fields.  Completeness is used only to pass from `AlgebraicClosure ℚ` to ACF₀. -/
theorem eventually_prime_fiberBound {h d B : ℕ} (S : Finset (MvPolynomial (Fin h) ℤ))
    (π : Fin d → MvPolynomial (Fin h) ℤ)
    (hzero : FiberBound S π B (AlgebraicClosure ℚ)) :
    ∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → FiberBound S π B (ZMod p) := by
  let := FirstOrder.Ring.compatibleRingOfRing (AlgebraicClosure ℚ)
  have hACF : Theory.ACF 0 ⊨ᵇ fiberSentence S π B :=
    ((FirstOrder.Field.ACF_isComplete (Or.inr rfl)).realize_sentence_iff
      (fiberSentence S π B) (AlgebraicClosure ℚ)).mp
      ((realize_fiberSentence S π (AlgebraicClosure ℚ)).mpr hzero)
  have hfin := FirstOrder.Field.finite_ACF_prime_not_realize_of_ACF_zero_realize
    (fiberSentence S π B) hACF
  obtain ⟨P0, hP0⟩ := (hfin.image (fun p : Nat.Primes => (p : ℕ))).bddAbove
  refine ⟨P0, ?_⟩
  intro p hp hlarge
  have hgood : Theory.ACF p ⊨ᵇ fiberSentence S π B := by
    by_contra hb
    have hle : p ≤ P0 := hP0 ⟨⟨p, hp⟩, hb, rfl⟩
    exact (Nat.not_lt_of_ge hle) hlarge
  let : Fact p.Prime := ⟨hp⟩
  let := FirstOrder.Ring.compatibleRingOfRing (AlgebraicClosure (ZMod p))
  have hgeom : FiberBound S π B (AlgebraicClosure (ZMod p)) :=
    (realize_fiberSentence S π _).mp (hgood.realize_sentence (AlgebraicClosure (ZMod p)))
  exact hgeom.of_injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
    (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective

end PrimePoint
end Erdos571LowerAudit
