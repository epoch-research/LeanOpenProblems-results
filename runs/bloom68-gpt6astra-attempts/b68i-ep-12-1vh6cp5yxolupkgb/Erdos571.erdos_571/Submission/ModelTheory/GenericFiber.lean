import Submission.ModelTheory.FiberLanguage
import Submission.ModelTheory.PolynomialFormulas

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace TuranLower.PolynomialEscape

open FirstOrder FirstOrder.Language MvPolynomial
open TuranLower.ModelTheory
open scoped BigOperators

attribute [local instance 50] ZMod.algebra

universe v

/-- Failure of every escape polynomial and finite injective-family bound. -/
def UnboundedOutside {P u M : ℕ} (φ : FiberFormula P u M) : Prop :=
  ∀ (d : MvPolynomial (Fin P) (ZMod 2)), d ≠ 0 → ∀ n : ℕ,
    ∃ (K : Type v) (_ : Field K) (_ : Ring.CompatibleRing K) (_ : CharP K 2),
      ∃ (C : Fin P → K) (W : Fin u → K) (X : Fin (n + 1) → Fin M → K),
        aeval C d ≠ 0 ∧ Function.Injective X ∧
          ∀ i, φ.Realize (assignment C W (X i))

private inductive GenericCondition (P : ℕ) where
  | nonzero (p : {p : MvPolynomial (Fin P) (ZMod 2) // p ≠ 0})
  | fiber (i : ℕ)
  | distinct (i j : ℕ) (h : i ≠ j)

private abbrev GenericVars (P u M : ℕ) := Fin P ⊕ (Fin u ⊕ (ℕ × Fin M))

private noncomputable def genericFormula {P u M : ℕ} (φ : FiberFormula P u M) :
    GenericCondition P → Language.ring.Formula (GenericVars P u M)
  | .nonzero p => (primeNonzero p.val).relabel Sum.inl
  | .fiber i => φ.relabel (Sum.map id (Sum.map id (fun j => (i, j))))
  | .distinct i j _ => tupleNe (fun k => Sum.inr (Sum.inr (i, k)))
      (fun k => Sum.inr (Sum.inr (j, k)))

private noncomputable def conditionPoly {P : ℕ} : GenericCondition P → MvPolynomial (Fin P) (ZMod 2)
  | .nonzero p => p.val
  | _ => 1

private theorem conditionPoly_ne_zero {P : ℕ} (c : GenericCondition P) :
    conditionPoly c ≠ 0 := by
  cases c with
  | nonzero p => exact p.property
  | _ => exact one_ne_zero

private def conditionHeight {P : ℕ} : GenericCondition P → ℕ
  | .nonzero _ => 0
  | .fiber i => i
  | .distinct i j _ => max i j

/-- The first compactness construction: generic coefficients and an infinite fiber. -/
theorem exists_generic_infinite_fiber {P u M : ℕ} (φ : FiberFormula P u M)
    (h : UnboundedOutside.{v} φ) :
    ∃ (K : Type) (_ : Field K) (_ : Ring.CompatibleRing K) (_ : CharP K 2),
      ∃ (C : Fin P → K) (W : Fin u → K) (X : ℕ → Fin M → K),
        AlgebraicIndependent (ZMod 2) C ∧ Function.Injective X ∧
          ∀ i, φ.Realize (assignment C W (X i)) := by
  classical
  have hfinite : ∀ a : Finset (GenericCondition P),
      ∃ (K : Type v) (_ : Field K) (_ : Ring.CompatibleRing K) (_ : CharP K 2),
        ∃ x : GenericVars P u M → K, ∀ c ∈ a, (genericFormula φ c).Realize x := by
    intro a
    let d := ∏ c ∈ a, conditionPoly c
    have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun c _ => conditionPoly_ne_zero c)
    let n := a.sup conditionHeight
    obtain ⟨K, f, cr, ch, C, W, X, hC, hX, hφ⟩ := h d hd n
    letI := f
    letI := cr
    letI := ch
    let seq : ℕ → Fin M → K := fun i => if hi : i < n + 1 then X ⟨i, hi⟩ else X 0
    have seq_eq {i : ℕ} (hi : i ≤ n) : seq i = X ⟨i, Nat.lt_succ_of_le hi⟩ := by
      simp [seq, hi]
    let x : GenericVars P u M → K := Sum.elim C (Sum.elim W (fun ij => seq ij.1 ij.2))
    refine ⟨K, f, cr, ch, x, ?_⟩
    have hp (c : GenericCondition P) (hc : c ∈ a) : aeval C (conditionPoly c) ≠ 0 := by
      have hh : (∏ c ∈ a, aeval C (conditionPoly c)) ≠ 0 := by simpa [d] using hC
      exact Finset.prod_ne_zero_iff.mp hh c hc
    intro c hc
    have hn : conditionHeight c ≤ n := Finset.le_sup hc
    cases c with
    | nonzero p =>
      simpa [genericFormula, conditionPoly, x, Function.comp_def] using hp (.nonzero p) hc
    | fiber i =>
      have hi : i ≤ n := hn
      simp only [genericFormula, Formula.realize_relabel]
      convert hφ ⟨i, Nat.lt_succ_of_le hi⟩ using 1
      funext z
      rcases z with z | z | z <;> simp [x, assignment, seq_eq hi]
    | distinct i j hij =>
      have hi : i ≤ n := (le_max_left i j).trans hn
      have hj : j ≤ n := (le_max_right i j).trans hn
      have hne : seq i ≠ seq j := by
        rw [seq_eq hi, seq_eq hj]
        intro he
        exact hij (congrArg Fin.val (hX he))
      simpa [genericFormula, x, Function.comp_def] using hne
  obtain ⟨K, f, cr, ch, x, hx⟩ := compactness_charTwo (genericFormula φ) hfinite
  letI := f
  letI := cr
  letI := ch
  let C : Fin P → K := fun i => x (Sum.inl i)
  let W : Fin u → K := fun i => x (Sum.inr (Sum.inl i))
  let X : ℕ → Fin M → K := fun i j => x (Sum.inr (Sum.inr (i, j)))
  refine ⟨K, f, cr, ch, C, W, X, ?_, ?_, ?_⟩
  · rw [algebraicIndependent_iff]
    intro p hp
    by_contra hn
    have hh := hx (.nonzero ⟨p, hn⟩)
    have : aeval C p ≠ 0 := by simpa [genericFormula, C, Function.comp_def] using hh
    exact this hp
  · intro i j he
    by_contra hn
    have hh := hx (.distinct i j hn)
    have : X i ≠ X j := by simpa [genericFormula, X, Function.comp_def] using hh
    exact this he
  · intro i
    have hh := hx (.fiber i)
    simp only [genericFormula, Formula.realize_relabel] at hh
    convert hh using 1
    funext z
    rcases z with z | z | z <;> rfl

/-- An infinite sequence of distinct finite tuples has an infinite coordinate projection. -/
theorem exists_infinite_coordinate {K : Type*} {M : ℕ}
    (X : ℕ → Fin M → K) (hX : Function.Injective X) :
    ∃ j : Fin M, (Set.range (fun i => X i j)).Infinite := by
  classical
  by_contra! h
  let Y := fun j => Set.range (fun i => X i j)
  haveI (j : Fin M) : Finite (Y j) := (h j).to_subtype
  let f : ℕ → ∀ j : Fin M, Y j := fun i j => ⟨X i j, ⟨i, rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply hX
    funext k
    exact congrArg Subtype.val (congrFun hij k)
  haveI : Finite ℕ := Finite.of_injective f hf
  exact not_finite ℕ

end TuranLower.PolynomialEscape
