import Submission.ModelTheory.GenericFiber
import Submission.LowerPolynomialTools

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace TuranLower.PolynomialEscape

open FirstOrder FirstOrder.Language MvPolynomial
open TuranLower.ModelTheory
open scoped BigOperators

attribute [local instance 50] ZMod.algebra

private inductive DiagramCondition (K : Type) where
  | zero | one
  | add (a b : K)
  | mul (a b : K)

private def diagramFormula {K α : Type} [CommRing K] (ι : K → α) :
    DiagramCondition K → Language.ring.Formula α
  | .zero => Term.equal (Term.var (ι 0)) 0
  | .one => Term.equal (Term.var (ι 1)) 1
  | .add a b => Term.equal (Term.var (ι (a + b))) (Term.var (ι a) + Term.var (ι b))
  | .mul a b => Term.equal (Term.var (ι (a * b))) (Term.var (ι a) * Term.var (ι b))

private theorem realize_diagramFormula {K α : Type} [CommRing K] [Ring.CompatibleRing K]
    (ι : K → α) (x : α → K) (hx : x ∘ ι = id) (d : DiagramCondition K) :
    (diagramFormula ι d).Realize x := by
  have hi (a : K) : x (ι a) = a := congrFun hx a
  cases d <;> simp [diagramFormula, hi]

private inductive ExtensionCondition (K : Type) [CommRing K] (s : ℕ) where
  | diagram (d : DiagramCondition K)
  | fiber (i : Fin s)
  | nonzero (p : {p : MvPolynomial (Fin s) K // p ≠ 0})

private noncomputable def extensionFormula {K : Type} [Field K] {P u M s : ℕ}
    (φ : FiberFormula P u M) (C : Fin P → K) (W : Fin u → K) (j : Fin M) :
    ExtensionCondition K s → Language.ring.Formula (K ⊕ (Fin s × Fin M))
  | .diagram d => diagramFormula Sum.inl d
  | .fiber i => φ.relabel (Sum.elim (Sum.inl ∘ C)
      (Sum.elim (Sum.inl ∘ W) (fun k => Sum.inr (i, k))))
  | .nonzero p => (coeffNonzero p.val).relabel (Sum.map id (fun i => (i, j)))

private noncomputable def extensionPoly {K : Type} [Field K] {s : ℕ} :
    ExtensionCondition K s → MvPolynomial (Fin s) K
  | .nonzero p => p.val
  | _ => 1

private theorem extensionPoly_ne_zero {K : Type} [Field K] {s : ℕ}
    (c : ExtensionCondition K s) : extensionPoly c ≠ 0 := by
  cases c with
  | nonzero p => exact p.property
  | _ => exact one_ne_zero

/-- The second compactness construction. Infinite coordinate projection yields arbitrarily
many fiber points with those coordinates independent over the entire old field.
The extension is an ordinary algebra of fields, supplied by the atomic field diagram. -/
theorem exists_independent_fiber_extension {K : Type} [Field K] [Ring.CompatibleRing K]
    [CharP K 2] {P u M : ℕ} (φ : FiberFormula P u M)
    (C : Fin P → K) (W : Fin u → K) (X : ℕ → Fin M → K)
    (hφ : ∀ i, φ.Realize (assignment C W (X i)))
    (j : Fin M) (hj : (Set.range (fun i => X i j)).Infinite) (s : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Ring.CompatibleRing L) (_ : CharP L 2)
      (_ : Algebra K L), ∃ Y : Fin s → Fin M → L,
        AlgebraicIndependent K (fun i => Y i j) ∧
        ∀ i, φ.Realize (assignment ((algebraMap K L) ∘ C) ((algebraMap K L) ∘ W) (Y i)) := by
  classical
  have hfinite : ∀ a : Finset (ExtensionCondition K s),
      ∃ (L : Type) (_ : Field L) (_ : Ring.CompatibleRing L) (_ : CharP L 2),
        ∃ x : K ⊕ (Fin s × Fin M) → L,
          ∀ c ∈ a, (extensionFormula φ C W j c).Realize x := by
    intro a
    let p := ∏ c ∈ a, extensionPoly c
    have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun c _ => extensionPoly_ne_zero c)
    obtain ⟨z, hz, hpz⟩ := TuranLower.exists_eval_ne_zero_on_infinite_box
      (fun _ : Fin s => Set.range (fun i => X i j)) (fun _ => hj) hp
    choose idx hidx using hz
    let Y : Fin s → Fin M → K := fun i => X (idx i)
    have hY (i : Fin s) : Y i j = z i := hidx i
    let x : K ⊕ (Fin s × Fin M) → K := Sum.elim id (fun ik => Y ik.1 ik.2)
    refine ⟨K, inferInstance, inferInstance, inferInstance, x, ?_⟩
    have hpoly (c : ExtensionCondition K s) (hc : c ∈ a) : eval z (extensionPoly c) ≠ 0 := by
      have hh : (∏ c ∈ a, eval z (extensionPoly c)) ≠ 0 := by simpa [p] using hpz
      exact Finset.prod_ne_zero_iff.mp hh c hc
    intro c hc
    cases c with
    | diagram d => exact realize_diagramFormula Sum.inl x rfl d
    | fiber i =>
      simp only [extensionFormula, Formula.realize_relabel]
      convert hφ (idx i) using 1
      funext k
      rcases k with k | k | k <;> rfl
    | nonzero p =>
      simp only [extensionFormula, Formula.realize_relabel]
      have he : x ∘ Sum.map id (fun i => (i, j)) = Sum.elim (RingHom.id K) z := by
        funext k
        cases k <;> simp [x, hY]
      rw [he, realize_coeffNonzero]
      simpa [extensionPoly] using hpoly (.nonzero p) hc
  obtain ⟨L, lf, lc, lp, x, hx⟩ := compactness_charTwo (extensionFormula φ C W j) hfinite
  letI := lf
  letI := lc
  letI := lp
  let f : K →+* L :=
    { toFun := fun a => x (Sum.inl a)
      map_zero' := by simpa [extensionFormula, diagramFormula] using hx (.diagram .zero)
      map_one' := by simpa [extensionFormula, diagramFormula] using hx (.diagram .one)
      map_add' := fun a b => by
        simpa [extensionFormula, diagramFormula] using hx (.diagram (.add a b))
      map_mul' := fun a b => by
        simpa [extensionFormula, diagramFormula] using hx (.diagram (.mul a b)) }
  letI : Algebra K L := f.toAlgebra
  let Y : Fin s → Fin M → L := fun i k => x (Sum.inr (i, k))
  refine ⟨L, lf, lc, lp, inferInstance, Y, ?_, ?_⟩
  · rw [algebraicIndependent_iff]
    intro p hp
    by_contra hn
    have hh := hx (.nonzero ⟨p, hn⟩)
    simp only [extensionFormula, Formula.realize_relabel] at hh
    have he : x ∘ Sum.map id (fun i => (i, j)) = Sum.elim f (fun i => Y i j) := by
      funext k
      cases k <;> rfl
    rw [he, realize_coeffNonzero] at hh
    exact hh hp
  · intro i
    have hh := hx (.fiber i)
    simp only [extensionFormula, Formula.realize_relabel] at hh
    convert hh using 1
    funext k
    rcases k with k | k | k <;> rfl

end TuranLower.PolynomialEscape
