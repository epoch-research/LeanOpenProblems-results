import Submission.Lower.Geometry.Projection
import Submission.Lower.Geometry.Line

/-!
# Uniform bounds for finite geometric fibers

Project to each fiber coordinate, apply the univariate root bound to the fixed
Chevalley presentation, and multiply.  The bound depends only on the original
presentation, not on the extension field or on the parameter values.
-/

noncomputable section

namespace Submission.Lower.Geometry

open MvPolynomial PrimeSpectrum
open scoped BigOperators

variable {k K P X : Type*} [CommRing k] [Field K] [Algebra k K]

/-- Specialize all parameter variables, leaving the `none` variable free. -/
def linePolynomial (p : MvPolynomial (Option P) k) (a : P → K) : Polynomial K :=
  Polynomial.map (aeval a).toRingHom (optionEquivLeft k P p)

@[simp] theorem eval_linePolynomial (p : MvPolynomial (Option P) k) (a : P → K) (z : K) :
    (linePolynomial p a).eval z = aeval (fun o => o.elim z a) p := by
  have h : (Polynomial.eval₂RingHom (aeval a).toRingHom z).comp
      (optionEquivLeft k P).toRingHom = (aeval (fun o => o.elim z a)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp
  simpa [linePolynomial, Polynomial.eval_map] using DFunLike.congr_fun h p

theorem natDegree_linePolynomial_le (p : MvPolynomial (Option P) k) (a : P → K) :
    (linePolynomial p a).natDegree ≤ p.degreeOf none := by
  exact (Polynomial.natDegree_map_le).trans_eq (natDegree_optionEquivLeft k p)

namespace Presentation

/-- The parameter fiber of a fixed constructible family. -/
def fiber (S : Presentation k (P ⊕ X)) (a : P → K) : Set (X → K) :=
  {x | S.Realize (Sum.elim a x)}

@[simp] theorem mem_fiber (S : Presentation k (P ⊕ X)) (a : P → K) (x : X → K) :
    x ∈ S.fiber a ↔ S.Realize (Sum.elim a x) := Iff.rfl

/-- A fixed bound for a constructible subset of the parameterized affine line. -/
def lineBound (S : Presentation k (Option P)) : ℕ :=
  ∑ C : S, ∑ i, (C.val.g i).degreeOf none

/-- Finiteness of a line fiber bounds its cardinality by the original degrees,
before parameters or the extension field are chosen. -/
theorem ncard_line_le [Infinite K] (S : Presentation k (Option P)) (a : P → K)
    (hfin : {z : K | S.Realize (fun o => o.elim z a)}.Finite) :
    {z : K | S.Realize (fun o => o.elim z a)}.ncard ≤ S.lineBound := by
  classical
  let f : S → Polynomial K := fun C => linePolynomial C.val.f a
  let g : (C : S) → Fin C.val.n → Polynomial K := fun C i => linePolynomial (C.val.g i) a
  have heq : {z : K | S.Realize (fun o => o.elim z a)} =
      ⋃ C : S, basicLineSet (f C) (g C) := by
    ext z
    simp only [Set.mem_ofPred_eq, realize_iff, Set.mem_iUnion,
      basicLineSet, f, g, eval_linePolynomial]
    exact ⟨fun ⟨C, hC, h⟩ => ⟨⟨C, hC⟩, h⟩,
      fun ⟨C, h⟩ => ⟨C.val, C.property, h⟩⟩
  rw [heq] at hfin ⊢
  calc
    _ ≤ ∑ C : S, ∑ i, (g C i).natDegree :=
      ncard_constructibleLine_union_le (fun C : S => C.val.n) f g hfin
    _ ≤ S.lineBound := Finset.sum_le_sum fun C _ =>
      Finset.sum_le_sum fun i _ => natDegree_linePolynomial_le _ _

/-- Keep the parameters and one selected fiber coordinate. -/
def coordinateMap (i : X) : Option P → P ⊕ X := fun o => o.elim (Sum.inr i) Sum.inl

section Uniform

variable [IsNoetherianRing k] [Finite P] [Fintype X]

/-- The universal finite-fiber bound for this fixed family. -/
def finiteBound (S : Presentation k (P ⊕ X)) : ℕ :=
  ∏ i : X, (S.project (coordinateMap i)).lineBound

/-- The geometric interpretation of a one-coordinate projection. -/
theorem realize_coordinate_project [IsAlgClosed K]
    (S : Presentation k (P ⊕ X)) (a : P → K) (i : X) (z : K) :
    (S.project (coordinateMap i)).Realize (fun o => o.elim z a) ↔
      z ∈ (fun x : X → K => x i) '' S.fiber a := by
  rw [realize_project]
  constructor
  · rintro ⟨y, hy, hya⟩
    have ha (p : P) : y (Sum.inl p) = a p := congrFun hya (some p)
    have hz : y (Sum.inr i) = z := congrFun hya none
    refine ⟨fun j => y (Sum.inr j), ?_, hz⟩
    have heq : Sum.elim a (fun j => y (Sum.inr j)) = y := by
      funext v
      cases v with
      | inl p => exact (ha p).symm
      | inr j => rfl
    simpa only [mem_fiber, heq] using hy
  · rintro ⟨x, hx, hxi⟩
    refine ⟨Sum.elim a x, hx, ?_⟩
    funext o
    cases o <;> simp [coordinateMap, hxi]

/-- **Uniform finiteness:** every finite geometric fiber of a fixed polynomial
family has at most `finiteBound` points.  There is no bound on the parameters,
and the same natural number works over every algebraically closed extension. -/
theorem ncard_fiber_le [IsAlgClosed K]
    (S : Presentation k (P ⊕ X)) (a : P → K) (hfin : (S.fiber a).Finite) :
    (S.fiber a).ncard ≤ S.finiteBound := by
  classical
  let t : X → Set K := fun i => (fun x : X → K => x i) '' S.fiber a
  have ht (i : X) : (t i).Finite := hfin.image _
  have hcard (i : X) : (t i).ncard ≤ (S.project (coordinateMap i)).lineBound := by
    have heq : t i = {z : K | (S.project (coordinateMap i)).Realize (fun o => o.elim z a)} := by
      ext z
      exact (realize_coordinate_project S a i z).symm
    have hfi := ht i
    rw [heq] at hfi ⊢
    exact ncard_line_le _ a hfi
  let (i : X) : Fintype (t i) := (ht i).fintype
  let F : S.fiber a → ∀ i : X, t i := fun x i => ⟨x.val i, x.val, x.property, rfl⟩
  have hinj : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  calc
    (S.fiber a).ncard ≤ ∏ i : X, (t i).ncard := by
      simpa only [Nat.card_coe_set_eq, Nat.card_pi] using
        Nat.card_le_card_of_injective F hinj
    _ ≤ S.finiteBound := Finset.prod_le_prod' fun i _ => hcard i

end Uniform

end Presentation

end Submission.Lower.Geometry
