import Submission.Lower.Generic.Copies
import Submission.Lower.Generic.Points
import Submission.Lower.Generic.Constraints

/-!
# Generic coefficients have finite rooted-copy fibers

Assuming an infinite fiber, choose `s = b*r+1` points with `s` coordinates
independent jointly with all coefficients. Let their union have `v` nonroots
and `e` edges. Full-rank edge evaluation and pivot elimination give
`s + a*e ≤ b*r + b*v`; union balance gives `b*v ≤ a*e`, a contradiction.
The argument is valid for cyclic balanced graphs as well as trees.
-/

noncomputable section

namespace Submission.Lower.Generic

open Erdos571.Rooted MvPolynomial
open Submission.Lower.Geometry Submission.Lower.Geometry.Presentation
open scoped BigOperators

variable (F : Graph) (color : F.Bicoloring)

/-- The central generic-finiteness theorem, proved in a single algebraically
closed field with enough transcendental elements. No finite-fiber assumption,
dimension theorem, or point-count estimate is an input. -/
theorem finite_fiber_in_rich_field (hbal : F.Balanced)
    {K : Type*} [Field K] [Algebra (ZMod 2) K] [IsAlgClosed K]
    (u : ℕ → K) (hu : AlgebraicIndependent (ZMod 2) u)
    (coeff : Coeff F → K) (hc : AlgebraicIndependent (ZMod 2) coeff)
    (root : RootCoord F → K) :
    ((fixedPresentation F color).fiber (Sum.elim coeff root)).Finite := by
  classical
  by_contra hinf
  obtain ⟨x, j, hx, hcx⟩ := exists_independent_fiber_points
    (fixedPresentation F color) (Sum.elim coeff root) hinf coeff hc u hu (sampleSize F)
  let f : Fin (sampleSize F) → F.Vertex → HostVertex F (K := K) :=
    fun i => hostVertex F color root (x i)
  have hf (i : Fin (sampleSize F)) : Function.Injective (f i) :=
    ((mem_fixed_fiber F color coeff root (x i)).mp (hx i)).2
  have hr (i l : Fin (sampleSize F)) (r : F.Root) : f i (.inl r) = f l (.inl r) := rfl
  let vs := nonrootUnion F f Finset.univ
  let es := edgeUnion F color f Finset.univ
  have hb : F.b * vs.card ≤ F.a * es.card :=
    union_balance F color hbal f hf hr Finset.univ
  let vertices : RootCoord F ⊕ (vs × Fin F.b) → K :=
    Sum.elim root fun vj => vj.1.val.2 vj.2
  let L := IntermediateField.adjoin (ZMod 2) (Set.range vertices)
  have hvertex (i : Fin (sampleSize F)) (v : F.Vertex) (l : Fin F.b) :
      (f i v).2 l ∈ L := by
    cases v with
    | inl r =>
      exact IntermediateField.subset_adjoin (ZMod 2) _ ⟨Sum.inl (r, l), rfl⟩
    | inr n =>
      have hn : f i (.inr n) ∈ vs :=
        (mem_nonrootUnion F f Finset.univ _).mpr ⟨i, Finset.mem_univ _, n, rfl⟩
      exact IntermediateField.subset_adjoin (ZMod 2) _
        ⟨Sum.inr (⟨f i (.inr n), hn⟩, l), rfl⟩
  have hedge (e : es) (l : EndpointCoord F) : edgeTuple F e.val l ∈ L := by
    obtain ⟨i, _, g, hg⟩ := (mem_edgeUnion F color f Finset.univ e.val).mp e.property
    rw [← hg, edgeTuple_copyEdge]
    exact hvertex i _ _
  let points : es → EndpointCoord F → L := fun e l => ⟨edgeTuple F e.val l, hedge e l⟩
  have hpoints : Function.Injective points := by
    intro e g h
    apply Subtype.ext
    apply edgeTuple_inj F (edgeUnion_parts F color root x Finset.univ e)
      (edgeUnion_parts F color root x Finset.univ g)
    funext l
    exact congrArg Subtype.val (congrFun h l)
  have hedges : es.card ≤ sampleSize F * F.b := by
    simpa using card_edgeUnion_le F color f Finset.univ
  have hd : Fintype.card es - 1 ≤ degree F := by
    rw [Fintype.card_coe]
    exact (Nat.sub_le _ _).trans hedges
  have hw (i : Fin (sampleSize F)) : x i (j i) ∈ L :=
    hvertex i (.inr (j i).1) (j i).2
  have heq (i : Fin F.a) (e : es) :
      ∑ m : Monomial F, coeff (i, m) *
        ∏ l : EndpointCoord F, (points e l : K) ^ (m l).val = 0 := by
    obtain ⟨z, _, g, hg⟩ := (mem_edgeUnion F color f Finset.univ e.val).mp e.property
    change polynomialValue F coeff i (edgeTuple F e.val) = 0
    rw [← hg]
    have h := ((mem_fixed_fiber F color coeff root (x z)).mp (hx z)).1 i g
    simpa only [polynomialValue, edgeTuple_copyEdge] using h
  have hbound := independent_excess_le vertices points hpoints hd coeff
    (fun i => x i (j i)) hcx hw heq
  simp only [Fintype.card_fin, Fintype.card_coe, Fintype.card_sum,
    RootCoord, Fintype.card_prod] at hbound
  change sampleSize F + F.a * es.card ≤ F.r * F.b + vs.card * F.b at hbound
  unfold sampleSize at hbound
  nlinarith

/-- An explicit algebraically closed ambient field containing both generic
coefficients and countably many independent elements. -/
abbrev RichGenericField := GenericField (ZMod 2) (Coeff F ⊕ ℕ)

/-- The coefficient block of the rich generic field. -/
def richCoefficients : Coeff F → RichGenericField F :=
  genericCoefficients (ZMod 2) (Coeff F ⊕ ℕ) ∘ Sum.inl

theorem richCoefficients_independent : AlgebraicIndependent (ZMod 2) (richCoefficients F) :=
  (genericCoefficients_independent (ZMod 2) (Coeff F ⊕ ℕ)).comp _ Sum.inl_injective

/-- All root assignments have finite fibers at the explicit generic tuple. -/
theorem rich_generic_fibers_finite (hbal : F.Balanced) (root : RootCoord F → RichGenericField F) :
    ((fixedPresentation F color).fiber (Sum.elim (richCoefficients F) root)).Finite :=
  finite_fiber_in_rich_field F color hbal
    (genericCoefficients (ZMod 2) (Coeff F ⊕ ℕ) ∘ Sum.inr)
    ((genericCoefficients_independent (ZMod 2) (Coeff F ⊕ ℕ)).comp _ Sum.inr_injective)
    (richCoefficients F) (richCoefficients_independent F) root

/-- **Graph-specific elimination theorem.** Balancedness has now supplied the
previously missing generic-finiteness input to the completed geometry bridge. -/
theorem exists_exceptional (hbal : F.Balanced) :
    ∃ h : MvPolynomial (Coeff F) (ZMod 2), (fixedPresentation F color).Exceptional h :=
  (fixedPresentation F color).exists_exceptional_of_generic_finite
    (richCoefficients F) (richCoefficients_independent F)
    (rich_generic_fibers_finite F color hbal)

/-- Generic fibers are finite for **every** independent coefficient tuple,
not only the particular rich tuple used in the proof. This even holds over
fields that are not algebraically closed. -/
theorem generic_fibers_finite (hbal : F.Balanced)
    {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (coeff : Coeff F → K) (hc : AlgebraicIndependent (ZMod 2) coeff)
    (root : RootCoord F → K) :
    ((fixedPresentation F color).fiber (Sum.elim coeff root)).Finite ∧
      ((fixedPresentation F color).fiber (Sum.elim coeff root)).ncard ≤
        (fixedPresentation F color).finiteBound := by
  obtain ⟨h, hh⟩ := exists_exceptional F color hbal
  apply hh.fiber coeff _ root
  intro heval
  apply hh.1
  exact (algebraicIndependent_iff_injective_aeval.mp hc) (heval.trans (map_zero _).symm)

/-- The canonical finite-transcendence-degree generic field also has finite
rooted fibers. The rich field is only an internal device for proving this. -/
theorem canonical_generic_fibers_finite (hbal : F.Balanced)
    (root : RootCoord F → GenericField (ZMod 2) (Coeff F)) :
    ((fixedPresentation F color).fiber
      (Sum.elim (genericCoefficients (ZMod 2) (Coeff F)) root)).Finite :=
  (generic_fibers_finite F color hbal _
    (genericCoefficients_independent (ZMod 2) (Coeff F)) root).1

/-- **Uniform bound outside a nonzero coefficient polynomial**, simultaneously
for every root assignment and every characteristic-two extension field,
including finite fields. Neither the polynomial nor the bound depends on the
specialization field, coefficients, or roots. -/
theorem exists_uniform_bound (hbal : F.Balanced) :
    ∃ U : ℕ, ∃ h : MvPolynomial (Coeff F) (ZMod 2), h ≠ 0 ∧
      ∀ (K : Type*) [Field K] [Algebra (ZMod 2) K] (coeff : Coeff F → K),
        aeval coeff h ≠ 0 → ∀ root : RootCoord F → K,
          ((fixedPresentation F color).fiber (Sum.elim coeff root)).Finite ∧
          ((fixedPresentation F color).fiber (Sum.elim coeff root)).ncard ≤ U := by
  obtain ⟨h, hh⟩ := exists_exceptional F color hbal
  exact ⟨(fixedPresentation F color).finiteBound, h, hh.1,
    fun K _ _ coeff hcoeff root => hh.fiber coeff hcoeff root⟩

end Submission.Lower.Generic
