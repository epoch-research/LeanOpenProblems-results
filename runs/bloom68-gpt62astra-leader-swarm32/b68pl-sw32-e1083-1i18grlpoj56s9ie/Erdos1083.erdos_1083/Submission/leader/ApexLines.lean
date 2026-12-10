import Mathlib

/-! # Testing forbidden directions on rational lines -/

noncomputable section
namespace Erdos1083.PencilDegree

open Polynomial IntermediateField

variable {K : Type*} [Field K] {d : ℕ}

theorem trdeg_ratFunc (K : Type*) [Field K] : Algebra.trdeg K (RatFunc K) = 1 := by
  have hloc : Algebra.IsAlgebraic K[X] (RatFunc K) := IsLocalization.isAlgebraic (M := nonZeroDivisors _) _
  rw [← trdeg_add_eq K K[X], trdeg_eq_zero_iff.mpr hloc, add_zero, Polynomial.trdeg_of_isDomain]

/-- Generic point of the line through zero in the prescribed direction. -/
def lineTuple (v : Fin d → K) : Fin d → RatFunc K :=
  fun i ↦ v i • RatFunc.X

theorem lineTuple_generates {v : Fin d → K} (hv : v ≠ 0) :
    IntermediateField.adjoin K (Set.range (lineTuple v)) = ⊤ := by
  let A := IntermediateField.adjoin K (Set.range (lineTuple v))
  suffices hX : (RatFunc.X : RatFunc K) ∈ A by
    have hle : K⟮(RatFunc.X : RatFunc K)⟯ ≤ A := adjoin_simple_le_iff.mpr hX
    rw [RatFunc.adjoin_X] at hle
    exact top_unique hle
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  have hmem : v i • (RatFunc.X : RatFunc K) ∈ A :=
    IntermediateField.subset_adjoin K _ ⟨i,rfl⟩
  simpa only [inv_smul_smul₀ hi] using A.smul_mem hmem (x := (v i)⁻¹)

theorem linear_lineTuple (c v : Fin d → K) :
    ∑ i, c i • lineTuple v i = (∑ i, c i * v i) • (RatFunc.X : RatFunc K) := by
  simp only [lineTuple, smul_smul, Finset.sum_smul]

end Erdos1083.PencilDegree

namespace Erdos1083.PencilDegree

open Polynomial IntermediateField

universe u
variable (K : Type u) [Field K] {J N : Type*} (F : J → Type u) [fl : ∀ j, Field (F j)]
    [al : ∀ j, Algebra K (F j)] {d : ℕ}

/-- Add one copy of the rational function field per forbidden direction. -/
def lineFamily (i : J ⊕ N) : Type u := Sum.elim F (fun _ ↦ RatFunc K) i

instance joinedField (i : J ⊕ N) : Field (lineFamily K F i) := match i with
  | .inl j => fl j
  | .inr _ => inferInstanceAs (Field (RatFunc K))

instance joinedAlgebra (i : J ⊕ N) : Algebra K (lineFamily K F i) := match i with
  | .inl j => al j
  | .inr _ => inferInstanceAs (Algebra K (RatFunc K))

def joinedTuples (x : ∀ j, Fin d → F j) (v : N → Fin d → K) (i : J ⊕ N) :
    Fin d → lineFamily K F i := match i with
  | .inl j => x j
  | .inr l => lineTuple (v l)

theorem joined_gen (x : ∀ j, Fin d → F j) (v : N → Fin d → K)
    (hx : ∀ j, adjoin K (Set.range (x j)) = ⊤) (hv : ∀ l, v l ≠ 0) :
    ∀ i, adjoin K (Set.range (joinedTuples K F x v i)) = ⊤
  | .inl j => hx j
  | .inr l => lineTuple_generates (hv l)

theorem joined_dim (h : ∀ j, Algebra.trdeg K (F j) = 1) :
    ∀ i : J ⊕ N, Algebra.trdeg K (lineFamily K F i) = 1
  | .inl j => h j
  | .inr _ => trdeg_ratFunc K

end Erdos1083.PencilDegree
