import Submission.Proof.SliceLineClock
import Submission.Proof.SliceLineReadout
import Submission.Proof.SeedSeparator

/-! # Slicing a generic component along a given algebraic tangent

`slice_generic_component` is the combined existence theorem. `LineSlice.field`
is a `FunctionField K`, not the full Laurent-series field. In client code use
`open scoped Audit104.SliceLine` for its constant algebra and clock tower.

`LineSlice.system` has exactly the given rows over the original constant field
and `S.d` rows `X_(param j) - (s_j(0) + v_j*T)`; higher-degree auxiliary
annihilators occur only in the proof. `LineSlice.open_sheet` and
`LineSlice.isolated` are the two `SeedSeparator` interfaces. For rational
expressions use `reads_fraction`, `regular_denominator`, and `moves_fraction`.
-/
namespace Audit104.SliceLine
noncomputable section
open MvPolynomial IntermediateField SeedSeparator Audit104.Height LocalDeriv LayerWall

variable {k E K ι : Type*} [Field k] [Field E] [Field K] [Algebra k E] [Algebra k K]
  {b : ℕ} {s : Fin b → E} {j : E →ₐ[k] K} {D : Derivation k E E}

namespace LineSlice
variable (S : LineSlice s j D) (f : ι → Poly b k)
  (hP : (Ideal.span (Set.range f)).IsMinimalPrime (relations k s))

include hP in
/-- The sliced seeds solve every row, including all affine rows. -/
theorem solves (r) : aeval S.seed (S.system f r) = 0 := by
  have h := (S.isolated f hP (AlgHom.id (RatFunc K) S.field)).1 r
  rw [eval_map] at h; exact h

/-- Topological isolation in the geometric zero locus of the *whole* system. -/
theorem open_sheet {Ω : Type*} [Field Ω] [Algebra (RatFunc K) Ω] (e : S.field →ₐ[RatFunc K] Ω) :
    (fiberZariski Ω (S.system f)).IsOpen {sheetPoint _ S.seed (S.solves f hP) e} :=
  (isOpen_singleton_iff ..).mpr (S.isolated f hP e)

include hP in
/-- The isolated-sheet assertion is inhabited over every algebraically closed
receiving field over `K(T)`. This uses the proved finite dimensionality. -/
theorem exists_isolated {Ω : Type*} [Field Ω] [Algebra (RatFunc K) Ω] [IsAlgClosed Ω] :
    ∃ e : S.field →ₐ[RatFunc K] Ω, IsIsolatedRoot
      (fun r ↦ map (algebraMap (RatFunc K) Ω) (S.system f r)) (fun i ↦ e (S.seed i)) := by
  let e : S.field →ₐ[RatFunc K] Ω := IsAlgClosed.lift
  exact ⟨e,S.isolated f hP e⟩

/-- One moving rational expression suffices to recover the entire clock field
from the seed variables, even if a dependent coordinate occurs in the readout. -/
theorem generate_of_moving_fraction [CharZero k] {p q : Poly b k} (h : D (aeval s p / aeval s q) ≠ 0) :
    adjoin K (Set.range S.seed) = ⊤ := by
  apply S.generate_constants
  refine ⟨aeval (seeds k s) p / aeval (seeds k s) q, ?_⟩
  change D ((SeedField k s).val (aeval (seeds k s) p) / (SeedField k s).val (aeval (seeds k s) q)) ≠ 0
  rw [comp_aeval_apply, comp_aeval_apply]; exact h
end LineSlice

/-- **Generic line slice with a matched first jet.** No chart, unramifiedness,
place, or isolation premise. `K` can for example be an algebraic closure of `E`;
`j` specifies exactly how ordinary input values are embedded. The sheet field
`Ω` can be any extension of `K(T)`, in particular its algebraic closure. The
stronger `LineSlice.isolated` works for every such `Ω` on the same slice.
The last assertion matches all rational readouts simultaneously. -/
theorem slice_generic_component [CharZero k] [CharZero K] [IsAlgClosed K]
    (Ω : Type*) [Field Ω] [Algebra (RatFunc K) Ω] (s : Fin b → E) (f : ι → Poly b k)
    (hP : (Ideal.span (Set.range f)).IsMinimalPrime (relations k s)) {n : ℕ}
    (hn : ∀ l, (f l).totalDegree ≤ n) (j : E →ₐ[k] K) (D : Derivation k E E) :
    ∃ S : LineSlice s j D, FunctionField K S.field ∧
      adjoin (RatFunc K) (Set.range S.seed) = ⊤ ∧
      ((∃ a : SeedField k s, D (a : E) ≠ 0) → adjoin K (Set.range S.seed) = ⊤) ∧
      (∀ r, (S.system f r).totalDegree ≤ max n 1) ∧
      (∀ e : S.field →ₐ[RatFunc K] Ω, IsIsolatedRoot
        (fun r ↦ map (algebraMap (RatFunc K) Ω) (S.system f r)) (fun i ↦ e (S.seed i))) ∧
      S.place.ord (clock K S.field) = 1 ∧
      ∀ a : SeedField k s, Reads S.place (S.transport a) (j (a : E)) ∧
        Reads S.place (clockDeriv K S.field (S.transport a)) (j (D (a : E))) := by
  obtain ⟨S⟩ := exists_slice s j D
  exact ⟨S, S.functionField, S.generate, S.generate_constants, S.degree_system f hn,
    S.isolated f hP, S.ord_one, S.reads⟩

end
end Audit104.SliceLine
