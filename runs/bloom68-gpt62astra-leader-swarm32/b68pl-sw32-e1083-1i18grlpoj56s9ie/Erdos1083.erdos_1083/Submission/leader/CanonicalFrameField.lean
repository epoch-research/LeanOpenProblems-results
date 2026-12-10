import Submission.CoordinateDerivations

/-!
# A differential field of generic frame parameters

The variables of `k[I]` remain a transcendence basis in the algebraic closure of
its fraction field. In characteristic zero their coordinate derivations have
joint kernel `k` when `k` is algebraically closed. The index can be empty; no
finiteness assumption or choice of an enumeration is needed.
-/

namespace Erdos1083.CanonicalFrameField

variable (k I : Type*) [Field k]

/-- The rational function field in the frame parameters. -/
abbrev R := FractionRing (MvPolynomial I k)

/-- Its algebraic closure, with the standard scalar tower from `k`. -/
abbrev F := AlgebraicClosure (R k I)

/-- The polynomial variables, viewed in the algebraically closed frame field. -/
noncomputable def u : I → F k I :=
  algebraMap (R k I) (F k I) ∘ algebraMap (MvPolynomial I k) (R k I) ∘ MvPolynomial.X

/-- Localization and algebraic closure both preserve the transcendence basis. -/
theorem uBasis : IsTranscendenceBasis k (u k I) := by
  let : Algebra.IsAlgebraic (MvPolynomial I k) (R k I) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  exact ((IsTranscendenceBasis.mvPolynomial I k).algebraMap_comp (A := R k I)).algebraMap_comp
    (A := F k I)

theorem uIndependent : AlgebraicIndependent k (u k I) := (uBasis k I).1

/-- Real charts may use the same complex frame via the standard `ℝ → ℂ → F` tower. -/
theorem uIndependent_real : AlgebraicIndependent ℝ (u ℂ I) :=
  (uIndependent ℂ I).restrictScalars (algebraMap ℝ ℂ).injective

variable [CharZero k]

/-- One `k`-derivation for each frame parameter. -/
noncomputable def ds : I → Derivation k (F k I) (F k I) :=
  CoordinateDerivations.coordDer (uBasis k I)

@[simp] theorem ds_apply_u [DecidableEq I] (i j : I) :
    ds k I i (u k I j) = if i = j then 1 else 0 :=
  CoordinateDerivations.coordDer_apply_coord (uBasis k I) i j

/-- An element killed by every coordinate derivation comes from the constant field. -/
theorem joint_kernel [IsAlgClosed k] (x : F k I) (hx : ∀ i, ds k I i x = 0) :
    x ∈ Set.range (algebraMap k (F k I)) :=
  (CoordinateDerivations.constants_iff (uBasis k I) x).mp hx

end Erdos1083.CanonicalFrameField
