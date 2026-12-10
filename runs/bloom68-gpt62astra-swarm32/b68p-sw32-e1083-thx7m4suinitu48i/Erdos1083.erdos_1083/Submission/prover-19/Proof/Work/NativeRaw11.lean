import Submission.Proof.Work.SplitRoot32
import Submission.Proof.Work.RQEUniversal
import Submission.Proof.Work.PositiveScreenTypes11

/-! # Native ranked split masks, with both original label rosters retained -/
noncomputable section
namespace Erdos1083.NativeRaw11
open PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32
open scoped Classical

/-- A raw support need not be clean or regular. Refinement/restriction happens
before the common traces are remeasured on a retained patch. The support rank
budget is the sum of the two *actual* real projection dimensions. -/
structure Node {d e f L : ℕ} (r fmt : ℕ) (i : SplitInput RealCanon d e f L)
    (E : Finset ((splitFamily RealCanon d e f L).Pair i)) where
  X : Finset (Space i.A.V)
  Y : Finset (Space i.A.V)
  δ : ℕ
  θ : ℕ
  hδ : δ ≤ 1
  hθ : θ ≤ 1
  T : Charts i X Y δ θ
  S : Set (SplitEndpoint32.Pt (width d (e+δ)))
  V : Set (SplitEndpoint32.Pt (width d (f+θ)))
  red_sub : S ⊆ T.redRoot
  blue_sub : V ⊆ T.blueRoot
  red_fmt : RQE.HasFormat (RingHom.id ℝ) S fmt
  blue_fmt : RQE.HasFormat (RingHom.id ℝ) V fmt
  ends : E ⊆ X ×ˢ Y
  sites : ∀ z ∈ E, T.rx z.1 ∈ S ∧ T.by' z.2 ∈ V
  ranks : RealRank.dim S + RealRank.dim V ≤ r

/-- The recurrence predicate on original-label masks of the actual split family. -/
abbrev Mask (d e f L r : ℕ) : PositiveScreenFold11.SourceMask (splitFamily RealCanon d e f L) :=
  fun fmt i E => Nonempty (Node r fmt i E)

end Erdos1083.NativeRaw11
