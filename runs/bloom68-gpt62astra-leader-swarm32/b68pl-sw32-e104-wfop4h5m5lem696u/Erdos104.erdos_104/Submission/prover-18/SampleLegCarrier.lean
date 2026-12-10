import Submission.StaticSeedPair
import Submission.LegCarrier

/-! # Normalized root-to-carrier equations for a genuine retained sample

The static tuple is the image of `S.static` from the shared joint seed field.
The polynomial's field, by contrast, depends on which unary leg is used.
The paired outputs keep the caller's automorphism and the same menu index for
both conjugate equations. There is no choice of row representatives here.
-/

namespace Erdos104.StaticSeedInput.Sample
noncomputable section
open Filter SplitGerms GermSeeds SevenDegree StaticSeeds PairedSeeds UnaryFlip
open RaggedScalars Polynomial StaticMarked
open scoped Erdos104.StaticFront Erdos104.SplitGerms Erdos104.RaggedScalars

variable {P : StaticFront.Sequence} (S : Sample P)
local notation "ι" => algebraMap kC LC
local notation "J" => GermSeeds.G S.V LC
local notation "sv" => onPt (algebraMap S.jointBase J) S.static
local notation "bᵤ" => pt S.VB S.B
local notation "cᵤ" => pt S.VC S.C
local notation "bⱼ" => pt S.V (S.B ∘ S.πB)
local notation "cⱼ" => pt S.V (S.C ∘ S.πC)
local notation "Oᴮ" => small (S.V.map S.πB) (fun _ ↦ RingHom.fieldRange ι)
local notation "Oᶜ" => small (S.V.map S.πC) (fun _ ↦ RingHom.fieldRange ι)

private theorem trans_of_off {I : Type} (U : Ultrafilter I) (p : I → LC × LC)
    (h : ∀ i, (p i).1 ∉ (ι).fieldRange) : ∀ᶠ i in U, Transcendental kC (p i).1 :=
  .of_forall fun i ↦ (transcendental_iff_outside _).mpr (h i)

private theorem avoid_ground {I : Type} (π : S.Mark → I)
    (h : ∀ f : I → LC, ¬∀ᶠ m in S.V, ι (S.A m).1 = f (π m)) :
    ∀ r : I → kC, ¬∀ᶠ m in S.V, (S.A m).1 = r (π m) :=
  fun r hr ↦ h (ι ∘ r) (hr.mono fun _ he ↦ congrArg ι he)

/-- A single square in the actual joint B-site extension. -/
theorem singleB (u : fieldOf S.jointBase bⱼ)
    (hu : (u : J)^2 = disc sv.1 sv.2 bⱼ.1 bⱼ.2) :
    ∃ Q : Oᴮ[X][X], Irreducible Q ∧ Q.natDegree ≤ 1 ∧
      evalPair Q sv.1 sv.2 = 0 ∧ evalPair Q bᵤ.1 bᵤ.2 = 0 :=
  LegCarrier.single S.V S.πB Sigma.fst Sigma.fst S.bs S.cs S.B S.A rfl
    (trans_of_off S.VB S.B S.movingB) (S.avoid_ground S.πB S.avoidB) u hu

/-- A single square in the actual joint C-site extension. -/
theorem singleC (u : fieldOf S.jointBase cⱼ)
    (hu : (u : J)^2 = disc sv.1 sv.2 cⱼ.1 cⱼ.2) :
    ∃ Q : Oᶜ[X][X], Irreducible Q ∧ Q.natDegree ≤ 1 ∧
      evalPair Q sv.1 sv.2 = 0 ∧ evalPair Q cᵤ.1 cᵤ.2 = 0 :=
  LegCarrier.single S.V S.πC Sigma.fst Sigma.fst S.bs S.cs S.C S.A rfl
    (trans_of_off S.VC S.C S.movingC) (S.avoid_ground S.πC S.avoidC) u hu

/-- Conjugation on the actual unary germ preserves the literal seed field;
thus a nonidentity automorphism moves each coordinate of this real split site. -/
private theorem other_spec {I : Type} (U : Ultrafilter I) (n : I → ℕ) (p : I → LC × LC)
    (hp : ∀ i, bar (p i).1 = (p i).2) (quad : QuadraticAtMost (S.seeds U n) (pt U p))
    (σ : Gal(fieldOf (S.seeds U n) (pt U p) / S.seeds U n)) (hσ : σ ≠ 1) :
    let op := other (pt U p) σ
    rowHom U bar op.1 = op.2 ∧ op.1 ≠ (pt U p).1 ∧ op.2 ≠ (pt U p).2 := by
  let _ : Algebra (GermSeeds.G U kC) (GermSeeds.G U LC) := (rowHom U ι).toAlgebra
  let t := germStar U starOver
  let bs := atRows n S.bs
  let cs := atRows n S.cs
  have hb (j) := germ_real U starOver (bs j) (.of_forall fun i ↦ S.realSeedB (n i) j)
  have hc (j) := germ_real U starOver (cs j) (.of_forall fun i ↦ S.realSeedC (n i) j)
  let t' := t.asBase (seed U ι bs cs) (t.stable_seed (pt U ∘ bs) (pt U ∘ cs) hb hc)
  exact real_other t' _ (germ_real U starOver p (.of_forall hp)) quad σ hσ

theorem otherB_spec (σ : Gal(fieldOf S.leftBase bᵤ / S.leftBase)) (hσ : σ ≠ 1) :
    let op := other bᵤ σ
    rowHom S.VB bar op.1 = op.2 ∧ op.1 ≠ bᵤ.1 ∧ op.2 ≠ bᵤ.2 :=
  S.other_spec S.VB Sigma.fst S.B S.realB S.legs.1.unary_degree σ hσ

theorem otherC_spec (σ : Gal(fieldOf S.rightBase cᵤ / S.rightBase)) (hσ : σ ≠ 1) :
    let op := other cᵤ σ
    rowHom S.VC bar op.1 = op.2 ∧ op.1 ≠ cᵤ.1 ∧ op.2 ≠ cᵤ.2 :=
  S.other_spec S.VC Sigma.fst S.C S.realC S.legs.2.unary_degree σ hσ

/-- The B product square is in the common joint seed field. Its second factor
uses exactly the pull of the given unary conjugate. -/
theorem pairB_chosen (σ : Gal(fieldOf S.leftBase bᵤ / S.leftBase)) (hσ : σ ≠ 1)
    (u : S.jointBase) (hu : let op := onPt (pull S.V S.πB) (other bᵤ σ)
      (u : J)^2 = disc sv.1 sv.2 bⱼ.1 bⱼ.2 * disc sv.1 sv.2 op.1 op.2) :
    ∃ Q : Oᴮ[X][X], Irreducible Q ∧ Q.natDegree ≤ 3 ∧ evalPair Q sv.1 sv.2 = 0 ∧
      ∃ i : Fin 3, let op := other bᵤ σ
        evalPair Q bᵤ.1 (ChartSeedCarrier.menu bᵤ.1 bᵤ.2 op.1 op.2 i) = 0 ∧
        evalPair Q op.1 (ChartSeedCarrier.menu op.1 op.2 bᵤ.1 bᵤ.2 i) = 0 :=
  LegCarrier.pair_chosen S.V S.πB Sigma.fst Sigma.fst S.bs S.cs S.B S.A rfl
    (trans_of_off S.VB S.B S.movingB) (S.avoid_ground S.πB S.avoidB)
    σ S.legs.1.unary_degree (S.otherB_spec σ hσ).2.1 u hu

/-- C uses its own unary coefficients and automorphism over the very same
joint seed field and at the same static point. -/
theorem pairC_chosen (σ : Gal(fieldOf S.rightBase cᵤ / S.rightBase)) (hσ : σ ≠ 1)
    (u : S.jointBase) (hu : let op := onPt (pull S.V S.πC) (other cᵤ σ)
      (u : J)^2 = disc sv.1 sv.2 cⱼ.1 cⱼ.2 * disc sv.1 sv.2 op.1 op.2) :
    ∃ Q : Oᶜ[X][X], Irreducible Q ∧ Q.natDegree ≤ 3 ∧ evalPair Q sv.1 sv.2 = 0 ∧
      ∃ i : Fin 3, let op := other cᵤ σ
        evalPair Q cᵤ.1 (ChartSeedCarrier.menu cᵤ.1 cᵤ.2 op.1 op.2 i) = 0 ∧
        evalPair Q op.1 (ChartSeedCarrier.menu op.1 op.2 cᵤ.1 cᵤ.2 i) = 0 :=
  LegCarrier.pair_chosen S.V S.πC Sigma.fst Sigma.fst S.bs S.cs S.C S.A rfl
    (trans_of_off S.VC S.C S.movingC) (S.avoid_ground S.πC S.avoidC)
    σ S.legs.2.unary_degree (S.otherC_spec σ hσ).2.1 u hu

end
end Erdos104.StaticSeedInput.Sample
