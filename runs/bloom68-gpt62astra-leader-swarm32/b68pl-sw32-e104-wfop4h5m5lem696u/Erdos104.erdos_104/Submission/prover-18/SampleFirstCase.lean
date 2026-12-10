import Submission.SampleCases
import Submission.SampleLegCarrier
import Submission.StaticObservation

/-! # The carrier alternative for the genuine retained sample

The polynomial equations from each normalized root retain the corresponding
unary coefficient field. In the two-flip case the midpoint and fourth point
are the ones supplied at the original joint mark.
-/

namespace Erdos104.StaticSeedInput.Sample
noncomputable section
open Filter SplitGerms GermSeeds SevenDegree StaticMarked RaggedScalars UnaryFlip
open scoped Erdos104.StaticFront Erdos104.SplitGerms Erdos104.RaggedScalars
variable {P : StaticFront.Sequence} (S : Sample P)
local notation "ι" => algebraMap kC LC
local notation "sv" => onPt (algebraMap S.jointBase (GermSeeds.G S.V LC)) S.static
local notation "bᵤ" => pt S.VB S.B
local notation "cᵤ" => pt S.VC S.C
local notation "aⱼ" => pt S.V (inc ∘ S.A)
local notation "cⱼ" => pt S.V (S.C ∘ S.πC)
local notation "qⱼ" => pt S.V S.Q
local notation "θ" => LPlane.sigma
local notation "θ₀" => kPlane.sigma

private theorem ordinate {I : Type} (U : Ultrafilter I) (p : I → LC × LC)
    (h : ∀ i, bar (p i).1 = (p i).2) : row U (θ ∘ Prod.fst ∘ p) = (pt U p).2 :=
  Germ.coe_eq.mpr (.of_forall h)

private theorem star_coord {I : Type} (U : Ultrafilter I) (p : I → LC × LC)
    (h : ∀ i, bar (p i).1 = (p i).2) : rowHom U bar (pt U p).1 = (pt U p).2 :=
  ordinate U p h

private theorem star_pull {I J : Type} (V : Ultrafilter J) (π : J → I) (u : GermSeeds.G (V.map π) LC) :
    rowHom V bar (pull V π u) = pull V π (rowHom (V.map π) bar u) :=
  Germ.inductionOn u fun _ ↦ rfl

/-- The exact pre-spreading alternative on the single original mark filter. -/
theorem firstCase : StaticCatalog.FirstCase (Prod.fst ∘ S.A)
    (fun n ↦ MarkRows.slot (S.sel.H n) (P.row n).b) (fun n ↦ MarkRows.slot (S.sel.H n) (P.row n).c)
    (Prod.fst ∘ S.B) (Prod.fst ∘ S.C) (Prod.fst ∘ S.Q) θ₀ θ S.V := by
  have eb := ordinate S.VB S.B S.realB
  have ec := ordinate S.VC S.C S.realC
  rcases S.classified with ⟨r,hr⟩ | ⟨r,hr⟩ | ⟨σ,τ,D⟩
  · obtain ⟨Q,hi,hd,ha,hb⟩ := S.singleB r hr
    refine Or.inl ⟨Q,hi,hd,ha,?_⟩
    rw [←eb] at hb; exact hb
  · obtain ⟨Q,hi,hd,ha,hc⟩ := S.singleC r hr
    refine Or.inr (Or.inl ⟨Q,hi,hd,ha,?_⟩)
    rw [←ec] at hc; exact hc
  · let u := other bᵤ σ
    let v := other cᵤ τ
    have eu : u.1.map θ = u.2 := D.realB.real
    have ev : v.1.map θ = v.2 := D.realC.real
    obtain ⟨r,hr⟩ := D.left
    obtain ⟨s,hs⟩ := D.right
    obtain ⟨Q,hi,hd,ha,i,h₁,h₂⟩ := S.pairB_chosen σ D.realB.nontriv r hr
    obtain ⟨R,ri,rd,ra,j,k₁,k₂⟩ := S.pairC_chosen τ D.realC.nontriv s hs
    refine Or.inr (Or.inr ⟨u.1,v.1,D.realB.moveZ.symm,D.realC.moveZ.symm,congrArg Prod.fst D.midpoint,?_,?_,?_⟩)
    · have ea := star_coord S.V (inc ∘ S.A) (fun m ↦ (bar_ground _).trans (congrArg ι (S.realA m)))
      have ey := star_coord S.V (S.C ∘ S.πC) (fun m ↦ S.realC (S.πC m))
      have eq := star_coord S.V S.Q S.realQ
      have ep : rowHom S.V bar (pull S.V S.πB u.1) = pull S.V S.πB u.2 :=
        (star_pull S.V S.πB u.1).trans (congrArg (pull S.V S.πB) D.realB.real)
      change (aⱼ.1+cⱼ.1-pull S.V S.πB u.1-qⱼ.1) *
        (rowHom S.V bar (aⱼ.1+cⱼ.1-pull S.V S.πB u.1-qⱼ.1)) = 1
      rw [map_sub,map_sub,map_add,ea,ey,ep,eq]
      exact D.fourth
    · change evalPair Q bᵤ.1 (ChartSeedCarrier.menu bᵤ.1 bᵤ.2 u.1 u.2 i) = 0 at h₁
      change evalPair Q u.1 (ChartSeedCarrier.menu u.1 u.2 bᵤ.1 bᵤ.2 i) = 0 at h₂
      rw [←eb,←eu] at h₁ h₂
      exact ⟨Q,hi,hd,ha,i,h₁,h₂⟩
    · change evalPair R cᵤ.1 (ChartSeedCarrier.menu cᵤ.1 cᵤ.2 v.1 v.2 j) = 0 at k₁
      change evalPair R v.1 (ChartSeedCarrier.menu v.1 v.2 cᵤ.1 cᵤ.2 j) = 0 at k₂
      rw [←ec,←ev] at k₁ k₂
      exact ⟨R,ri,rd,ra,j,k₁,k₂⟩

end
end Erdos104.StaticSeedInput.Sample
