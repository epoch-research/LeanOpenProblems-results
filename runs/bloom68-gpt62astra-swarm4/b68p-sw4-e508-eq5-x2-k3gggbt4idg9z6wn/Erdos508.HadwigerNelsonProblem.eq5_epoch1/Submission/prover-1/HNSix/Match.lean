import Submission.HNSix.MatchProject
import Submission.HNSix.MatchTriple

/-! # Local matching elimination for a regular closed five-cover

The angular obstruction is imported as a checked theorem. All its input,
including the absence of circular triple arcs, follows from `IsFiveCover`
and a supposed `HasMatch`. No global trace, measurability, packing or
plane-degree hypothesis occurs in the public result.
-/
namespace HNSix
open Set Metric

lemma IsFiveCover.reindex {F : Hue → Set ℂ} (hF : IsFiveCover F) (e : Equiv.Perm Hue) : IsFiveCover (F ∘ e) := by
  refine ⟨fun i => hF.1 (e i),?_,fun i => hF.2.2 (e i)⟩
  intro z
  obtain ⟨j,hj⟩ := hF.2.1 z
  exact ⟨e.symm j,by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hj⟩

lemma weak_reindex {F : Hue → Set ℂ} {x : ℂ} (e : Equiv.Perm Hue) (i j : Hue) :
    Weak (F ∘ e) x i j ↔ Weak F x (e i) (e j) := by
  constructor
  · rintro ⟨hne,hi,hj,y,hy,h⟩
    refine ⟨e.injective.ne hne,hi,hj,y,hy,?_⟩
    intro k hk
    obtain ⟨l,rfl⟩ := e.surjective k
    exact (h l hk).imp (congrArg e) (congrArg e)
  · rintro ⟨hne,hi,hj,y,hy,h⟩
    exact ⟨fun he => hne (congrArg e he),hi,hj,y,hy,fun k hk => (h (e k) hk).imp (fun he => e.injective he) (fun he => e.injective he)⟩

/-- **Local matching elimination.** An exact fourfold with precisely two
    disjoint weak diagonals is impossible in any regular closed five-cover. -/
theorem not_hasMatch {F : Hue → Set ℂ} (hF : IsFiveCover F) (x : ℂ) : ¬ HasMatch F x := by
  rintro ⟨e,hc,hw⟩
  have H : MatchGeom.Named (F ∘ e) x := ⟨hc,fun i j => (weak_reindex e i j).trans (hw i j)⟩
  have hG := hF.reindex e
  obtain ⟨u,a,ha₀,ha₃,hsep⟩ := MatchGeom.separated_coloring hG H (MatchGeom.noTripleArcAt hG x)
  exact Angular.impossible _ u a ha₀ ha₃ hsep

end HNSix
