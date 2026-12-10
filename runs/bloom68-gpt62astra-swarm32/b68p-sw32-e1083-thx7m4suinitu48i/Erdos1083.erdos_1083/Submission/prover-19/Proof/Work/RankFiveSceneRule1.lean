import Submission.Proof.Work.RankFiveMenu1
import Submission.Proof.Work.RankFiveRule1
import Submission.Proof.Work.RankFivePatch1
import Submission.Proof.Work.RankFiveNative1

/-! # Assemble a true rank-five scene and pay the whole secondary row mask

The single input menu to `of_five` is literally the body of Jet31's verified
`five_joint` conclusion; the native regular rule has no scene, cut-rank, tangent,
homogenization, extremal cardinality, or core-classification premises. -/

namespace Erdos1083.RankFiveRule1
open PolarClaims5 PolarForest32 QuadraticMap SplitRoot32 RankFiveNative1 ConedPatch17
open scoped Classical

noncomputable def degree (D d e : ℕ) := blockJetDegree (width d) (height d e - 1) D
noncomputable def probe (D d e : ℕ) := blockProjDegree (width d) (height d e - 1) D

theorem of_five {D d e : ℕ} {ε : ℝ} (he : 2 ≤ d-e) (hepos : 0 < e)
    (menu : Menu (degree D d e) (probe D d e) d e ε) :
    ∃ C : ℝ, 0 < C ∧ Rule D d e ε C := by
  classical
  obtain ⟨C,hC,pay⟩ := menu
  refine ⟨C,hC,?_⟩
  intro L i X Y T E s K _ b ν hb hs hh mask ends root point high
  let g := RankFiveNative1.native T E s he hepos mask ends root
    (fun v hv => by obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv; exact point p hp)
    (fun U hU => by obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hU; exact high p hp)
  obtain ⟨J⟩ := RankFivePatch1.scene (AmbientForm i.A) g.symm g.nondeg (chartEquiv T)
    (rows E) (cols E) g.dim g.nonflat g.hm g.hH g.dimCut g.hrr s b ν hb hs hh g.high
    (fun c ↦ T.by' c.val) (fun c ↦ g.point c.val c.property) g.hx g.hq
  exact pay L i (Option (Fin (width d))) (rows E) (cols E) J E mask g.ends

end Erdos1083.RankFiveRule1
