import Submission.Core
import Submission.RepairCombine

/-!
# Three-colorability from exponentially buffered local cuts

The stronger localized repair statement is proved by induction on the number of
monochromatic edges in an arbitrary binary labeling. Separated compact clusters
are repaired using independent separators in error-free annuli. The induction
controls the support of every recursive third-color use, which makes the
separator gluing valid.
-/

open SimpleGraph
namespace E74
universe u

namespace Repair

/-- Every binary coloring admits a proper three-color repair supported in the
`16^t`-neighborhood of its `t` error edges. -/
theorem localized_of_localSmall {V : Type u} [Fintype V] (G : SimpleGraph V)
    (h : LocalSmall G) (c : V → Bool) : Localized G c := by
  classical
  suffices hmain : ∀ n : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V)
      (c : V → Bool), (badEdges G c).card = n → LocalSmall G → Localized G c by
    exact hmain _ V G c rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G c hcard hlocal
    have hF : ∀ e ∈ badEdges G c, e ∈ G.edgeSet := by
      intro e he
      induction e using Sym2.inductionOn with | _ x y =>
        exact ((mem_badEdges G c x y).mp he).1
    obtain ⟨P,hsep⟩ := separated_clusters hF
    apply combine_patches P hsep
    intro A hA
    apply compact_patch hlocal (P.nonempty A hA) (P.compact A hA)
      (cluster_isolated P hsep hA)
    intro W _ d hd
    have hAn : A.card ≤ n := by
      rw [← hcard]
      exact Finset.card_le_card (P.subset hA)
    exact ih _ (hd.trans_le hAn) W (G.induce W) d rfl (localSmall_induce hlocal W)

end Repair

/-- The exponentially buffered local edge-bipartization condition implies
three-colorability. -/
theorem colorable_of_localSmall {V : Type u} [Fintype V] (G : SimpleGraph V)
    (h : LocalSmall G) : G.Colorable 3 := by
  obtain ⟨p,hp,_⟩ := Repair.localized_of_localSmall G h (fun _ => false)
  exact ⟨SimpleGraph.Coloring.mk p (fun {x y} hxy => hp x y hxy)⟩

end E74
