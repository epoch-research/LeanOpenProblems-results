import Submission.NearTargets
import Submission.NumbersPoolAPI
import Submission.RichClosure
import Submission.RichFrags

/-! Close the rich components using one finite sample pair and the two disjoint data layers. -/
namespace EG
open Rich Finset SimpleGraph
universe u

/-- Linear-cost rich-terminal closure, without any unresolved combinatorial premise. -/
theorem richFinal : RichStep.{u} := by
  classical
  intro V _ _ S E z k P D hOn hk hkz hz hn ht hs
  let G := fromEdgeSet (D.data : Set (Sym2 V))
  have hz' : 200 ≤ z := by omega
  let b := NearNums.bounds hk hkz hz' hn
  have hG : G.edgeSet ⊆ (D.data : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet]; exact Set.sdiff_subset
  have hD : On S D.data := fun e he ↦ hOn e (D.sub he)
  obtain ⟨B0,B1,_,_,hdis,hsize,c0,c1⟩ := sampleTwoPools G P D.graph hk hkz hz' hn ht hs
    (fun C hC ↦ by simpa only [residual_density_eq] using D.inside C hC)
    (fun {_ _} h ↦ D.parts h) (fun {_ _} h ↦ D.rich h)
  obtain ⟨F,hF,hpool,paid⟩ := richTwoPools P D.graph D.data hD hG hdis (fun _ _ h ↦ D.connected h)
    b.cap1_pos b.T_pos (L := NearNums.ell z) (z0 := NearNums.Z1 S.card z) (d0 := NearNums.d1 S.card z)
    le_rfl le_rfl c0.entry c1.entry c0.oracle c1.oracle (fun _ _ h ↦ fragsOn_of_on h)
  obtain ⟨words,hlegal,hedges,hcard⟩ := paid
  refine ⟨B0 ∪ B1, F, (Nat.mul_le_mul_left k (card_union_le _ _)).trans hsize, hF, hpool,
    words,hlegal,hedges, ?_⟩
  exact hcard.trans (Nat.mul_le_mul_right _ (by decide : 10 ≤ 100))

/-- The rich closure in the named interface used by the near-dense reduction. -/
theorem rich_step : RichStep.{u} := richFinal.{u}

end EG
