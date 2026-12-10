import Submission.EGPacking
import Submission.EGOutsideRegions
import Submission.EGOutsideCount
import Submission.EGOutsideBounds

/-!
# Exterior jobs and residual regions

Book short terminal-to-terminal excursions in full batches. Mark the
saturated vertices, the last partial packing, and one thin layer around each
surviving terminal. All unbooked edges off these marks stay within children
whose total weight is at most the original number of nonterminals.
-/

namespace EG

open Finset EG.Exterior
open EG.Inner (available)

/-- Pack the graph outside the reservoir. The only edge budget needed is the
size of its terminal boundary; the nonterminal subgraph can be arbitrarily dense. -/
theorem outside_jobs (V P W : Finset ℕ) (J : Edges) (q : ℕ) (hv : Valid (V \ P) J)
    (hw : W ⊆ V \ P) (hww : restrict J W = ∅)
    (hm : cutSize J W (V \ W) * q^30 ≤ V.card^2) (hq : 10^6 ≤ q)
    (hn : q^1000 ≤ V.card) (hbig : V.card ≤ q*W.card) : Nonempty (Outside V J P W q) := by
  classical
  let U := V \ P
  let r := q^2
  let k := V.card/q^8
  let D := V.card/(1000*q)
  have H : Budget V.card W.card (cutSize J W (V \ W)) q r k D := budget hm hq hn hbig
  obtain ⟨bs, R, B, p⟩ := book U W J (2*r+1) k D H.kpos
  have hlen := uniform_length (fun ls hl => (p.uniform ls hl).2)
  have hcut := p.toLedger.boundary hv hww
  have hb := H.batches bs.length (hlen.ge.trans hcut)
  let Z := U \ available U bs D
  let S := available U bs D \ B
  have hSU : S ⊆ U := sdiff_subset.trans (filter_subset ..)
  have hSV : S ⊆ V := hSU.trans sdiff_subset
  obtain ⟨L, hL, hcost, kids, hkids, hloss, hcover⟩ := regions S W R r H.rpos p.stop
  let M := (Z ∪ B) ∪ L
  have hsmall : 100*M.card ≤ W.card := by
    have hz : 1000*Z.card ≤ W.card := sat_size H.kpos H.cap_room
      ((saturated_mass U bs D).trans (Nat.mul_le_mul_left 2 (hlen.le.trans (Nat.mul_le_mul_right k hb))))
    have hB := (Nat.mul_le_mul_left 1000 p.block_size).trans H.block
    have hL' := H.layer L.card (hcost.trans (card_le_card hSV))
    have hm' : M.card ≤ Z.card + B.card + L.card :=
      (card_union_le (Z ∪ B) L).trans (Nat.add_le_add_right (card_union_le Z B) _)
    omega
  have keep {v : ℕ} (hin : v ∈ U) (hout : v ∉ M) : v ∈ S := by
    apply mem_sdiff.mpr
    constructor
    · by_contra hav
      exact hout (mem_union_left _ (mem_union_left _ (show v ∈ Z from mem_sdiff.mpr ⟨hin, hav⟩)))
    · exact fun h => hout (mem_union_left _ (mem_union_right _ h))
  refine ⟨{ bs := bs
            ok := fun ls hl => (p.uniform ls hl).1.ok
            sub := p.toLedger.used_le
            batches := by omega
            total := hcut.trans H.total
            width := fun ls hl => (p.uniform ls hl).2.le
            load := p.cap
            mark := M
            mark_sub := union_subset ((union_subset sdiff_subset p.block_sub).trans sdiff_subset) (hL.trans hSV)
            small := hsmall
            kids := kids
            kids_sub := fun K hK => (hkids K hK).trans hSV
            loss := hloss.trans ((card_le_card (sdiff_subset_sdiff_left W hSV)).trans_eq
              (card_sdiff_of_subset (hw.trans sdiff_subset)))
            covers := ?_ }⟩
  intro x y he
  refine or_iff_not_imp_left.mpr fun hu => or_iff_not_imp_left.mpr fun hx => or_iff_not_imp_left.mpr fun hy => ?_
  have hR := (Multiset.mem_add.mp (show s(x,y) ∈ R.val + jobEdges bs by rwa [p.split])).resolve_right hu
  obtain ⟨hxU, hyU, hne⟩ := hv _ _ he
  rcases hcover x (keep hxU hx) y (keep hyU hy) hne hR with hxL | hyL | hK
  · exact (hx (mem_union_right _ hxL)).elim
  · exact (hy (mem_union_right _ hyL)).elim
  · exact hK

end EG
