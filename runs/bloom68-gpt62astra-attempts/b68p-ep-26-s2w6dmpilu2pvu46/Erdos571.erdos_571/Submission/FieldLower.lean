import Submission.Interfaces
import Submission.FieldPower
import Submission.FieldRealizations
import Mathlib.FieldTheory.Finite.GaloisField

/-! Finite-field lower bound for clean powers of an arbitrary cell. -/

namespace E571
open Function FieldConstruction Erdos571FiniteCharts
noncomputable section

/-- The finite-field construction excludes one fixed clean power, uniformly over
all sufficiently large extensions of a fixed prime field. -/
theorem fieldLower : E571.FieldLowerStatement := by
  classical
  intro F a b ha hb hapos hab
  let N := Fin (b-a)
  let L := Fin a
  let h := Fintype.card F.R * b + 2
  let P := F.pow h
  have hW : Fintype.card (W N L) = b := by simp [W, N, L, Nat.sub_add_cancel hab]
  have hPV : Fintype.card P.V = Fintype.card F.R + h*a := by simp [P, Cell.pow, ha]
  have hPE : Fintype.card P.E = h*b := by simp [P, Cell.pow, hb]
  have hdim : Fintype.card P.V * Fintype.card (W N L) + 1 <
      Fintype.card (Fin h) + Fintype.card L * Fintype.card P.E := by
    rw [hPV, hPE, hW, Fintype.card_fin, show Fintype.card L = a from Fintype.card_fin _]
    calc
      _ = Fintype.card F.R * b + 1 + a * (h*b) := by ring
      _ < _ := Nat.add_lt_add_right (by dsimp [h]; omega) _
  obtain ⟨p,hpl,hp⟩ := Nat.exists_infinite_primes (Fintype.card P.E ^ 2 + 1)
  let : Fact p.Prime := ⟨hp⟩
  have hk : Fintype.card P.E ^ 2 < Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (ha ▸ hapos : 0 < Fintype.card F.U)
  let mk : Fin h → P.V := fun i ↦ .inr (i,u)
  obtain ⟨B,hB⟩ := pattern_host (k := ZMod p) P (power_edges_injective F h) mk hk hdim
  let t := B ^ Fintype.card (Option (W N L)) + 1
  refine ⟨t,p,B,Nat.succ_pos _,hp.two_le,?_⟩
  intro l hl hq
  let K := GaloisField p l
  let : Fintype K := Fintype.ofFinite _
  have hK : Fintype.card K = p^l := (Nat.card_eq_fintype_card.symm.trans (GaloisField.card p l hl.ne'))
  obtain ⟨f,hf⟩ := hB K (by rwa [hK])
  let G := evalGraph f
  have hfree : ¬ (F.pow t).Into G := by
    rintro ⟨g,hg⟩
    let z : Fin t → Host N L K := fun i ↦ g (.inr (i,u))
    have hz : Injective z := fun _ _ hij ↦ congrArg Prod.fst (Sum.inr.inj (g.injective hij))
    have bound := hf (Fin t) z hz (fun s hs ↦ ⟨(selectCopies F ⟨s,hs⟩).trans g,
      select_adj F G g hg ⟨s,hs⟩, fun _ ↦ rfl⟩)
    rw [Fintype.card_fin] at bound
    exact Nat.not_succ_le_self _ bound
  have hn : Fintype.card N = b-a := Fintype.card_fin _
  have hl' : Fintype.card L = a := Fintype.card_fin _
  have hverts : Fintype.card (Host N L K) = 2*(p^l)^b := calc
    _ = (p^l)^b + (p^l)^(b-a) * (p^l)^a := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fun, hW, hn, hl', hK]
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hab, two_mul]
  have hedges : Nat.card G.edgeSet = (p^l)^(2*b-a) := calc
    _ = Nat.card (W N L → K) * Nat.card (N → K) := evalGraph_card_edges f
    _ = (p^l)^b * (p^l)^(b-a) := by simp only [Nat.card_eq_fintype_card, Fintype.card_fun, hK, hW, hn]
    _ = _ := by rw [← pow_add]; congr 1; omega
  let e := Fintype.equivFinOfCardEq hverts
  let G' := G.comap e.symm
  refine ⟨G', inferInstance, ?_, ?_⟩
  · rintro ⟨g,hg⟩
    exact hfree ⟨g.trans e.symm.toEmbedding, hg⟩
  · have he : G'.edgeFinset.card = G.edgeFinset.card := (SimpleGraph.Iso.comap e.symm G).card_edgeFinset_eq
    rw [he, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, hedges]

end
end E571
