import Submission.FarAbsorption5

/-!
# Absorbing the actual far remainder

The sources are the canonical whole-star pairs of `FarStarRemainder12.F`.
Original degree bounds supply both source-count and label-frequency estimates;
no pairing, online-run, or terminal-cleanup oracle is a premise. The parity
subgraph is constructed from the actual unused star edges and costs at most one
piece per original vertex. Physical disjointness of the entire far remainder
from the owned banks protects parity edges as well as source middles.

`exists_absorption` returns native good subgraphs with exact footprint equal to
the far remainder together with the newly spent bank edges. Its footprint also
avoids all prior consumption.
-/

namespace FarAbsorptionActual5

open SimpleGraph
open OwnedBankScales (D R t)

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- Full graph-facing far absorption at the frozen original ranks. Only actual
adjacency, physical bank separation, prior consumption, initial head-bank size,
and original degree bounds are assumed. All sources, frequency estimates,
parity edges, insertion steps, and terminal decompositions are constructed. -/
theorem exists_absorption
    (G B : SimpleGraph V) (ρ : V → ℕ) (hBG : B ≤ G)
    (hdegree : ∀ v, G.degree v ≤ D (ρ v))
    (bankN : V → Finset V) (prior : Finset (Sym2 V))
    (hbankAdj : ∀ u a, a ∈ bankN u → G.Adj u a)
    (hbankSep : Pairwise (fun u v =>
      Disjoint (FarInsertion18.spokes u (bankN u)) (FarInsertion18.spokes v (bankN v))))
    (hprior : prior ⊆ Finset.univ.biUnion fun u => FarInsertion18.spokes u (bankN u))
    (hpriorCap : ∀ v,
      (prior ∩ FarInsertion18.spokes v (bankN v)).card ≤ 12 * t (ρ v) ^ 2)
    (hheadSize : ∀ i : FarSourceData12.Id G B ρ, ∀ v,
      v ∈ FarStarPairing.heads (FarStarRemainder12.N G B ρ)
        (FarStarRemainder12.P G B ρ) i → 8 * R (ρ v) ≤ (bankN v).card)
    (U : ℕ → Finset V) (hpool : ∀ v, bankN v ⊆ U (ρ v))
    (hFbanks : Disjoint (FarStarRemainder12.F G B ρ).edgeFinset
      (Finset.univ.biUnion fun u => FarInsertion18.spokes u (bankN u))) :
    ∃ (spent : Finset (Sym2 V)) (paid : Finset G.Subgraph),
      spent ⊆ Finset.univ.biUnion (fun u => FarInsertion18.spokes u (bankN u)) ∧
      Disjoint spent prior ∧
      Disjoint spent (FarStarRemainder12.F G B ρ).edgeFinset ∧
      (∀ v, (spent ∩ FarInsertion18.spokes v (bankN v)).card ≤
        if 6 ≤ ρ v then 2 * D (ρ v - 6) ^ 2 else 0) ∧
      (∀ v, ((prior ∪ spent) ∩ FarInsertion18.spokes v (bankN v)).card ≤ R (ρ v)) ∧
      (∀ H ∈ paid, GlobalDecomposition26.Good H.coe) ∧
      (paid : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      GlobalDecomposition26.footprint paid =
        (FarStarRemainder12.F G B ρ).edgeFinset ∪ spent ∧
      paid.card ≤ 3 * Fintype.card V + 40 * FarAbsorption5.farMass ρ U ∧
      Disjoint (GlobalDecomposition26.footprint paid) prior := by
  classical
  -- The canonical remainder uses classical equality; the caller's instance is arbitrary.
  cases Subsingleton.elim (inferInstance : DecidableEq V)
    (fun a b => Classical.propDecidable (a = b))
  let N₀ := FarStarRemainder12.N G B ρ
  let P₀ := FarStarRemainder12.P G B ρ
  let F₀ := FarStarRemainder12.F G B ρ
  let parity : Finset (Sym2 V) :=
    Finset.univ.biUnion (FarStarPairingGraph.parityEdges N₀ P₀)
  have hmiddleSub : Finset.univ.biUnion (FarStarPairingGraph.pairEdges N₀ P₀) ⊆
      F₀.edgeFinset := by
    rw [FarStarRemainder12.edgeFinset_eq_parity_union_pairs G B ρ]
    exact Finset.subset_union_right
  have hmiddleBank : Disjoint
      (Finset.univ.biUnion (FarStarPairingGraph.pairEdges N₀ P₀))
      (Finset.univ.biUnion fun u => FarInsertion18.spokes u (bankN u)) :=
    hFbanks.mono_left hmiddleSub
  let D₀ := FarSourceData12.data G B ρ hBG bankN prior hbankAdj hbankSep hmiddleBank hprior
  have hD : FarInsertion18.Bounds D₀ ρ :=
    FarSourceData12.bounds G B ρ hBG bankN prior hbankAdj hbankSep hmiddleBank hprior
      hdegree hpriorCap hheadSize
  have hsplit : F₀.edgeFinset = parity ∪ D₀.allMiddles :=
    FarSourceData12.edgeFinset_eq_parity_union_middles G B ρ hBG bankN prior
      hbankAdj hbankSep hmiddleBank hprior
  have hparitySub : parity ⊆ F₀.edgeFinset := by
    rw [hsplit]
    exact Finset.subset_union_left
  have hparityOriginal : parity ⊆ G.edgeFinset :=
    hparitySub.trans (SimpleGraph.edgeFinset_mono
      ((FarStarRemainder12.F_le_eligible G B ρ).trans hBG))
  let P : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ s(x, y) ∈ parity
      symm.symm := fun x y h => ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩
      loopless.irrefl := fun x h => G.loopless.irrefl x h.1 }
  -- Use the same edge enumeration as the generic absorption theorem.
  let : DecidableRel P.Adj := fun _ _ => Classical.propDecidable _
  have hP : P ≤ G := fun _ _ h => h.1
  have hPedge : P.edgeFinset = parity := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset]
      change (G.Adj x y ∧ s(x, y) ∈ parity) ↔ s(x, y) ∈ parity
      exact and_iff_right_of_imp (fun he =>
        SimpleGraph.mem_edgeFinset.mp (hparityOriginal he))
  have hparity : P.edgeFinset.card ≤ Fintype.card V := by
    rw [hPedge]
    exact FarStarRemainder12.all_parityEdges_card_le G B ρ
  have hPdisj : Disjoint P.edgeFinset (D₀.allMiddles ∪ D₀.allBanks) := by
    rw [hPedge, Finset.disjoint_union_right]
    exact ⟨FarSourceData12.parity_disjoint_middles G B ρ hBG bankN prior
      hbankAdj hbankSep hmiddleBank hprior, hFbanks.mono_left hparitySub⟩
  have hcount (j : ℕ) :
      2 * (D₀.sourceIds.filter (fun i => ρ (D₀.center i) = j)).card ≤
        (Finset.univ.filter (fun v : V => ρ v = j)).card * D j := by
    exact FarSourceData12.twice_source_bin_card_le G B ρ hBG bankN prior
      hbankAdj hbankSep hmiddleBank hprior hdegree j
  have hlabels (j : ℕ) (v : V) :
      (D₀.sourceIds.filter (fun i => ρ (D₀.center i) = j ∧ v ∈ D₀.sourceLabels i)).card ≤
        D j ^ 2 :=
    FarSourceData12.source_bin_label_count_le G B ρ hBG bankN prior
      hbankAdj hbankSep hmiddleBank hprior hdegree j v
  obtain ⟨spent, paid, hspentBank, hspentPrior, _hspentMiddle, hown, hreserve,
    hgood, hpair, hfoot, hcard⟩ :=
    FarAbsorption5.exists_source_absorption D₀ ρ hD U hpool hcount hlabels
      P hP hparity hPdisj
  have hspentF : Disjoint spent F₀.edgeFinset := hFbanks.symm.mono_left hspentBank
  have hfoot' : GlobalDecomposition26.footprint paid = F₀.edgeFinset ∪ spent := by
    rw [hPedge, ← hsplit] at hfoot
    exact hfoot
  refine ⟨spent, paid, hspentBank, hspentPrior, hspentF, ?_, hreserve, hgood, hpair,
    hfoot', hcard, ?_⟩
  · intro v
    exact (hown v).trans (hD.source_head_count v)
  · rw [hfoot', Finset.disjoint_union_left]
    exact ⟨hFbanks.mono_right hprior, hspentPrior⟩

end FarAbsorptionActual5
