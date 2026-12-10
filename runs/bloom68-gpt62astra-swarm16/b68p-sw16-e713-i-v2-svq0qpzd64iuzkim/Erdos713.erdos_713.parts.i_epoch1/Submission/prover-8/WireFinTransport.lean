import Submission.WireGraph
import Submission.EdgeDetour

/-! # Local finite-label bridge for the star-wire graph

Use the symbolic `card_V` proof for the relabeling. No enumeration of the
vertices or edges of `L` is needed.
-/

namespace Erdos713.WireGraph

open SimpleGraph

-- WireGraph v7 already exports `H_eq_replaceEdge`. Check *definitional*
-- equality here as well, independently of the imported proof of that lemma.
example : H = Erdos713.EdgeDetour.replaceEdge L src dst := rfl

/-- The edge-detour reduction specialized to the actual wire graph. -/
theorem ex_H_le_pair_add (n : ℕ) :
    extremalNumber n H ≤ EdgeDetour.pairEx n (cycleGraph 4) H + 16 * extremalNumber n L := by
  rw [H_eq_replaceEdge]
  exact EdgeDetour.extremalNumber_le_pair n L src dst src_adj_dst no_isolate_L

/-- Relabel the pre-detour graph on the exact `Fin` type. -/
noncomputable def LFin : SimpleGraph (Fin 239840008) :=
  L.map (Fintype.equivFinOfCardEq card_V)

noncomputable def LFinIso : L ≃g LFin := Iso.map (Fintype.equivFinOfCardEq card_V) L

theorem bip_LFin : LFin.IsBipartite := Colorable.of_hom LFinIso.symm.toHom bip_L

open scoped Classical in
theorem two_edges_LFin : 2 ≤ LFin.edgeFinset.card := LFinIso.card_edgeFinset_eq ▸ two_edges_L

theorem ex_LFin (n : ℕ) : extremalNumber n LFin = extremalNumber n L :=
  extremalNumber_congr_right LFinIso.symm

open scoped Classical in
/-- Apply any `Fin`-quantified assertion with the two Spec hypotheses to the
extremal-number function of `L`, including the Spec asymptotic itself. -/
theorem at_L_of_fin {P : (ℕ → ℕ) → Prop}
    (h : ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      P (fun n => extremalNumber n G)) : P (fun n => extremalNumber n L) :=
  (funext ex_LFin) ▸ h 239840008 LFin bip_LFin two_edges_LFin

end Erdos713.WireGraph
