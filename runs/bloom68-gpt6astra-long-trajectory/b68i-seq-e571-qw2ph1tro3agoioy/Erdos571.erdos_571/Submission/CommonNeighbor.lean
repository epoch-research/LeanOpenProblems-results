import Submission.CommonNeighborPruning
import Submission.CommonNeighborStructure

/-!
# Complete target-only two-minority common-neighbour pruning

Main namespace: `Erdos571.CommonNeighbor`.

* `dense_core_or_charge`, `incidence_pruning`: terminating finite deletion with
  recorded role charges and the exact `(L-h)|Y| ≤ (h-1)∑ᵢ|Zᵢ|` alternative.
* `tree_embed_lists`, `tree_pack_lists`: proved greedy embeddings of ordinary
  finite trees; role lists may overlap. All forbidden sets and all injectivity
  are physical, including across roles and across petals.
* `LeafCore.embed_power_of_dense_lists`: an actual `RootedGraph.power` copy,
  with up to two fixed minority roots. Unused private-root choices are omitted
  from the target, never turned into target nonroots.
* `LeafCore.target_isTree`, `LeafCore.eq_target_of_structure`: precise structural
  applicability to finite leaf-rooted targets, not another forbidden graph.
* `P2Tail_eq_average`: identifies the ordinary oriented stationary P2 event
  with the conditional-neighbour average, without a change of source.
* `LeafCore.P2Tail_pow_le`, `LeafCore.P2Tail_le_rpow`: exact finite bound for one
  prescribed orientation; the `_of_free` versions apply to either colour under
  actual unoriented target-power freeness.
* `LeafCore.eventual_P2_pruning`: fixed `L`, then fixed degree cutoff, before any
  choice of the finite host or its order.

Write `a = |A|+|B|`, `s = |A|`, `h = at+2`. For `d ≥ s`, `K ≥ 1`, `L > h`,
and `d ≤ deg ≤ Kd`, the bound is
`δ_P2(L)^s ≤ choose(s,2)/d + s(h-1)K/(L-h)`.
The real-root form is proved too. The results in fact allow every natural `t`,
so in particular apply to the requested powers `t ≥ 2`.

Examples and the standard-axiom audit are separate modules
`CommonNeighborExamples` and `CommonNeighborAudit`. Verification and exact
scope documentation are in
`/workspace/erdos571_research/commonneighbor_formalization/`.
-/

noncomputable section
open scoped Classical

namespace Erdos571.CommonNeighbor
open SimpleGraph TreeCut

/-- Public arbitrary-target form. The three structural hypotheses identify
`T` exactly with the declared leaf-core graph. The only freeness input is
absence of the actual `RootedGraph.power T (Fin t)` in the actual host `G`.
The result holds separately for each prescribed P2 middle colour `c`. -/
theorem two_minority_P2_pruning
    {A B R V : Type*} {m : ℕ}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [Fintype V] [Nonempty V]
    (P : LeafCore A B R m) (T : SimpleGraph ((R ⊕ Fin m) ⊕ (A ⊕ B)))
    (hroots : RootedGraph.RootsIndependent T)
    (hleaves : ∀ r u, T.Adj (.inl r) (.inr u) ↔ u = P.parent r)
    (hcore : ∀ u w, T.Adj (.inr u) (.inr w) ↔ P.core.Adj u w)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (hside : ProperColor G side)
    (t L : ℕ) (hL : P.threshold t < L) {d K : ℝ}
    (hd : (Fintype.card A : ℝ) ≤ d) (hK : 1 ≤ K)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) (hmax : ∀ v, (G.degree v : ℝ) ≤ K*d)
    (hfree : (RootedGraph.power T (Fin t)).Free G) (c : Bool) :
    P2Tail G side c L ≤
      ((Nat.choose (Fintype.card A) 2 : ℝ) / d +
        (Fintype.card A : ℝ) * (P.threshold t - 1 : ℕ) * K /
          ((L : ℝ) - P.threshold t)) ^ (1 / (Fintype.card A : ℝ)) := by
  have hT := P.eq_target_of_structure T hroots hleaves hcore
  subst T
  exact P.P2Tail_le_rpow_of_free G side hside t L hL hd hK hmin hmax hfree c

end Erdos571.CommonNeighbor
