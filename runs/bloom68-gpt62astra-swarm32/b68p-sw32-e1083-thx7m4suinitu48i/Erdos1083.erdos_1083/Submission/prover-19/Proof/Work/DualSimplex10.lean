import Submission.Proof.Work.DualSOriginalCut10
import Submission.Proof.Work.DualSBilling10

/-!
# Blue side of the weighted dual simplex cut

`weighted_dual_simplex_cut` chooses a group bound before the occurrence type, its
forms, and the blue data. `exists_blue_cut` gives the same result with a named,
universe-free bound. A `BlueCut` contains an assignment onto `Fin M` and a published
`Fin (D+1)` vertex tuple for every group. The hull is closed, the conflict predicate
requires **opposite strict signs**, and all loads are on the original occurrence type.
The actual ordered-pair count is `BlueCut.double_count_div`; equivalently it is the
sum of the sizes of the straddled groups, summed over occurrences (`sum_crossedMass`).

The six `DualS{CutPerturb,TriRay,RankFaces,CutNet,Shatter,OriginalCut}10` modules are
the six sources of collaborator #20's `Plan20.OriginalCut` closure (board f455,
archive SHA-256 ac76af25795f6c91d09386bcc5a950e2092aeddc65d8d473fadc39003851f225).
Only import paths and namespace qualifications were relocated. In particular the
original-form cutter, including its net, is **proved**, not a hypothesis here.
It uses the enclosing simplex from CutPerturb with the family to perturb **empty**;
its rank-vertex decomposition uses the weak sign faces of the *original* sampled
forms. There is no simplicity assumption, discarded boundary, or disjoint-hull claim.
-/

namespace Erdos1083.DualSimplex10

open Finset

universe u


abbrev groupBudget (D U : ℕ) : ℕ := Upstream.Cut20.originalFanout D U



theorem conflicts_eq_original {D : ℕ} {I : Type*} [Fintype I] (L : I → Form D)
    (v : Vertices D) :
    conflicts L v = Upstream.Cut20.strictStraddlers (rowOf ∘ L) v := by
  ext i
  simp only [mem_conflicts, Upstream.Cut20.mem_strictStraddlers, Function.comp_apply,
    Straddles, Upstream.Cut20.FormStraddles, rowOf_eval]



theorem exists_blue_cut (D U : ℕ) (hU : 1 ≤ U) {I : Type*} [Fintype I]
    (Y : Finset (Point D)) (L : I → Form D) : ∃ c : BlueCut Y L U, c.M ≤ groupBudget D U := by
  obtain ⟨T,hT,hcov,hload⟩ := Upstream.Cut20.exists_original_straddler_cut Y (rowOf ∘ L) U hU
  obtain ⟨c,hc⟩ := BlueCut.of_cover T (fun y : Y => hcov y y.property)
    (fun v hv => by rw [conflicts_eq_original L]; exact hload v hv)
  exact ⟨c,hc.trans hT⟩























open Classical in


theorem exists_blue_cut_of_weights (D U : ℕ) (hU : 1 ≤ U) {Q : Type*} [Fintype Q]
    (Y : Finset (Point D)) (w : Q → ℕ) (F : Q → Form D) :
    ∃ c : BlueCut Y (fun i : Σ q, Fin (w q) => F i.1) U, c.M ≤ groupBudget D U ∧
      ∀ g, U * (∑ q, if Straddles (F q) (c.vertices g) then w q else 0) ≤ ∑ q, w q := by
  obtain ⟨c,hc⟩ := exists_blue_cut D U hU Y (fun i : Σ q, Fin (w q) => F i.1)
  refine ⟨c,hc,fun g => ?_⟩
  simpa only [conflicts_weighted, Fintype.card_sigma, Fintype.card_fin] using c.load g






























end Erdos1083.DualSimplex10
