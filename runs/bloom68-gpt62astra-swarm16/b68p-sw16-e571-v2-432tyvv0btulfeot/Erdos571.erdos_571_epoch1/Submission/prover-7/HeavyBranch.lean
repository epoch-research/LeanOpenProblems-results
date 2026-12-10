import Submission.Erdos571PathEngine
import Submission.HeavyPathPivot
import Submission.PivotControl
import Submission.Erdos571CoreBridge
import Submission.HeavyScaffold

/-! # From many heavy paths to a routed complete bipartite graph

`controls` chooses the forbidden-set thresholds before the host graph is known.
`clean_or_layout` combines this choice with the path-count dichotomy. The
parameter `k` counts edges on each route, so the layout has `k-1` internal
vertices per edge.
-/

namespace Erdos571.HeavyBranch

open PathCount Finset
universe u

/-- The target layout, with two apexes and `h` old vertices of each color. -/
abbrev CompleteLayout {V : Type*} (G : SimpleGraph V) (h k : ℕ) :=
  Route.Layout G (Sum.elim (fun _ : Fin h => false) (fun _ : Fin h => true))
    (fun e : Fin h × Fin h => Sum.inl e.1) (fun e => Sum.inr e.2) (k-1)

/-- At length `j`, only the multiplicity bound at length `j-1` enters either
size requirement. Thus these hypotheses can be supplied recursively. -/
theorem heavyCase {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : ℕ → ℕ) (h k C D j : ℕ) (hC : 0 < C)
    (hj : 2 ≤ j) (hjk : j ≤ k) (hbip : G.IsBipartite) (hdeg : ∀ v, G.degree v ≤ D)
    (hstart : 4 * (C * bnd M (j-1)) * (h+1) ≤ D)
    (hload : CoreBridge.load (HeavyScaffold.bound h k) (h+2)
      (HeavyPivot.loss C (bnd M (j-1)) h) ≤ M j)
    (hmany : Fintype.card V * D^j ≤ C * (heavyChains G M j).card) :
    Nonempty (CompleteLayout G h k) := by
  classical
  let L := bnd M (j-1)
  let N := HeavyScaffold.bound h k
  let Q := HeavyPivot.loss C L h
  have hL : 0 < L := bnd_mono M (Nat.zero_le (j-1))
  have hD : 0 < D := lt_of_lt_of_le (show 0 < 4 * (C * L) * (h+1) by positivity) hstart
  have hj' : 0 < j := by omega
  obtain ⟨x,u,W,Z,_,hxW,_,hZ,hsize,hu,hW⟩ :=
    HeavyPivot.paths G j hj' (heavyChains G M j) (fun p i => p i)
      (CoreBridge.Avoid G j (CoreBridge.load N (h+2) Q)) D C L h hD hC hL hstart
      (fun v => by convert! hdeg v using 2)
      (fun p hp => (mem_heavyChains.mp hp).1.1)
      (fun p hp => (show CoreBridge.Avoid G j (M j) (p 0) (p (Fin.last j)) from
        (mem_heavyChains.mp hp).2).mono hload)
      (fun x a b => by
        apply le_trans (Finset.card_le_card ?_)
          (heavy_triple_le G M hj (clean_endpoints_le G M (j-1)) a x b)
        intro p hp
        obtain ⟨hp,hpiv,ha,hb⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hp,ha,hpiv,hb⟩) hmany
  obtain ⟨Y,Z',hY,hZ',_,hxY,hxZ',hWsep,dnY,dnZ,links⟩ :=
    CoreBridge.of_common G hbip hdeg hj x u W Z hZ hsize hu hW
  have disj (S : Finset V) (hx : x ∉ S) (hw : ∀ i, W i ∉ S) :
      Disjoint S (insert x (univ.image W)) := by
    apply Finset.disjoint_right.mpr
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hx
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact hw i
  exact HeavyScaffold.assemble G h k j hj' hjk x W hxW Y Z' hY hZ'
    (disj Y hxY fun i => (hWsep i).1) (disj Z' hxZ' fun i => (hWsep i).2)
    dnY dnZ links

/-- Uniform thresholds: for any host of large enough maximum-degree scale,
the heavy alternative alone gives a full complete layout. -/
theorem controls (h k C : ℕ) (hC : 0 < C) :
    ∃ (M : ℕ → ℕ) (D₀ : ℕ), ∀ {V : Type u} [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
      D₀ ≤ D → G.IsBipartite → (∀ v, G.degree v ≤ D) → ∀ j, 2 ≤ j → j ≤ k →
      Fintype.card V * D^j ≤ C * (heavyChains G M j).card → Nonempty (CompleteLayout G h k) := by
  obtain ⟨M,D₀,_,hload,hstart⟩ := HeavyPivot.exists_controls bnd
    (fun _ L => CoreBridge.load (HeavyScaffold.bound h k) (h+2) (HeavyPivot.loss C L h))
    C h k bnd_zero bnd_succ
  refine ⟨M,D₀,?_⟩
  intro V _ _ G _ D hD hbip hdeg j hj hjk hmany
  exact heavyCase G M h k C D j hC hj hjk hbip hdeg ((hstart j hjk).trans hD)
    (hload j (by omega)).ge hmany

/-- Uniform clean-count or complete-layout alternative, with the same clean
multiplicity constant as `PathCount.dichotomy`. -/
theorem clean_or_layout (h k K : ℕ) (hk : 1 ≤ k) (hK : 1 ≤ K) :
    ∃ (M : ℕ → ℕ) (D₀ : ℕ), ∀ {V : Type u} [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), D₀ ≤ D → G.IsBipartite →
      (∀ v, G.degree v ≤ D) → (∀ v, D ≤ K * G.degree v) →
      Fintype.card V * D^(k+2) ≤ PathCount.loss k K * (cleanChains G M k (k+2)).card ∨
      Nonempty (CompleteLayout G h k) := by
  have hpos : 0 < PathCount.loss k K := by unfold PathCount.loss; positivity
  obtain ⟨M,D₁,hheavy⟩ := controls.{u} h k (PathCount.loss k K) hpos
  refine ⟨M, max D₁ (2*K*(k+3)), ?_⟩
  intro V _ _ G _ D hD hbip hdeg hmin
  rcases dichotomy G M k K D hk hK ((le_max_right ..).trans hD) hdeg hmin with hclean|⟨j,hj,hjk,hmany⟩
  · exact Or.inl hclean
  · exact Or.inr (hheavy G D ((le_max_left ..).trans hD) hbip hdeg j hj hjk hmany)

end Erdos571.HeavyBranch
