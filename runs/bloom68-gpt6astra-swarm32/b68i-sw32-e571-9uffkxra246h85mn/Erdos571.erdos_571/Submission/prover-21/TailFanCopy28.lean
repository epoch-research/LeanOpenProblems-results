import Submission.TailFanEmbedding28
import Submission.ReservoirTail8
import Submission.HeavyPairAdapter30

/-!
# A concrete anchored copy from a first star and a tail fan

Select the left branch class in the correct parity reservoir, reverse the fan
arms, then select the heavy links using their packed internally disjoint path
families. The conclusion is containment of the canonical anchored graph, not
an abstract separation certificate. Zero residual length is allowed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Erdos571.TailFanCopy28

open Finset SimpleGraph Function
open TailFan28 HeavyPair29 PathConcatenation8 HeavyChainLift8 ReservoirTail8

variable {V : Type*} [DecidableEq V]

/-- Every ordered pair is an edge of the complete bipartite base. -/
def edgeEquiv (p q : ℕ) :
    AnchoredPaths.Edge (completeBipartiteGraph (Fin p) (Fin q)) ≃ Fin p × Fin q where
  toFun e := e.val
  invFun e := ⟨e, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Classical in
lemma card_edges (p q : ℕ) :
    Fintype.card (AnchoredPaths.Edge (completeBipartiteGraph (Fin p) (Fin q))) = p * q := by
  rw [Fintype.card_congr (edgeEquiv p q)]
  simp

/-- A first star and a fan, separated from the first reservoir and both
candidate left anchors, force an actual anchored complete-bipartite copy.
Only the packed paths, the displayed finite budgets, and concrete geometry
are assumed. In particular no final path injection or copy is an input. -/
theorem isContained_of_star_tailFan
    (G : SimpleGraph V) (p q k m j r M S : ℕ)
    (X B : Finset V) (v z u : V) (c : Fin S ↪ V)
    (F : TailFan G u q p r)
    (hm : 0 < m) (hj : 0 < j) (hk : m * j + r = k + 1)
    (hXcard : X.card = S)
    (hXadj : ∀ a ∈ X, G.Adj v a)
    (hc_adj : ∀ i, G.Adj z (c i)) (hcB : ∀ i, c i ∈ B)
    (hFends : F.EndsIn (B : Set V))
    (hu : u ∉ insert v X ∪ insert z (Finset.univ.image c))
    (hFavoid : F.Avoids
      ((insert v X ∪ insert z (Finset.univ.image c) : Finset V) : Set V))
    (hpacked : ∀ a ∈ X, ∀ b ∈ B, PackedPair G j M a b)
    (hS : (p * q) * (m - 1) + (p + q + 2 + (p * q) * (r + 1)) ≤ S)
    (hM : p + q + 2 + (p * q) * (m + 1) + (p * q) * (r + 1) +
      ((p * q) * m) * (j + 1) < M) :
    AnchoredPaths.graph (completeBipartiteGraph (Fin p) (Fin q)) k ⊑ G := by
  classical
  let K := completeBipartiteGraph (Fin p) (Fin q)
  let Z₀ : Finset V := insert v X ∪ insert z (Finset.univ.image c)
  have hpS : p ≤ S := by omega
  have hm' : m - 1 + 1 = m := by omega
  have hMpos : 0 < M := by omega
  have hXB : Disjoint X B := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (hpacked a ha a hb).ne hj hMpos rfl
  have hBcard : S ≤ B.card := by
    have hsub : Finset.univ.image c ⊆ B := by
      intro b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      exact hcB i
    simpa only [Finset.card_image_of_injective _ c.injective,
      Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsub
  obtain ⟨x, L, hLadj, hLZ, hxZ, hLside⟩ :
      ∃ x : V, ∃ L : Fin p ↪ V,
        (∀ a, G.Adj x (L a)) ∧ (∀ a, L a ∈ Z₀) ∧ x ∈ Z₀ ∧
        ∀ a, (AlternatingReservoir8.side (m - 1) 0 = 1 → L a ∈ X) ∧
          (AlternatingReservoir8.side (m - 1) 0 = 0 → L a ∈ B) := by
    by_cases hs : AlternatingReservoir8.side (m - 1) 0 = 1
    · have hcard : Fintype.card (Fin p) ≤ Fintype.card ↥X := by
        simpa only [Fintype.card_fin, Fintype.card_coe, hXcard] using hpS
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      let L : Fin p ↪ V :=
        ⟨fun a => (e a).val, fun _ _ h => e.injective (Subtype.ext h)⟩
      have hLX (a : Fin p) : L a ∈ X := (e a).property
      refine ⟨v, L, fun a => hXadj _ (hLX a), ?_, ?_, ?_⟩
      · intro a
        exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (hLX a))
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · intro a
        exact ⟨fun _ => hLX a, fun h => by omega⟩
    · let L : Fin p ↪ V :=
        ⟨fun a => c (Fin.castLE hpS a), fun _ _ h =>
          Fin.ext (congrArg (fun i : Fin S => i.val) (c.injective h))⟩
      refine ⟨z, L, fun a => hc_adj _, ?_, ?_, ?_⟩
      · intro a
        exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨Fin.castLE hpS a, Finset.mem_univ _, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · intro a
        exact ⟨fun h => (hs h).elim, fun _ => hcB _⟩
  have hFL : F.Avoids (Set.range L) := by
    intro a ha hL
    obtain ⟨b, rfl⟩ := hL
    exact hFavoid _ ha (hLZ b)
  have hFx : F.Avoids {x} := by
    intro a ha hx
    have he : a = x := hx
    subst a
    exact hFavoid _ ha hxZ
  have hLu : ∀ a, L a ≠ u := by
    intro a ha
    exact hu (ha ▸ hLZ a)
  have hxu : x ≠ u := by
    intro h
    exact hu (h ▸ hxZ)
  let f : (Fin p ⊕ Fin q) ↪ V := F.branchEmbedding L hFL
  let t : AnchoredPaths.Edge K → Sequence V r := fun e => F.pairTail e.val
  let Z := tailForbidden f t x u
  have hecard : Fintype.card (AnchoredPaths.Edge K) = p * q := card_edges p q
  have hZcard : Z.card ≤ p + q + 2 + (p * q) * (r + 1) := by
    simpa only [Z, Fintype.card_sum, Fintype.card_fin, hecard] using
      tailForbidden_card_le f t x u
  have hcap : Fintype.card (AnchoredPaths.Edge K) * (m - 1) + Z.card ≤ S := by
    rw [hecard]
    exact (Nat.add_le_add_left hZcard _).trans hS
  have htinj : Function.Injective
      (fun a : AnchoredPaths.Edge K × Fin r => t a.1 a.2.castSucc) := by
    intro a b hab
    have he : (a.1.val, a.2) = (b.1.val, b.2) := F.pairTail_injective hab
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    exact Prod.ext (Subtype.ext h₁) h₂
  apply ReservoirTail8.isContained_of_alternating_reservoirs K G f x u X B Z hXB
    (PackedPair G j M) (symmetric_packedPair G j M) hpacked t (m - 1) j k hj
    (by simpa only [hm'] using hk) hxu
  · intro a
    exact ⟨F.branch_ne_left_anchor L hFL hFx hLadj a,
      F.branch_ne_right_anchor L hFL hLu a⟩
  · intro a
    exact (hLadj a).symm
  · intro b
    exact (F.adjacent b).symm
  · intro e
    exact hLside e.val.1
  · intro e
    exact F.pairTail_initial_mem hFends e.val
  · intro e
    exact F.pairTail_end_branch L hFL e.val
  · intro e i
    exact F.pairTail_walk e.val i
  · exact branchAnchors_subset_tailForbidden f t x u
  · exact tail_mem_tailForbidden f t x u
  · exact htinj
  · intro e i hi
    rcases (mem_branchAnchors f x u _).mp hi with ⟨a, ha⟩ | hx | hy
    · exact F.pairTail_ne_branch L hFL e.val i a ha.symm
    · exact F.pairTail_ne_left_anchor hFx e.val i.castSucc hx
    · exact F.pairTail_ne_root e.val i.castSucc hy
  · exact hcap.trans_eq hXcard.symm
  · exact hcap.trans hBcard
  · intro a b hab T hT
    have hbudget : cardinalityBudget (Fin p ⊕ Fin q) (AnchoredPaths.Edge K) m j r < M := by
      simpa only [cardinalityBudget, Fintype.card_sum, Fintype.card_fin, hecard] using hM
    have hTM : T.card < M := by
      apply lt_of_le_of_lt ?_ hbudget
      simpa only [hm'] using hT
    obtain ⟨P, hP, hP0, hPend, hPavoid⟩ := hab.exists_path_avoiding T hTM
    refine ⟨P, hP.1, hP0, hPend, hP.2, ?_⟩
    intro i hi
    exact Finset.disjoint_left.mp hPavoid
      (PathPacking24.mem_interior.mpr ⟨i.val, i.property.1, i.property.2, rfl⟩) hi

end Erdos571.TailFanCopy28
