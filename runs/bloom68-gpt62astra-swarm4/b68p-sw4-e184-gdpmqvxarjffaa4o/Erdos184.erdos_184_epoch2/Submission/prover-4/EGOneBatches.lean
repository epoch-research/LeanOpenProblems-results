import Submission.EGOneDefs
import Submission.EGRootCycle

/-! # Paying for routed guests in batches

A greedy vertex-disjoint subfamily blocks at most `D * L + 1` guests per selected
path. When this subfamily is larger than the root bank, a nonempty batch of
whole extended paths forms one good piece. Only the final small family is paid
for edge by edge.
-/

namespace EG.One

variable {V : Type*} [DecidableEq V]

/-- Select a vertex-disjoint subfamily, charging all deleted guests to the path
that blocked them. The extra `1` accounts for deleting the selected path itself. -/
private theorem disjoint_subfamily {F : Finset (Sym2 V)} {S : Finset V}
    {P : Finset (List V)} {D L : ℕ} (hg : Guests F S P D L)
    (T : Finset (List V)) (hTP : T ⊆ P) :
    ∃ A ⊆ T, (A : Set (List V)).PairwiseDisjoint List.toFinset ∧
      T.card ≤ A.card * (D * L + 1) := by
  induction T using Finset.strongInduction with | H T ih =>
  obtain rfl | ⟨p, hp⟩ := T.eq_empty_or_nonempty
  · exact ⟨∅, by simp, by simp, by simp⟩
  let through (x : V) := T.filter (fun q ↦ x ∈ q)
  let B := insert p (p.toFinset.biUnion through)
  have hBT : B ⊆ T := Finset.insert_subset hp <| Finset.biUnion_subset.mpr
    fun x _ ↦ Finset.filter_subset _ _
  have hBsize : B.card ≤ D * L + 1 := by
    apply (Finset.card_insert_le p _).trans
    apply Nat.succ_le_succ
    calc
      (p.toFinset.biUnion through).card ≤ p.toFinset.card * D :=
        Finset.card_biUnion_le_card_mul _ _ _ fun x _ ↦
          (Finset.card_le_card (Finset.filter_subset_filter _ hTP)).trans (hg.occ x)
      _ ≤ L * D := Nat.mul_le_mul_right _ (p.toFinset_card_le.trans (hg.len p (hTP hp)))
      _ = D * L := Nat.mul_comm _ _
  have hpB : p ∈ B := Finset.mem_insert_self ..
  obtain ⟨A, hA, hd, hcount⟩ := ih (T \ B) (Finset.sdiff_ssubset hBT ⟨p, hpB⟩)
    (Finset.sdiff_subset.trans hTP)
  have hAT := hA.trans Finset.sdiff_subset
  have hpA : p ∉ A := fun h ↦ (Finset.mem_sdiff.mp (hA h)).2 hpB
  refine ⟨insert p A, Finset.insert_subset hp hAT, ?_, ?_⟩
  · rw [Finset.coe_insert]
    apply hd.insert_of_notMem hpA
    intro q hq
    apply Finset.disjoint_left.mpr
    intro x hxp hxq
    exact (Finset.mem_sdiff.mp (hA hq)).2 (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨x, hxp, Finset.mem_filter.mpr ⟨hAT hq, List.mem_toFinset.mp hxq⟩⟩))
  · rw [Finset.card_insert_of_notMem hpA, Nat.succ_mul, ← Finset.card_sdiff_add_card_eq_card hBT]
    exact Nat.add_le_add hcount hBsize

private theorem path_card_le_length (p : List V) : (pathEdges p).card ≤ p.length := by
  match p with
  | [] | [_] => simp [pathEdges]
  | a :: b :: t =>
    exact (Finset.card_insert_le s(a,b) _).trans (Nat.succ_le_succ (path_card_le_length (b :: t)))

private theorem ext_card_le (l r : List V → V) (p : List V) :
    (extEdges l r p).card ≤ p.length + 2 := by
  simpa [extEdges] using path_card_le_length (l p :: (p ++ [r p]))

/-- Remove a batch without cutting any group: pairwise disjointness of the
groups makes the two edge unions disjoint, so their costs may be added. -/
private theorem cost_remove_good {ι : Type*} [DecidableEq ι] {T Q : Finset ι}
    {g : ι → Finset (Sym2 V)} (hd : (T : Set ι).PairwiseDisjoint g) (hQT : Q ⊆ T)
    (hgood : Good (Q.biUnion g)) : cost (T.biUnion g) ≤ 1 + cost ((T \ Q).biUnion g) := by
  have dis : Disjoint (Q.biUnion g) ((T \ Q).biUnion g) := by
    apply (Finset.disjoint_biUnion_left ..).mpr
    intro p hp
    apply (Finset.disjoint_biUnion_right ..).mpr
    intro q hq
    obtain ⟨hqT, hqQ⟩ := Finset.mem_sdiff.mp hq
    exact hd (hQT hp) hqT (fun e ↦ hqQ (e ▸ hp))
  calc
    cost (T.biUnion g) = cost (Q.biUnion g ∪ (T \ Q).biUnion g) := by
      rw [← Finset.union_biUnion, Finset.union_sdiff_of_subset hQT]
    _ ≤ cost (Q.biUnion g) + cost ((T \ Q).biUnion g) := cost_union_le dis
    _ ≤ _ := Nat.add_le_add_right (cost_le_one_of_good hgood) _

/-- Repeatedly peel off cycles of whole extended guests. Each peel is charged
to a removed guest, leaving only a single small-family allowance. -/
theorem batch_cost {E F : Finset (Sym2 V)} {R S : Finset V} {P : Finset (List V)}
    {D L : ℕ} {l r : List V → V} (hg : Guests F S P D L) (hr : Routed P E R l r) :
    cost (P.biUnion (extEdges l r)) ≤ P.card + R.card * (D * L + 1) * (L + 2) := by
  suffices peel : ∀ T ⊆ P, cost (T.biUnion (extEdges l r)) ≤
      T.card + R.card * (D * L + 1) * (L + 2) from peel P Finset.Subset.rfl
  intro T
  induction T using Finset.strongInduction with | H T ih =>
  intro hTP
  by_cases hsmall : T.card ≤ R.card * (D * L + 1)
  · calc
      cost (T.biUnion (extEdges l r)) ≤ (T.biUnion (extEdges l r)).card := cost_le_card _
      _ ≤ T.card * (L + 2) := Finset.card_biUnion_le_card_mul _ _ _ fun p hp ↦
        (ext_card_le l r p).trans (Nat.add_le_add_right (hg.len p (hTP hp)) 2)
      _ ≤ R.card * (D * L + 1) * (L + 2) := Nat.mul_le_mul_right _ hsmall
      _ ≤ _ := Nat.le_add_left _ _
  obtain ⟨A, hAT, hd, hcount⟩ := disjoint_subfamily hg T hTP
  have hlarge : R.card < A.card :=
    lt_of_not_ge fun h ↦ hsmall (hcount.trans (Nat.mul_le_mul_right _ h))
  have hAP := hAT.trans hTP
  obtain ⟨Q, hQA, hne, hgood⟩ := exists_root_good A R l r
    (fun p hp ↦ hg.proper p (hAP hp)) (fun p hp ↦ hr.roots p (hAP hp))
    (fun p hp ↦ hr.avoid p (hAP hp)) hd hlarge
  have hQT := hQA.trans hAT
  have hlt := Finset.sdiff_ssubset hQT hne
  apply (cost_remove_good (hr.disj.subset hTP) hQT hgood).trans
  have := ih (T \ Q) hlt (Finset.sdiff_subset.trans hTP)
  have := Finset.card_lt_card hlt
  omega

end EG.One
