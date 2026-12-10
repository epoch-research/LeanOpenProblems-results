import Submission.RoughLayers
import Submission.RoughSample
import Submission.CutPartition

/-! Route through the sampled vertices even after previous connectors have
used some edges. The exceptional vertices are *all* vertices of high used
degree, not only those interior to the reserve. -/

open Finset SimpleGraph
namespace Weighted184.Rough
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Only edges with an end in the reserved set may be used by connectors. -/
def touching (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ U ∨ y ∈ U)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

omit [Fintype V] in
theorem touching_le (G : SimpleGraph V) (U : Finset V) : touching G U ≤ G := fun _ _ h => h.1

open Classical in
/-- The reservoir service needed by the greedy path closer. -/
def Service {s : ℕ} (D : CutPartition G s) (U : Finset V) (d L : ℕ) : Prop :=
  ∀ (B : SimpleGraph V) (Z : Finset V), Z.card ≤ d → (∀ z ∉ Z, B.degree z ≤ d) →
    ∀ {x y : V}, D.partition.part x = D.partition.part y → 2 ≤ (D.partition.part x).card →
    x ∉ Z → y ∉ Z → ∃ q : (touching G U).Walk y x, q.IsPath ∧ q.length ≤ L ∧
      (∀ z ∈ q.support, z ∈ U ∨ z = y ∨ z = x) ∧ Disjoint q.toSubgraph.edgeSet B.edgeSet

open Classical in
/-- One small set serves *all* parts and all possible later damage graphs. -/
theorem exists_service {k : ℕ} (D : CutPartition G (k^29)) (hk : 200 ≤ k)
    (hn : Fintype.card V ≤ k^31) : ∃ U : Finset V, U.card ≤ k^29 ∧ Service D U (k^20) (k^7) := by
  classical
  let C := D.partition.part
  let J := k^6+1
  let I := V × Option (Fin J × V)
  let S (x : V) := layer G (C x) x (k^25)
  let F : I → Finset V := fun p => match p.2 with
    | none => nbr G (C p.1) p.1
    | some (i,z) => nbr G (S p.1 i) z
  have hk0 : 0 < k := by omega
  have hJ : J ≤ k^7 := by
    have h := Nat.mul_le_mul_right (k^6) (show 2 ≤ k by omega)
    rw [pow_succ']; dsimp [J]; have := pow_pos hk0 6; omega
  have hcnt : Fintype.card I ≤ k^100 := calc
    _ = Fintype.card V * (J * Fintype.card V + 1) := by simp [I]
    _ ≤ k^31 * (k^7 * k^31 + 1) := Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul hJ hn) 1)
    _ ≤ k^31 * (2 * k^38) := by rw [← pow_add]; apply Nat.mul_le_mul_left; change k^38+1 ≤ 2*k^38; have := Nat.one_le_pow 38 k hk0; omega
    _ ≤ k^31 * (k * k^38) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = k^70 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hk0 (by decide)
  obtain ⟨U, hU, hsample⟩ := sample_sets F hk hn hcnt
  refine ⟨U,hU,?_⟩
  intro B Z hZ hdeg x y hxy hcx hx hy
  change C x = C y at hxy
  change 2 ≤ (C x).card at hcx
  have hxm : x ∈ C x := D.partition.mem_part (mem_univ _)
  have hym : y ∈ C y := D.partition.mem_part (mem_univ _)
  have hex (v : V) : Expands G (k^29) (C v) := D.expands_blocks _ (D.partition.part_mem.mpr (mem_univ v))
  have hfill : S x J = C x := layers_fill G hk ((C x).card_le_univ.trans hn) (hex _) hcx hxm
  let R := touching G U
  let H := R.deleteEdges B.edgeSet
  let W := Z ∪ B.neighborFinset x
  have hW : W.card ≤ 2*k^20 := by
    exact ((card_union_le Z (B.neighborFinset x)).trans (Nat.add_le_add hZ (hdeg x hx))).trans_eq (two_mul _).symm
  have avail (z : V) (hz : z ∉ Z) (T : Finset V) (ht : k^21 ≤ (T ∩ U).card) :
      ∃ w ∈ T, w ∈ U ∧ w ∉ W ∧ ¬ B.Adj z w := by
    have hb := (card_union_le W (B.neighborFinset z)).trans (Nat.add_le_add hW (hdeg z hz))
    have hlt : 3*k^20 < k^21 := by
      rw [pow_succ' k 20]; exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hk0 _)
    obtain ⟨w, hw, hh⟩ := exists_mem_notMem_of_card_lt_card
      (show (W ∪ B.neighborFinset z).card < (T ∩ U).card by omega)
    exact ⟨w, (mem_inter.mp hw).1, (mem_inter.mp hw).2, fun h => hh (mem_union_left _ h),
      fun h => hh (mem_union_right _ ((B.mem_neighborFinset ..).mpr h))⟩
  have reach (i : ℕ) (hi : i ≤ J) (z : V) (hz : z ∈ S x i) (hU : z ∈ U) (hw : z ∉ W) :
      ∃ w : H.Walk z x, w.length ≤ i+1 ∧ ∀ v ∈ w.support, v ∈ U ∨ v = x := by
    induction i generalizing z with
    | zero =>
      have haz : G.Adj x z := (mem_filter.mp hz).2
      have hbz : ¬ B.Adj x z := fun h => hw (mem_union_right _ ((B.mem_neighborFinset ..).mpr h))
      have ha : H.Adj x z := deleteEdges_adj.mpr ⟨⟨haz, Or.inr hU⟩, hbz⟩
      exact ⟨ha.symm.toWalk, by simp, by simpa [Adj.toWalk] using Or.inl (b := z = x) hU⟩
    | succ i ih =>
      rcases mem_layer_succ G hz with old | added
      · obtain ⟨w,hl,hs⟩ := ih (by omega) z old hU hw
        exact ⟨w,by omega,hs⟩
      have ht := hsample (x, some (⟨i,by omega⟩,z)) added
      obtain ⟨v,hv,hvU,hvW,hB⟩ := avail z (fun h => hw (mem_union_left _ h)) _ ht
      obtain ⟨hvS, hzv⟩ := mem_filter.mp hv
      obtain ⟨w,hl,hs⟩ := ih (by omega) v hvS hvU hvW
      have ha : H.Adj z v := deleteEdges_adj.mpr ⟨⟨hzv, Or.inl hU⟩, hB⟩
      exact ⟨.cons ha w, by simp; omega, by simpa using And.intro (Or.inl (b := z=x) hU) hs⟩
  have hcy : 2 ≤ (C y).card := hxy ▸ hcx
  have hsz := degree_part G (hex y) hcy hym
  have hyT := hsample (y,none) ((Nat.pow_le_pow_right hk0 (by decide : 25 ≤ 29)).trans hsz)
  obtain ⟨v,hv,hvU,hvW,hB⟩ := avail y hy _ hyT
  obtain ⟨hvC, hyv⟩ := mem_filter.mp hv
  have hvS : v ∈ S x J := by rw [hfill]; exact hxy.symm ▸ hvC
  obtain ⟨w, hl, hs⟩ := reach J le_rfl v hvS hvU hvW
  have ha : H.Adj y v := deleteEdges_adj.mpr ⟨⟨hyv, Or.inr hvU⟩,hB⟩
  let p := Walk.cons ha w
  let hle : H ≤ R := R.deleteEdges_le _
  refine ⟨p.bypass.mapLe hle, p.bypass_isPath.mapLe hle, ?_, ?_, ?_⟩
  · rw [Walk.length_mapLe]
    apply p.length_bypass_le_length.trans
    change w.length + 1 ≤ k^7
    have h := Nat.mul_le_mul_right (k^6) (show 4 ≤ k by omega)
    rw [pow_succ']; dsimp [J] at hl; have := pow_pos hk0 6; omega
  · rw [Walk.support_mapLe_eq_support]
    intro z hz
    rcases List.mem_cons.mp (p.support_bypass_subset_support hz) with rfl | h
    · exact Or.inr (Or.inl rfl)
    · exact (hs _ h).imp_right Or.inr
  · rw [Walk.edgeSet_toSubgraph, Walk.edgeSet_mapLe_eq_edgeSet]
    apply Set.disjoint_left.mpr
    intro e he
    exact ((edgeSet_deleteEdges ..) ▸ (p.bypass.edges_subset_edgeSet he) : e ∈ R.edgeSet \ B.edgeSet).2

end Weighted184.Rough
