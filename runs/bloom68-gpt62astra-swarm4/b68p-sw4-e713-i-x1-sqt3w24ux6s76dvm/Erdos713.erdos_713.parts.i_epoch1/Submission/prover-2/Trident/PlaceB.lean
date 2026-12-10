import Submission.Trident.PlaceLocal
import Submission.Trident.Reserve

/-!
# Placement from above-capacity pairs (§2B)

Remove the old labels *and their neighborhoods* when selecting the next blues. A join for
any new blue is then automatically fresh. For the owner only, reserving the center can
cost one join per list; the owner's combined load is at most `k`. Other rows have disjoint
join lists from the owner and retain capacity `k+1`, enough for their whole load. No
assumption of disjointness between the two lists of the *same* red is needed.
-/

namespace Trident.Place
open SimpleGraph Finset

variable {V : Type*} [Fintype V] {r b p k : ℕ} (T : Fan r b p) (G : SimpleGraph V)

/-- Allocate all low lines of one block before moving to another block. -/
private theorem clean_block {red : Fin r ↪ V} {U W F : Finset V} {q : Block T}
    (hcap : T.Capped k) (H : Head T G red W F q) (hU : W ⊆ U) (hF : ∀ u ∈ W, u ∉ F)
    (hblind : ∀ l ∈ F, ∀ u ∈ W, ¬G.Adj l u)
    (hweight : ∀ i u, u ∈ U → k+1 ≤ w G (red i) u)
    (hblue : ∀ i u, u ∈ U → ¬G.Adj (red i) u)
    (hsep : ∀ i j, i ≠ j → ∀ u v, u ∈ U → Disjoint (cn G (red i) u) (cn G (red j) v)) :
    ∃ e : Piece T q ↪ V, Fits T G red U q e ∧ ∀ a, e a ∉ F := by
  classical
  let C := univ.map H.center
  have hC : C.card ≤ 1 := by simpa [C] using center_card T q
  let J (i : Fin r) (j : Blue T q) := cn G (red i) (H.blue j)
  have disj (i : Fin r) (j : Blue T q) (hn : ¬ ∃ z : Center T q, T.owner z.1 = i) :
      Disjoint (J i j) C := by
    apply Finset.disjoint_left.mpr
    intro l hl hc
    obtain ⟨z,_,rfl⟩ := mem_map.mp hc
    have hj : H.center z ∈ J (T.owner z.1) j := mem_cn.mpr ⟨H.owner_adj z,H.leaf_adj z j⟩
    exact Finset.disjoint_left.mp (hsep i (T.owner z.1) (fun h => hn ⟨z,h.symm⟩)
      (H.blue j) (H.blue j) (hU (H.mem j))) hl hj
  have perRed (i : Fin r) : ∃ e : Row T q i ↪ V, ∀ a, e a ∈ J i a.1 \ C := by
    apply allocate
    intro a
    have hw : k+1 ≤ (J i a.1).card := hweight i _ (hU (H.mem _))
    by_cases ho : ∃ z : Center T q, T.owner z.1 = i
    · obtain ⟨z,rfl⟩ := ho
      have hr := owner_row_card T hcap z
      apply le_trans _ (le_card_sdiff C (J _ a.1)); omega
    · rw [sdiff_eq_self_of_disjoint (disj i a.1 ho)]
      exact (row_card T hcap q i).trans hw
  choose f hf using perRed
  let g (a : Lows T q) := f a.1 a.2
  have hj (a : Lows T q) : g a ∈ J a.1 a.2.1 := (mem_sdiff.mp (hf a.1 a.2)).1
  have hi : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    by_cases he : i = j
    · subst j; exact congrArg (Sigma.mk i) ((f i).injective h)
    · exact (Finset.disjoint_left.mp (hsep i j he _ _ (hU (H.mem a.1))) (hj ⟨i,a⟩)
        (h ▸ hj ⟨j,b⟩)).elim
  apply finish_block T G H hU hF ⟨g,hi⟩ hj
  · intro a hl
    exact hblind _ hl _ (H.mem a.2.1) (mem_cn.mp (hj a)).2.symm
  · intro a j he
    have h := (mem_cn.mp (hj a)).1
    exact hblue a.1 _ (hU (H.mem j)) (he ▸ h)
  · intro a z he
    exact (mem_sdiff.mp (hf a.1 a.2)).2 (mem_map.mpr ⟨z,mem_univ _,he.symm⟩)

open Classical in
/-- Above-capacity placement, retaining all red and blue constraints. Pairwise red
nonadjacency and `red i ∉ U` need not be assumed separately: we explicitly forbid old
labels (including reds) and their neighborhoods at each step. -/
theorem placeB_copy (red : Fin r ↪ V) (U : Finset V) (D : ℕ) (hcap : T.Capped k)
    (hdeg : ∀ v, G.degree v ≤ D) (hsize : (Fintype.card T.Vertex + 1) * (D+1) < U.card)
    (hweight : ∀ i u, u ∈ U → k+1 ≤ w G (red i) u)
    (hblue : ∀ i u, u ∈ U → ¬G.Adj (red i) u)
    (havoid : ∀ i j, i ≠ j → ∀ l ∈ cn G (red i) (red j), ∀ u ∈ U, ¬G.Adj l u) :
    PoolCopy T G red U := by
  classical
  have hsep (i j : Fin r) (hij : i ≠ j) (u v : V) (hu : u ∈ U) :
      Disjoint (cn G (red i) u) (cn G (red j) v) := by
    apply Finset.disjoint_left.mpr
    intro l hi hj
    exact havoid i j hij l (mem_cn.mpr ⟨(mem_cn.mp hi).1,(mem_cn.mp hj).1⟩) u hu
      (mem_cn.mp hi).2.symm
  apply copy_of_blocks
  intro q F hF
  let ban := F ∪ F.biUnion (fun l => G.neighborFinset l)
  let W := U \ ban
  have hc : ban.card ≤ F.card * (D+1) := by
    calc
      ban.card ≤ F.card + (F.biUnion (fun l => G.neighborFinset l)).card := card_union_le ..
      _ ≤ F.card + ∑ l ∈ F, (G.neighborFinset l).card := Nat.add_le_add_left card_biUnion_le _
      _ ≤ F.card + F.card • D := Nat.add_le_add_left (sum_le_card_nsmul _ _ _ fun l _ => hdeg l) _
      _ = _ := by simp [Nat.mul_add,add_comm]
  have hW : D < W.card := by
    have h₁ := hc.trans (Nat.mul_le_mul_right _ hF)
    have h₂ : U.card ≤ W.card + ban.card := card_le_card_sdiff_add_card
    rw [Nat.add_mul,one_mul] at hsize; omega
  have blind (l : V) (hl : l ∈ F) (u : V) (hu : u ∈ W) : ¬G.Adj l u := fun h =>
    (mem_sdiff.mp hu).2 (mem_union_right _ (mem_biUnion.mpr
      ⟨l,hl,(G.mem_neighborFinset _ _).mpr h⟩))
  obtain ⟨H⟩ := exists_head T G red W F (card_pos.mp ((Nat.zero_le D).trans_lt hW)) (fun z => by
    obtain ⟨l,hl,_,ht⟩ := Reserve.exists_fresh_trace G (red (T.owner z)) W ∅ (k+1) D 1
      (hdeg _) (fun u hu => hweight _ _ (mem_sdiff.mp hu).1) (by
        simpa using hW.trans_le (Nat.le_mul_of_pos_left W.card (Nat.succ_pos k)))
    obtain ⟨u,hu⟩ := card_pos.mp (Nat.zero_lt_one.trans ht)
    exact ⟨l,(G.mem_neighborFinset _ _).mp hl,fun h =>
      blind l h u (mem_filter.mp hu).1 (mem_filter.mp hu).2,ht⟩) q
  exact clean_block T G hcap H sdiff_subset (fun _ hu h => (mem_sdiff.mp hu).2 (mem_union_left _ h))
    blind hweight hblue hsep

open Classical in
/-- Direct use of `Reserve.CleanReserve`; no condition on its red-red codegree constant
is needed during placement. -/
theorem placeB_of_reserve {red : Fin r ↪ V} {U : Finset V} {C D : ℕ} (hcap : T.Capped k)
    (h : Reserve.CleanReserve G (k+1) C red U) (hdeg : ∀ v, G.degree v ≤ D)
    (hsize : (Fintype.card T.Vertex + 1) * (D+1) < U.card) : PoolCopy T G red U :=
  placeB_copy T G red U D hcap hdeg hsize h.cross h.blue_nonadj h.avoid_common

end Trident.Place
