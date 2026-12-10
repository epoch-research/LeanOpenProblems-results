import Submission.BulkRound

/-! Iterate the maximal-chain round. Count spent connector edges globally to bound the
number of high-load vertices. Double count the edges of the *final* remainder. -/
namespace EG.Bulk
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Four rounds per vertex suffice in any block with a robust routing hub. -/
theorem hub_pack {W U : Finset V} {E : ES V} {L c d K B H : ℕ}
    (hon : On W E) (hw : 0 < W.card) (hUW : U ⊆ W) (route : Joins W E U d K)
    (hl : 2 ≤ L) (hc : W.card ≤ c*L) (hB : 0 < B)
    (hwear : 4*W.card*(2*c*d)*2 ≤ H*B) (hK : H+c*d+2*B < K) :
    ∃ P ⊆ E, Pack P (4*W.card) ∧ (E \ P).card ≤ 2*W.card*(L+U.card+H) := by
  classical
  let m := W.card
  let T := L+U.card+H
  have build (k : ℕ) (hk : k ≤ 4*m) :
      ∃ P ⊆ E, Pack P k ∧ (touch U P).card ≤ k*(2*c*d) ∧ ∃ Z : ℕ → Finset V,
      (∀ v, ((range k).filter fun i => v ∈ Z i).card ≤ (inc P v).card) ∧
      (∀ i ∈ range k, ((E \ P).filter fun e => Disjoint e.toFinset (Z i)).card ≤ m*T) := by
    induction k with
    | zero => exact ⟨∅,empty_subset _,pack_empty,by simp [touch],fun _ => ∅,by simp,by simp⟩
    | succ k ih =>
      have hk' : k ≤ 4*m := by omega
      obtain ⟨P,hP,hpk,hsp,Z,hloads,hrest⟩ := ih hk'
      let bad := W.filter (fun x => B < (nb W (touch U P) x).card)
      have bound : bad.card ≤ H := by
        apply Nat.le_of_mul_le_mul_right (c := B) _ hB
        calc
          bad.card*B ≤ (touch U P).card * 2 := heavy_bound (On.subset hon ((filter_subset ..).trans hP)) B
          _ ≤ k*(2*c*d)*2 := Nat.mul_le_mul_right 2 hsp
          _ ≤ 4*m*(2*c*d)*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk')
          _ ≤ H*B := hwear
      obtain ⟨A,hA,ha1,hAu,hr⟩ := one_round (P := P) (bad := bad) (B := B) hon hUW route hl hc
        (fun v hv hh => le_of_not_gt (fun h => hh (mem_filter.mpr ⟨hv,h⟩))) (by omega)
      have hd : Disjoint P A := disjoint_sdiff.mono_right hA
      let Z' (i : ℕ) := if i = k then verts A else Z i
      refine ⟨P ∪ A, union_subset hP (hA.trans sdiff_subset),Pack.union hpk ha1 hd, ?_, Z', ?_, ?_⟩
      · rw [touch_union,Nat.succ_mul]
        exact (card_union_le ..).trans (Nat.add_le_add hsp hAu)
      · intro v
        have heq : (range k).filter (fun i => v ∈ Z' i) = (range k).filter (fun i => v ∈ Z i) :=
          filter_congr fun i hi => by simp [Z',Nat.ne_of_lt (mem_range.mp hi)]
        have hinc : (inc (P ∪ A) v).card = (inc P v).card + (inc A v).card := by
          rw [inc,filter_union, card_union_of_disjoint (hd.mono (filter_subset ..) (filter_subset ..))]; rfl
        rw [hinc,range_add_one,filter_insert,heq]
        by_cases hv : v ∈ verts A
        · have hp : 0 < (inc A v).card := card_pos.mpr (mem_verts.mp hv)
          have hnot : k ∉ (range k).filter (fun i => v ∈ Z i) := fun h =>
            (Nat.lt_irrefl k) (mem_range.mp (mem_filter.mp h).1)
          simpa [Z',hv,card_insert_of_notMem hnot] using Nat.add_le_add (hloads v) hp
        · simpa [Z',hv] using (hloads v).trans (Nat.le_add_right ..)
      · intro i hi
        have hs : E \ (P ∪ A) ⊆ E \ P := sdiff_subset_sdiff Subset.rfl subset_union_left
        apply (card_le_card (filter_subset_filter _ hs)).trans
        by_cases hik : i = k
        · simpa [Z',hik,T,m] using hr.trans (Nat.mul_le_mul_left W.card (Nat.add_le_add_left bound _))
        · simpa [Z',hik] using hrest i (mem_range.mpr (by have := mem_range.mp hi; omega))
  obtain ⟨P,hP,hpack,_,Z,hv,he⟩ := build (4*m) le_rfl
  refine ⟨P,hP,hpack,round_count m T hw (E \ P) (range (4*m)) Z (card_range _) ?_ he⟩
  intro v
  exact (hv v).trans ((inc_card (On.subset hon hP) v).le.trans (card_filter_le ..))

end EG.Bulk
