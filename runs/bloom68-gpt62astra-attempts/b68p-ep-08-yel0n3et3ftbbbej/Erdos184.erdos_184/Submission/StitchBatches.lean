import Submission.StitchSegments

/-! Greedy conflict coloring, with full colors forbidden as well. Thus each
color is already a bounded-size batch and splitting lists incurs no extra loss. -/
namespace EG.Stitching
open Finset
variable {V : Type*} [DecidableEq V]

private abbrev bin (A : Finset (Seg V)) (f : Seg V → ℕ) (j : ℕ) := A.filter (fun p => f p = j)

private theorem assign (L : Finset (Seg V)) (b M : ℕ) (hM : 0 < M)
    (hl : ∀ v, (L.filter fun p => v ∈ p.verts).card ≤ b) :
    ∃ f : Seg V → ℕ, (∀ p ∈ L, f p < 3*b + 1 + L.card/M) ∧
      ∀ j, (bin L f j).card ≤ M ∧ (bin L f j : Set (Seg V)).PairwiseDisjoint Seg.verts := by
  classical
  let n := 3*b+1+L.card/M
  suffices aux : ∀ A ⊆ L, ∃ f : Seg V → ℕ, (∀ p ∈ A, f p < n) ∧
      ∀ j, (bin A f j).card ≤ M ∧ (bin A f j : Set (Seg V)).PairwiseDisjoint Seg.verts by
    exact aux L Subset.rfl
  intro A
  induction A using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => 0, by simp, by simp [bin]⟩
  | @insert p A hn ih =>
    intro hs
    have hA := (insert_subset_iff.mp hs).2
    obtain ⟨f,hf,hd⟩ := ih hA
    let full := (range n).filter fun j => M ≤ (bin A f j).card
    let clash := p.verts.biUnion fun x => (L.filter fun q => x ∈ q.verts).image f
    have hfull : full.card ≤ L.card/M := by
      apply (Nat.le_div_iff_mul_le hM).mpr
      have h := card_mul_le_card_mul (s := full) (t := A) (m := M) (n := 1) (fun j q => f q = j)
        (fun j hj => (mem_filter.mp hj).2) (fun q _ => card_le_one.mpr (by
          intro i hi j hj; exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
      simpa using h.trans (by simpa using card_le_card hA)
    have hclash : clash.card ≤ 3*b := calc
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _x ∈ p.verts, b := sum_le_sum fun x _ => card_image_le.trans (hl x)
      _ = p.verts.card*b := by simp
      _ ≤ _ := Nat.mul_le_mul_right b p.verts_card
    obtain ⟨j,hjn,hj⟩ := exists_mem_notMem_of_card_lt_card (s := full ∪ clash) (t := range n) (by
      rw [card_range]; have := card_union_le full clash; dsimp [n]; omega)
    have hfree : (bin A f j).card < M := by
      by_contra! h
      exact hj (mem_union_left _ (mem_filter.mpr ⟨hjn,h⟩))
    have hsep (q) (hq : q ∈ bin A f j) : Disjoint p.verts q.verts := disjoint_left.mpr (by
      intro x hx hxq
      obtain ⟨hq,hfj⟩ := mem_filter.mp hq
      exact hj (mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_image.mpr
        ⟨q,mem_filter.mpr ⟨hA hq,hxq⟩,hfj⟩⟩)))
    let g (q : Seg V) := if q = p then j else f q
    refine ⟨g,?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simpa [g] using mem_range.mp hjn
      · simpa [g,ne_of_mem_of_not_mem hq hn] using hf q hq
    · intro c
      have same : bin A g c = bin A f c := filter_congr fun q hq => by simp [g,ne_of_mem_of_not_mem hq hn]
      by_cases eq : j = c
      · subst c
        have eq : bin (insert p A) g j = insert p (bin A f j) := by
          change (insert p A).filter (fun q => g q = j) = _
          rw [filter_insert,if_pos (by simp [g])]; exact congrArg (insert p) same
        change (bin (insert p A) g j).card ≤ _ ∧ _
        rw [eq]
        have hn' : p ∉ bin A f j := fun hp => hn (mem_filter.mp hp).1
        rw [coe_insert,Set.pairwiseDisjoint_insert_of_notMem hn',card_insert_of_notMem hn']
        exact ⟨by omega,(hd j).2,hsep⟩
      · have eq' : bin (insert p A) g c = bin A f c := by
          change (insert p A).filter (fun q => g q = c) = _
          rw [filter_insert,if_neg (by simpa [g] using eq)]; exact same
        exact eq' ▸ hd c

abbrev BatchIx := (Σ _ : ℕ × ℕ, ℕ)

/-- Partition by ordered type and then by the capped coloring. The class-size
term is charged just on the diagonal, and the full-bin term just once per segment. -/
theorem batches {W T : Finset V} {col : V → ℕ} {D M k : ℕ} (S : Finset (Seg V))
    (hTW : T ⊆ W) (hc : ∀ x ∈ T, col x < k) (hM : 0 < M) (good : ∀ p ∈ S, p.Good T)
    (hl : ∀ ij (x : V), ((fiber S col ij).filter (fun p => x ∈ p.verts)).card ≤ load T col D ij) :
    ∃ (I : Finset BatchIx) (bch : BatchIx → Finset (Seg V)), I.biUnion bch = S ∧
      (I : Set BatchIx).PairwiseDisjoint bch ∧
      (∀ i ∈ I, (bch i).card ≤ M ∧ (bch i : Set (Seg V)).PairwiseDisjoint Seg.verts ∧
        ∀ p ∈ bch i, p.typ col = i.1) ∧
      I.card ≤ k*k*(3*(D+1)+1) + 3*W.card + S.card/M := by
  classical
  let J := range k ×ˢ range k
  let L := fiber S col
  let n (ij) := 3*load T col D ij + 1 + (L ij).card/M
  choose f hf hf' using fun ij => assign (L ij) (load T col D ij) M hM (hl ij)
  let bch (i : BatchIx) := bin (L i.1) (f i.1) i.2
  let I := J.sigma (fun ij => range (n ij))
  have hty {p} (hp : p ∈ S) : p.typ col ∈ J := mem_product.mpr
    ⟨mem_range.mpr (hc _ (good p hp).1),mem_range.mpr (hc _ (good p hp).2.1)⟩
  refine ⟨I,bch,?_,?_,?_,?_⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp (mem_filter.mp hi).1).1
    · intro hp
      have hp' : p ∈ L (p.typ col) := mem_filter.mpr ⟨hp,rfl⟩
      exact mem_biUnion.mpr ⟨⟨p.typ col,f (p.typ col) p⟩,mem_sigma.mpr
        ⟨hty hp,mem_range.mpr (hf _ _ hp')⟩,mem_filter.mpr ⟨hp',rfl⟩⟩
  · rintro ⟨ij,n⟩ _ ⟨ij',n'⟩ _ hn
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨hp,hn1⟩ := mem_filter.mp hp
    obtain ⟨hp',hn2⟩ := mem_filter.mp hp'
    have eq : ij = ij' := (mem_filter.mp hp).2.symm.trans (mem_filter.mp hp').2
    subst ij'
    exact hn (congrArg (Sigma.mk ij) (hn1.symm.trans hn2))
  · intro i _
    exact ⟨(hf' _ _).1,(hf' _ _).2,fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2⟩
  · let extra (ij : ℕ × ℕ) := if ij.1 = ij.2 then (T.filter fun x => col x = ij.1).card else 0
    have hx : ∑ ij ∈ J, extra ij ≤ W.card := by
      calc
        _ = ∑ i ∈ range k, (T.filter fun x => col x = i).card := by
          rw [show J = range k ×ˢ range k from rfl,sum_product]
          apply sum_congr rfl; intro i hi; simp [extra,hi]
        _ = T.card := (card_eq_sum_card_fiberwise (fun x hx => mem_range.mpr (hc x hx))).symm
        _ ≤ _ := card_le_card hTW
    have hdiv : ∑ ij ∈ J, (L ij).card/M ≤ S.card/M := by
      apply (Nat.le_div_iff_mul_le hM).mpr
      rw [sum_mul]
      exact (sum_le_sum fun ij (_ : ij ∈ J) => Nat.div_mul_le_self (L ij).card M).trans_eq
        (card_eq_sum_card_fiberwise (fun p hp => hty hp)).symm
    have he (ij) : n ij = (3*(D+1)+1) + 3*extra ij + (L ij).card/M := by dsimp [n,load,extra]; omega
    dsimp only [I]; rw [card_sigma]; simp only [card_range,he]
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,
      show J.card = k*k by simp [J]]
    omega

end EG.Stitching
