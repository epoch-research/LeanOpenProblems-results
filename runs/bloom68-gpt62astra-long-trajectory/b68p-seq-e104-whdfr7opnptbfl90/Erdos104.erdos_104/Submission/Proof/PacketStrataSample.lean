import Submission.Proof.PacketStrataAnchor

/-! # Two distinct opposite anchors on BOTH sides at once
An optional sharpening of the starting geometry. The four nominated edges
need only exist in the original graph, not in the retained central subgraph.
There is no requirement that an anchor see an opposite anchor. -/
namespace PacketStrata
noncomputable section
open Finset
open scoped Classical
variable {I X Y : Type*}

private theorem cheap [DecidableEq X] (S : Finset I) (x : I → X) (y : I → Y) (N : X → Finset Y) {n : ℕ}
    (hn : 0 < n) (hx : (S.image x).card ≤ n) (fits : ∀ i ∈ S, y i ∈ N (x i))
    (simple : ∀ i j, x i=x j → y i=y j → i=j) :
    4*(S.filter fun i ↦ 4*n*(N (x i)).card ≤ S.card).card ≤ S.card := by
  let A := S.image x; let L := S.filter fun i ↦ 4*n*(N (x i)).card ≤ S.card
  let f a := L.filter fun i ↦ x i=a
  have buckets : L.card = ∑ a ∈ A, (f a).card := card_eq_sum_card_fiberwise fun i h ↦ mem_image_of_mem _ (mem_filter.mp h).1
  have row (a) : 4*n*(f a).card ≤ S.card := by
    rcases (f a).eq_empty_or_nonempty with e|⟨i,hi⟩
    · simp [e]
    obtain ⟨hi,he⟩ := mem_filter.mp hi; obtain ⟨_,h⟩ := mem_filter.mp hi; rw [he] at h
    apply (Nat.mul_le_mul_left _ ?_).trans h; apply card_le_card_of_injOn y
    · intro j hj; obtain ⟨hj,e⟩ := mem_filter.mp hj; exact e ▸ fits j (mem_filter.mp hj).1
    · intro j hj t ht e; exact simple _ _ ((mem_filter.mp hj).2.trans (mem_filter.mp ht).2.symm) e
  apply Nat.le_of_mul_le_mul_left (c := n) _ hn
  change n*(4*L.card) ≤ n*S.card; rw [← mul_assoc,nat_mul_comm_fix,buckets,mul_sum]
  exact (sum_le_card_nsmul A _ _ (fun a _ ↦ row a)).trans (Nat.mul_le_mul_right _ hx)
where nat_mul_comm_fix : n*4 = 4*n := Nat.mul_comm ..

private theorem off_count {m n d : ℕ} (_hn : 0 < n) (hm : 8*n ≤ m) (h : m < 4*n*d) : m^2 ≤ 32*n^2*(d*d-d) := by
  have hd : 2 ≤ d := by by_contra! he; interval_cases d <;> omega
  have hsub : d*d-d+d=d*d := Nat.sub_add_cancel (by nlinarith [Nat.mul_le_mul_right d hd])
  have hh : d^2 ≤ 2*(d*d-d) := by nlinarith only [hsub,Nat.mul_le_mul_right d hd]
  calc m^2 ≤ (4*n*d)^2 := Nat.pow_le_pow_left h.le _
       _ = 16*n^2*d^2 := by ring
       _ ≤ 16*n^2*(2*(d*d-d)) := Nat.mul_le_mul_left _ hh
       _ = _ := by ring

/-- `m' ≥ δ^5 n² / 2048` in integer form. The output vertices belong
to the *actual* two lists and are distinct within each sampled pair. -/
theorem four_anchors [DecidableEq X] [DecidableEq Y] (E : Finset (X × Y)) {n : ℕ} (hn : 0 < n)
    (hx : (E.image Prod.fst).card ≤ n) (hy : (E.image Prod.snd).card ≤ n) (heavy : 8*n ≤ E.card) :
    ∃ a ∈ (E.image Prod.fst).offDiag, ∃ b ∈ (E.image Prod.snd).offDiag, ∃ T ⊆ E,
      E.card^5 ≤ 2048*n^8*T.card ∧ ∀ e ∈ T, (a.1,e.2)∈E ∧ (a.2,e.2)∈E ∧ (e.1,b.1)∈E ∧ (e.1,b.2)∈E := by
  let A := E.image Prod.fst; let C := E.image Prod.snd
  let N x := C.filter fun y ↦ (x,y) ∈ E; let D y := A.filter fun x ↦ (x,y) ∈ E
  let P := A.offDiag ×ˢ C.offDiag
  let smallX := E.filter fun e ↦ 4*n*(N e.1).card ≤ E.card
  let smallY := E.filter fun e ↦ 4*n*(D e.2).card ≤ E.card
  let R := E \ (smallX ∪ smallY)
  have lx := cheap E Prod.fst Prod.snd N hn hx (fun i h ↦ mem_filter.mpr ⟨mem_image_of_mem _ h,h⟩) (fun _ _ ↦ Prod.ext)
  have ly := cheap E Prod.snd Prod.fst D hn hy (fun i h ↦ mem_filter.mpr ⟨mem_image_of_mem _ h,h⟩) (fun _ _ eh ev ↦ Prod.ext ev eh)
  change 4*smallX.card ≤ E.card at lx; change 4*smallY.card ≤ E.card at ly
  have half : E.card ≤ 2*R.card := by have a := card_le_card_sdiff_add_card (s := E) (t := smallX ∪ smallY); have b := card_union_le smallX smallY; change E.card ≤ R.card + _ at a; omega
  let F (e : X × Y) := (D e.2).offDiag ×ˢ (N e.1).offDiag
  have incl (e) : F e ⊆ P := product_subset_product (offDiag_mono (filter_subset ..)) (offDiag_mono (filter_subset ..))
  have avail (e) (he : e ∈ R) : E.card^4 ≤ 1024*n^4*(F e).card := by
    obtain ⟨he,hnot⟩ := mem_sdiff.mp he
    have x : E.card < 4*n*(N e.1).card := by by_contra! h; exact hnot (mem_union_left _ (mem_filter.mpr ⟨he,h⟩))
    have y : E.card < 4*n*(D e.2).card := by by_contra! h; exact hnot (mem_union_right _ (mem_filter.mpr ⟨he,h⟩))
    simp only [F,card_product,offDiag_card]
    calc E.card^4 = E.card^2*E.card^2 := by ring
         _ ≤ _ := Nat.mul_le_mul (off_count hn heavy y) (off_count hn heavy x)
         _ = _ := by ring
  let Arow (u : (X × X) × (Y × Y)) := R.filter fun e ↦ u ∈ F e
  have mp : 0 < E.card := by omega
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < R.card by omega)
  have pos : (F e).Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h ↦ (Nat.not_lt_of_ge (avail e he)) (by simpa [h] using (Nat.pow_pos mp : 0 < E.card^4)))
  obtain ⟨u,hu,hm⟩ := exists_max_image P (fun u ↦ (Arow u).card) (pos.mono (incl e))
  have above (e) : P.bipartiteAbove (fun e u ↦ u ∈ F e) e = F e := by ext u; exact mem_filter.trans (and_iff_right_of_imp (fun h ↦ incl e h))
  have total := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun e u ↦ u ∈ F e) (s := R) (t := P)
  simp only [above] at total
  have sum : ∑ e ∈ R, (F e).card ≤ P.card*(Arow u).card := total.le.trans (sum_le_card_nsmul _ _ _ hm)
  have size : P.card ≤ n^4 := by
    rw [card_product,offDiag_card,offDiag_card]
    exact (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)).trans ((Nat.mul_le_mul (Nat.mul_le_mul hx hx) (Nat.mul_le_mul hy hy)).trans_eq (by ring))
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  refine ⟨_,ha,_,hb,Arow u,(filter_subset ..).trans sdiff_subset,?_,?_⟩
  · have sum' : R.card*E.card^4 ≤ 1024*n^4*∑ e ∈ R,(F e).card := by
      rw [mul_sum]; simpa using sum_le_sum (fun e he ↦ avail e he)
    calc E.card^5 = E.card*E.card^4 := by ring
         _ ≤ 2*(R.card*E.card^4) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ half
         _ ≤ 2*(1024*n^4*(n^4*(Arow u).card)) := Nat.mul_le_mul_left _ (sum'.trans (Nat.mul_le_mul_left _ (sum.trans (Nat.mul_le_mul_right _ size))))
         _ = _ := by ring
  · intro e he; obtain ⟨la,lb⟩ := mem_product.mp (mem_filter.mp he).2
    obtain ⟨l,r,_⟩ := mem_offDiag.mp la; obtain ⟨p,q,_⟩ := mem_offDiag.mp lb
    exact ⟨(mem_filter.mp l).2,(mem_filter.mp r).2,(mem_filter.mp p).2,(mem_filter.mp q).2⟩

end
end PacketStrata
