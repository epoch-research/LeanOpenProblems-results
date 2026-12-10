import Submission.CubeDefs

/-! Obstructions from four disjoint old rows avoiding a link. In the three-link
obstruction, two distinct vertices remain available for completing two of the links. -/
namespace Erdos1020.Blocks.Cube
open Finset Shift

variable {m : ℕ} {L C : Family m}

private lemma disjoint_cons {n : ℕ} {p : Finset (Fin m)} {v : Fin n → Finset (Fin m)}
    (hp : ∀ j, Disjoint p (v j)) (hv : Pairwise (fun i j => Disjoint (v i) (v j))) :
    Pairwise (fun i j => Disjoint ((Fin.cons p v : Fin (n+1) → Finset (Fin m)) i)
      ((Fin.cons p v : Fin (n+1) → Finset (Fin m)) j)) := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (h rfl).elim
  · exact hp _
  · exact (hp _).symm
  · exact hv (fun eq => h (congrArg Fin.succ eq))

private lemma block_rows (hl : Layers 4 4 L C) {a : Finset (Fin m)} (ha : a ∈ L)
    (v : Fin 4 → Finset (Fin m)) (hc : ∀ t, v t ∈ C) (hd : Pairwise (fun t u => Disjoint (v t) (v u)))
    (hav : ∀ t, Disjoint a (v t)) : False := by
  have inj : Function.Injective v := by
    intro t u h; by_contra hn
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (v t).card by rw [hl.coreSize _ (hc t)]; decide)
    exact disjoint_left.mp (hd hn) hp (h ▸ hp)
  apply hl.block _ ha (univ.image v)
  · intro e he; obtain ⟨t,_,rfl⟩ := mem_image.mp he; exact hc _
  · simp [card_image_of_injective _ inj]
  · intro e he f hf h
    obtain ⟨t,_,rfl⟩ := mem_image.mp he; obtain ⟨u,_,rfl⟩ := mem_image.mp hf
    exact hd (fun eq => h (congrArg v eq))
  · intro e he; obtain ⟨t,_,rfl⟩ := mem_image.mp he; exact hav _

/-- An old quad and three further disjoint old quads cannot all avoid a link. -/
lemma block_diagonal (hl : Layers 4 4 L C) {a p : Finset (Fin m)} (ha : a ∈ L) (hp : p ∈ C)
    (v : Fin 3 → Finset (Fin m)) (hc : ∀ t, v t ∈ C) (hd : Pairwise (fun t u => Disjoint (v t) (v u)))
    (hap : Disjoint a p) (hav : ∀ t, Disjoint a (v t)) (hpv : ∀ t, Disjoint p (v t)) : False :=
  block_rows hl ha (Fin.cons p v) (Fin.forall_fin_succ.mpr ⟨hp,hc⟩) (disjoint_cons hpv hd)
    (Fin.forall_fin_succ.mpr ⟨hap,hav⟩)

/-- Given two old quads and three links, all mutually disjoint, reserve link 0.
At most 17 vertices have been used; extend the other two links separately. -/
lemma block_three_links (hm : 19 ≤ m) (hl : Layers 4 4 L C) {p q : Finset (Fin m)}
    (hp : p ∈ C) (hq : q ∈ C) (hpq : Disjoint p q) (v : Fin 3 → Finset (Fin m))
    (hv : ∀ t, v t ∈ L) (hd : Pairwise (fun t u => Disjoint (v t) (v u)))
    (hpv : ∀ t, Disjoint p (v t)) (hqv : ∀ t, Disjoint q (v t)) : False := by
  let U := p ∪ q ∪ univ.biUnion v
  have hlen : (∑ t, (v t).card) = 9 := by simp [fun t => hl.linkSize _ (hv t)]
  have room : Fintype.card (Fin 2) ≤ Fintype.card ↥(Uᶜ) := by
    have h₁ := card_biUnion_le (s := univ) (t := v)
    have h₂ := card_union_le p q
    have h₃ : U.card ≤ (p ∪ q).card + (univ.biUnion v).card := card_union_le ..
    rw [hl.coreSize _ hp,hl.coreSize _ hq] at h₂
    simp only [Fintype.card_fin,Fintype.card_coe,card_compl]; omega
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le room
  let pt (j : Fin 2) : Fin m := (pick j).val
  have inj : Function.Injective pt := Subtype.val_injective.comp pick.injective
  have fresh (j : Fin 2) : pt j ∉ p ∧ pt j ∉ q ∧ ∀ t, pt j ∉ v t := by
    simpa [U,not_or,and_assoc] using (mem_compl.mp (pick j).property : pt j ∉ U)
  let e (j : Fin 2) := insert (pt j) (v j.succ)
  have ec (j) : e j ∈ C := hl.extend _ (hv j.succ) _ (subset_insert ..)
    (by rw [card_insert_of_notMem ((fresh j).2.2 _),hl.linkSize _ (hv _)])
  have ee : Pairwise (fun j k => Disjoint (e j) (e k)) := by
    intro j k hn
    refine disjoint_insert_left.mpr ⟨fun h => (mem_insert.mp h).elim (inj.ne hn) ((fresh j).2.2 _),
      disjoint_insert_right.mpr ⟨(fresh k).2.2 _,hd ?_⟩⟩
    exact (Fin.succ_injective _).ne hn
  have pe (j) : Disjoint p (e j) := disjoint_insert_right.mpr ⟨(fresh j).1,hpv _⟩
  have qe (j) : Disjoint q (e j) := disjoint_insert_right.mpr ⟨(fresh j).2.1,hqv _⟩
  have ve (j) : Disjoint (v 0) (e j) := disjoint_insert_right.mpr ⟨(fresh j).2.2 _,hd (Fin.succ_ne_zero _).symm⟩
  exact block_diagonal hl (hv 0) hp (Fin.cons q e) (Fin.forall_fin_succ.mpr ⟨hq,ec⟩)
    (disjoint_cons qe ee) (hpv 0).symm (Fin.forall_fin_succ.mpr ⟨(hqv 0).symm,ve⟩)
    (Fin.forall_fin_succ.mpr ⟨hpq,pe⟩)

end Erdos1020.Blocks.Cube
