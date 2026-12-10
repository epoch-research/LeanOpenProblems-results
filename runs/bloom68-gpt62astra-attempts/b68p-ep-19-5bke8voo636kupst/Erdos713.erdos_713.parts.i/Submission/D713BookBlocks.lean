import Submission.D713BookClean

/-! Extract a base graph from a partition into clone sets. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
open SimpleGraph Finset Function
open scoped Classical
namespace D713.BookBounds
variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem squareFree_of_blow {W : Type*} {G : SimpleGraph W} {k : ℕ} (hk : 0 < k)
    (Q : SimpleGraph V) (hf : (bookCount k).Free G) (hQ : blow Q k ⊑ G) : SquareFree Q := by
  classical
  intro x y u v hxy hxu hyu hxv hyv
  by_contra huv
  apply hf; apply IsContained.trans _ hQ
  let s := 2*k-1+1
  have hle : bookCount k ≤ completeBipartiteGraph (Fin s) (Fin s) := by
    rintro (i|i) (j|j) h <;> simp_all [Book, bookCount, fromRel, completeBipartiteGraph]
  apply IsContained.trans (IsContained.of_le hle)
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨({x,y} : Finset V) ×ˢ (univ : Finset (Fin k)), ({u,v} : Finset V) ×ˢ univ, ?_, ?_, ?_⟩
  · simp [hxy,s]; omega
  · simp [huv,s]; omega
  · rintro ⟨a,i⟩ ha ⟨b,j⟩ hb
    simp only [mem_coe,mem_product,mem_insert,mem_singleton,mem_univ,and_true] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> assumption

theorem card_blow_edges (Q : SimpleGraph V) (k : ℕ) : (blow Q k).edgeFinset.card = k^2*Q.edgeFinset.card := by
  classical
  have eq (z : V × Fin k) : nbr (blow Q k) z = nbr Q z.1 ×ˢ (univ : Finset (Fin k)) := by ext; simp
  have h := nbr_handshake (blow Q k)
  simp_rw [eq, card_product, card_univ, Fintype.card_fin] at h
  rw [Fintype.sum_prod_type] at h
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum,← sum_mul,nbr_handshake] at h
  nlinarith only [h]

/-- `A` is partitioned by its `T`-classes; put an edge in `Q` for each *complete* block.
`F` keeps all original vertices, including those omitted from the partition. -/
theorem full_blocks {k : ℕ} (hk : 0 < k) (G : SimpleGraph V) (A : Finset V) (T : V → Finset V)
    (size : ∀ v ∈ A, (T v).card = k) (self : ∀ v ∈ A, v ∈ T v)
    (closed : ∀ v ∈ A, ∀ w ∈ T v, w ∈ A ∧ T w = T v) :
    ∃ (m : ℕ) (Q : SimpleGraph (Fin m)) (F : SimpleGraph V), m*k = A.card ∧ blow Q k ⊑ G ∧ F ≤ G ∧
      F.edgeFinset.card = k^2*Q.edgeFinset.card ∧
      ∀ v ∈ A, ∀ x ∈ A, G.IsCompleteBetween (T v) (T x) → F.Adj v x := by
  classical
  let P := A.image T
  let m := P.card
  let idx := P.equivFinOfCardEq (rfl : P.card = m)
  let S (i : Fin m) : Finset V := (idx.symm i).1
  have rep (i) : ∃ v ∈ A, T v = S i := mem_image.mp (idx.symm i).2
  have prop (i) : (S i).card = k ∧ ∀ w ∈ S i, w ∈ A ∧ T w = S i := by
    obtain ⟨v,hv,hs⟩ := rep i; rw [← hs]; exact ⟨size _ hv,closed _ hv⟩
  have injS : Injective S := Subtype.val_injective.comp idx.symm.injective
  let ix (i) := (S i).equivFinOfCardEq (prop i).1
  let f (z : Fin m × Fin k) : V := ((ix z.1).symm z.2).val
  have hm (z) : f z ∈ S z.1 := ((ix z.1).symm z.2).property
  have cover {v} (hv : v ∈ A) : ∃ z, f z = v := by
    let i := idx ⟨T v,mem_image_of_mem _ hv⟩
    have eq : S i = T v := congrArg Subtype.val (idx.symm_apply_apply _)
    let a : S i := ⟨v,eq ▸ self v hv⟩
    exact ⟨(i,ix i a),congrArg Subtype.val ((ix i).symm_apply_apply a)⟩
  have inj : Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    have hi := ((prop i).2 _ (hm (i,a))).2
    have hj := ((prop j).2 _ (hm (j,b))).2
    rw [he] at hi
    obtain rfl := injS (hi.symm.trans hj)
    exact Prod.ext rfl ((ix i).symm.injective (Subtype.ext he))
  let Q : SimpleGraph (Fin m) := {
    Adj i j := G.IsCompleteBetween (S i) (S j)
    symm := ⟨fun _ _ h ↦ fun a ha b hb ↦ (h hb ha).symm⟩
    loopless := ⟨fun i h ↦ by obtain ⟨a,ha⟩ := card_pos.mp (hk.trans_eq (prop i).1.symm); exact (h ha ha).ne rfl⟩ }
  let emb : (Fin m × Fin k) ↪ V := ⟨f,inj⟩
  let F := (blow Q k).map emb
  have hom {z w} (h : (blow Q k).Adj z w) : G.Adj (f z) (f w) := h (hm z) (hm w)
  have eqA : univ.image f = A := by ext v; simp only [mem_image,mem_univ,true_and]; exact ⟨fun ⟨z,h⟩ ↦ h ▸ ((prop z.1).2 _ (hm z)).1,cover⟩
  refine ⟨m,Q,F,?_,⟨⟨⟨f,hom⟩,inj⟩⟩,?_,?_,?_⟩
  · rw [← eqA,card_image_of_injective _ inj]; simp
  · intro a b h; obtain ⟨z,w,hzw,rfl,rfl⟩ := (map_adj emb _ _ _).mp h; exact hom hzw
  · convert! (card_edgeFinset_map emb (blow Q k)).trans (card_blow_edges Q k) using 2
    ext e; simp only [mem_edgeFinset]; rfl
  · intro v hv x hx h
    obtain ⟨z,rfl⟩ := cover hv; obtain ⟨w,rfl⟩ := cover hx
    rw [((prop z.1).2 _ (hm z)).2,((prop w.1).2 _ (hm w)).2] at h
    exact map_adj_apply.mpr (show (blow Q k).Adj z w from h)

/-- Pay for each missing edge by a bad directed incidence at one of its two ends. -/
theorem edge_charge (G F : SimpleGraph V) (B : V → Finset V)
    (cover : ∀ v x, G.Adj v x → F.Adj v x ∨ x ∈ B v ∨ v ∈ B x) :
    G.edgeFinset.card ≤ F.edgeFinset.card + ∑ v, (B v).card := by
  classical
  let I v := univ.filter fun x ↦ v ∈ B x
  have sub (v) : nbr G v ⊆ (nbr F v ∪ B v) ∪ I v := by
    intro x hx; rcases cover v x (mem_nbr.mp hx) with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_nbr.mpr h))
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have h (v) : (nbr G v).card ≤ (nbr F v).card + (B v).card + (I v).card :=
    (card_le_card (sub v)).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have sw : ∑ v, (I v).card = ∑ v, (B v).card := by
    calc _ = ∑ v, ∑ x, if v ∈ B x then 1 else 0 := by simp only [I,card_filter]
         _ = _ := by rw [sum_comm]; simp
  have hh := sum_le_sum (s := univ) fun v _ ↦ h v
  simp only [sum_add_distrib,nbr_handshake,sw] at hh; omega

end D713.BookBounds
