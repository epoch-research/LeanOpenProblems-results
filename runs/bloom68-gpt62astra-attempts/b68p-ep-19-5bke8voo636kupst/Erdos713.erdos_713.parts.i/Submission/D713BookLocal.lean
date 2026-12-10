import Submission.D713Interfaces

/-! Packing and covering the pages at a single spine. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph Finset Function
open scoped Classical

namespace D713.BookBounds

variable {V : Type*} {G : SimpleGraph V} {v x : V}

/-- `a` belongs to the left part of the book, like `v`; `b` belongs to the right. -/
def Page (G : SimpleGraph V) (v x a b : V) : Prop :=
  G.Adj x a ∧ G.Adj a b ∧ G.Adj v b ∧ a ≠ v ∧ b ≠ x

structure Packing (G : SimpleGraph V) (v x : V) (s : ℕ) where
  L : Fin s → V
  R : Fin s → V
  injL : Injective L
  injR : Injective R
  sep : ∀ i j, L i ≠ R j
  page : ∀ i, Page G v x (L i) (R i)

theorem Packing.contained {s : ℕ} (P : Packing G v x s) (hvx : G.Adj v x) : Book s ⊑ G := by
  let L : Fin (s+1) → V := Fin.cons v P.L
  let R : Fin (s+1) → V := Fin.cons x P.R
  have hl : Injective L := Fin.cons_injective_of_injective (fun ⟨i,hi⟩ ↦ (P.page i).2.2.2.1 hi) P.injL
  have hr : Injective R := Fin.cons_injective_of_injective (fun ⟨i,hi⟩ ↦ (P.page i).2.2.2.2 hi) P.injR
  have sep : ∀ i j, L i ≠ R j := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact hvx.ne
    · exact (P.page _).2.2.1.ne
    · exact (P.page _).1.ne.symm
    · exact P.sep _ _
  have flag {i j : Fin (s+1)} (h : i = 0 ∨ j = 0 ∨ i = j) : G.Adj (L i) (R j) := by
    rcases h with rfl | rfl | rfl
    · cases j using Fin.cases
      · exact hvx
      · exact (P.page _).2.2.1
    · cases i using Fin.cases
      · exact hvx
      · exact (P.page _).1.symm
    · cases i using Fin.cases
      · exact hvx
      · exact (P.page _).2.1
  refine ⟨⟨⟨Sum.elim L R, ?_⟩, Sum.elim_injective.mpr ⟨hl, hr, sep⟩⟩⟩
  rintro (i|i) (j|j) h
  · simp [Book, fromRel] at h
  · exact flag (book_flag.mp h)
  · exact (flag (book_flag.mp h.symm)).symm
  · simp [Book, fromRel] at h

/-- A book-free edge has a set of at most `2(t-1)` vertices hitting every page interior. -/
theorem page_cover {t : ℕ} (hf : (Book t).Free G) (hvx : G.Adj v x) :
    ∃ A : Finset V, A.card ≤ 2*(t-1) ∧ ∀ a b, Page G v x a b → a ∈ A ∨ b ∈ A := by
  classical
  by_contra! hn
  have build (s : ℕ) (hs : s ≤ t) : Nonempty (Packing G v x s) := by
    induction s with
    | zero => exact ⟨⟨Fin.elim0, Fin.elim0, (fun i ↦ Fin.elim0 i), (fun i ↦ Fin.elim0 i), (fun i ↦ Fin.elim0 i), (fun i ↦ Fin.elim0 i)⟩⟩
    | succ s ih =>
      obtain ⟨P⟩ := ih (by omega)
      let A := univ.image P.L ∪ univ.image P.R
      have hc : A.card ≤ 2*(t-1) := calc
        _ ≤ (univ.image P.L).card + (univ.image P.R).card := card_union_le ..
        _ ≤ s + s := by simpa only [card_univ, Fintype.card_fin] using Nat.add_le_add (card_image_le (s := univ) (f := P.L)) (card_image_le (s := univ) (f := P.R))
        _ ≤ _ := by omega
      obtain ⟨a,b,hab,ha,hb⟩ := hn A hc
      simp only [A, mem_union, mem_image, mem_univ, true_and, not_or, not_exists] at ha hb
      refine ⟨⟨Fin.cons a P.L, Fin.cons b P.R,
        Fin.cons_injective_of_injective (fun ⟨i,hi⟩ ↦ ha.1 i hi) P.injL,
        Fin.cons_injective_of_injective (fun ⟨i,hi⟩ ↦ hb.2 i hi) P.injR, ?_, ?_⟩⟩
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact hab.2.1.ne
        · exact fun h ↦ ha.2 _ h.symm
        · exact hb.1 _
        · exact P.sep _ _
      · intro i
        cases i using Fin.cases
        · exact hab
        · exact P.page _
  exact hf ((build t le_rfl).some.contained hvx)

variable [Fintype V]

noncomputable def nbr (G : SimpleGraph V) (x : V) : Finset V := G.neighborFinset x
noncomputable def cn (G : SimpleGraph V) (v w : V) : Finset V := nbr G v ∩ nbr G w
@[simp] theorem mem_nbr {w : V} : w ∈ nbr G v ↔ G.Adj v w := G.mem_neighborFinset ..
@[simp] theorem mem_cn {w z : V} : z ∈ cn G v w ↔ G.Adj v z ∧ G.Adj w z := by simp [cn]
theorem cn_comm (v w : V) : cn G v w = cn G w v := inter_comm ..

def Rich (G : SimpleGraph V) (M : ℕ) (v w : V) : Prop := v ≠ w ∧ M ≤ (cn G v w).card
theorem rich_comm {M : ℕ} {w : V} : Rich G M v w ↔ Rich G M w v := by simp [Rich, cn_comm v w, ne_comm]
noncomputable def extra (G : SimpleGraph V) (M : ℕ) (v x : V) : Finset V :=
  (nbr G x).filter (Rich G M v)
@[simp] theorem mem_extra {M : ℕ} {w : V} : w ∈ extra G M v x ↔ G.Adj x w ∧ Rich G M v w := by simp [extra]

/-- The union (not the sum!) of the two extra-label sets at an edge has size less than `t`. -/
theorem union_extra_lt {t M : ℕ} (hM : 2*t+2 ≤ M) (hf : (Book t).Free G) (hvx : G.Adj v x) :
    (extra G M v x ∪ extra G M x v).card < t := by
  classical
  by_contra! hc
  obtain ⟨W,hW,hs⟩ := exists_subset_card_eq hc
  let e := W.equivFinOfCardEq hs
  let a (i : Fin t) : V := (e.symm i).val
  have ha (i : Fin t) : a i ∈ W := (e.symm i).property
  have ia : Injective a := Subtype.val_injective.comp e.symm.injective
  let p (i : Fin t) := a i ∈ extra G M v x
  have sides (i : Fin t) : a i ∈ extra G M v x ∨ a i ∈ extra G M x v := mem_union.mp (hW (ha i))
  let C (i : Fin t) := if p i then cn G v (a i) else cn G x (a i)
  let F := insert v (insert x W)
  have hF : F.card ≤ t+2 := by dsimp [F]; have := card_insert_le v (insert x W); have := card_insert_le x W; omega
  have hC (i : Fin t) : M ≤ (C i).card := by
    dsimp [C]; split_ifs with h
    · exact (mem_extra.mp h).2.2
    · exact (mem_extra.mp ((sides i).resolve_left h)).2.2
  let T (i : Fin t) := C i \ F
  have hT (i : Fin t) : t ≤ (T i).card := (show t ≤ (C i).card - F.card by have := hC i; omega).trans (le_card_sdiff F (C i))
  have hall (s : Finset (Fin t)) : s.card ≤ (s.biUnion T).card := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    · exact (card_finset_fin_le s).trans ((hT i).trans (card_le_card (subset_biUnion_of_mem T hi)))
  obtain ⟨b,ib,hb⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  have bc (i) := (mem_sdiff.mp (hb i)).1
  have bf (i) : b i ≠ v ∧ b i ≠ x ∧ b i ∉ W := by simpa [F] using (mem_sdiff.mp (hb i)).2
  have ab (i j) : a i ≠ b j := fun h ↦ (bf j).2.2 (h ▸ ha i)
  let L i := if p i then a i else b i
  let R i := if p i then b i else a i
  have il : Injective L := by intro i j; dsimp [L]; split_ifs <;> solve | exact ia.eq_iff.mp | exact ib.eq_iff.mp | exact fun h ↦ (ab _ _ h).elim | exact fun h ↦ (ab _ _ h.symm).elim
  have ir : Injective R := by intro i j; dsimp [R]; split_ifs <;> solve | exact ia.eq_iff.mp | exact ib.eq_iff.mp | exact fun h ↦ (ab _ _ h).elim | exact fun h ↦ (ab _ _ h.symm).elim
  have sep (i j) : L i ≠ R j := by
    dsimp [L, R]; split_ifs <;> first | exact ab _ _ | exact (ab _ _).symm | intro h; have := ia h; subst_vars; contradiction | intro h; have := ib h; subst_vars; contradiction
  apply hf
  apply Packing.contained (Packing.mk L R il ir sep ?_) hvx
  intro i
  by_cases h : p i
  · have hu := mem_extra.mp h
    have hz := mem_cn.mp (show b i ∈ cn G v (a i) by simpa [C,h] using bc i)
    simpa [L,R,h] using (show Page G v x (a i) (b i) from ⟨hu.1, hz.2, hz.1, hu.2.1.symm, (bf i).2.1⟩)
  · have hu := mem_extra.mp ((sides i).resolve_left h)
    have hz := mem_cn.mp (show b i ∈ cn G x (a i) by simpa [C,h] using bc i)
    simpa [L,R,h] using (show Page G v x (b i) (a i) from ⟨hz.1, hz.2.symm, hu.1, (bf i).1, hu.2.1.symm⟩)

end D713.BookBounds
