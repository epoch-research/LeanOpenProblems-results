import Submission.PaletteCapacity10

/-! Rich book extraction on a non-bipartite ambient graph by bounded edge congestion. -/

namespace Erdos713.Books10

open Finset SimpleGraph
open scoped Classical

/-- A labeled copy of a book; validity on a particular underlying graph is a separate predicate. -/
structure Layout (V : Type*) (r : ℕ) where
  root : V
  anc : V
  near : Fin r → V
  far : Fin r → V
  deriving Fintype

variable {V : Type*} {r : ℕ}
namespace Layout

noncomputable def key (B : Layout V r) : Sym2 V := s(B.root,B.anc)

/-- The `3r+1` (at most) physical edges whose survival suffices for this exact book copy. -/
noncomputable def uses (B : Layout V r) : Finset (Sym2 V) :=
  insert B.key (((univ.image fun i ↦ s(B.root,B.near i)) ∪
    (univ.image fun i ↦ s(B.near i,B.far i))) ∪ (univ.image fun i ↦ s(B.far i,B.anc)))

/-- The geometry of `Realized`: all named vertices are distinct, except for the intended
    two vertices at the ends of all pages. -/
structure Realized (G : SimpleGraph V) (B : Layout V r) : Prop where
  spine : G.Adj B.root B.anc
  first : ∀ i, G.Adj B.root (B.near i)
  mid : ∀ i, G.Adj (B.near i) (B.far i)
  last : ∀ i, G.Adj (B.far i) B.anc
  noTurnA : ∀ i, B.root ≠ B.far i
  noTurnB : ∀ i, B.anc ≠ B.near i
  nearInj : Function.Injective B.near
  farInj : Function.Injective B.far
  apart : ∀ i j, B.near i ≠ B.far j

@[simp] theorem key_mem (B : Layout V r) : B.key ∈ B.uses := by simp [uses]
@[simp] theorem first_mem (B : Layout V r) (i : Fin r) : s(B.root,B.near i) ∈ B.uses := by
  simp only [uses, mem_insert, mem_union, mem_image, mem_univ, true_and]
  exact Or.inr (Or.inl (Or.inl ⟨i, rfl⟩))
@[simp] theorem mid_mem (B : Layout V r) (i : Fin r) : s(B.near i,B.far i) ∈ B.uses := by
  simp only [uses, mem_insert, mem_union, mem_image, mem_univ, true_and]
  exact Or.inr (Or.inl (Or.inr ⟨i, rfl⟩))
@[simp] theorem last_mem (B : Layout V r) (i : Fin r) : s(B.far i,B.anc) ∈ B.uses := by
  simp only [uses, mem_insert, mem_union, mem_image, mem_univ, true_and]
  exact Or.inr (Or.inr ⟨i, rfl⟩)

theorem card_uses_le (B : Layout V r) : B.uses.card ≤ 3*r+1 := by
  classical
  unfold uses
  grw [card_insert_le, card_union_le, card_union_le, card_image_le, card_image_le, card_image_le]
  simp only [card_univ, Fintype.card_fin]
  omega

theorem only_used_edges (B : Layout V r) {G : SimpleGraph V} (h : B.Realized G) :
    (↑B.uses : Set (Sym2 V)) ⊆ G.edgeSet := by
  rintro e he
  simp only [uses, mem_coe, mem_insert, mem_union, mem_image, mem_univ, true_and] at he
  rcases he with rfl | ((⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩)
  · exact h.spine
  · exact h.first i
  · exact h.mid i
  · exact h.last i

theorem Realized.mono {G H : SimpleGraph V} {B : Layout V r} (h : B.Realized G) (hle : G ≤ H) :
    B.Realized H :=
  ⟨hle h.spine, fun i ↦ hle (h.first i), fun i ↦ hle (h.mid i), fun i ↦ hle (h.last i),
   h.noTurnA, h.noTurnB, h.nearInj, h.farInj, h.apart⟩

lemma delete_realized {G : SimpleGraph V} {B : Layout V r} (D : Finset (Sym2 V)) :
    B.Realized (G.deleteEdges D) ↔ B.Realized G ∧ Disjoint B.uses D := by
  constructor
  · intro h
    refine ⟨h.mono (G.deleteEdges_le _), disjoint_left.mpr fun {x} hx ↦ ?_⟩
    exact (show x ∈ G.edgeSet \ (D:Set _) by
      simpa only [← edgeSet_deleteEdges] using B.only_used_edges h hx).2
  · rintro ⟨h,hD⟩
    constructor
    · exact deleteEdges_adj.mpr ⟨h.spine, disjoint_left.mp hD (B.key_mem)⟩
    · exact fun i ↦ deleteEdges_adj.mpr ⟨h.first i, disjoint_left.mp hD (B.first_mem i)⟩
    · exact fun i ↦ deleteEdges_adj.mpr ⟨h.mid i, disjoint_left.mp hD (B.mid_mem i)⟩
    · exact fun i ↦ deleteEdges_adj.mpr ⟨h.last i, disjoint_left.mp hD (B.last_mem i)⟩
    · exact h.noTurnA
    · exact h.noTurnB
    · exact h.nearInj
    · exact h.farInj
    · exact h.apart

/-- Reorient a book at the other endpoint of its anchor edge. -/
def swap (B : Layout V r) : Layout V r := ⟨B.anc,B.root,B.far,B.near⟩

@[simp] theorem swap_swap (B : Layout V r) : B.swap.swap = B := rfl
@[simp] theorem swap_key (B : Layout V r) : B.swap.key = B.key := Sym2.eq_swap
@[simp] theorem swap_realized {G : SimpleGraph V} (B : Layout V r) : B.swap.Realized G ↔ B.Realized G := by
  have flip (C : Layout V r) (h : C.Realized G) : C.swap.Realized G :=
    ⟨h.spine.symm, fun i ↦ (h.last i).symm, fun i ↦ (h.mid i).symm, fun i ↦ (h.first i).symm,
     h.noTurnB, h.noTurnA, h.farInj, h.nearInj, fun i j ↦ (h.apart j i).symm⟩
  exact ⟨flip B.swap, flip B⟩

@[simp] theorem swap_uses (B : Layout V r) : B.swap.uses = B.uses := by
  classical
  ext z
  simp only [uses, mem_insert, swap_key, mem_union, mem_image, mem_univ, true_and]
  change (_ ∨ ((∃ i, s(B.anc, B.far i) = z) ∨ ∃ i, s(B.far i, B.near i) = z) ∨
    ∃ i, s(B.near i, B.root) = z) ↔ _
  simp only [Sym2.eq_swap (a:=B.anc), Sym2.eq_swap (b:=B.root)]
  constructor
  · rintro (h | ((⟨i,hi⟩ | ⟨i,hi⟩) | ⟨i,hi⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨i, hi⟩)
    · exact Or.inr (Or.inl (Or.inr ⟨i, Sym2.eq_swap.trans hi⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨i, hi⟩))
  · rintro (h | ((⟨i,hi⟩ | ⟨i,hi⟩) | ⟨i,hi⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨i, hi⟩)
    · exact Or.inr (Or.inl (Or.inr ⟨i, Sym2.eq_swap.trans hi⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨i, hi⟩))

end Layout

section Rich
variable [Fintype V]

/-- A width-`r` book is prohibited exactly when no such layout is realized. -/
def NoBook (G : SimpleGraph V) (r : ℕ) : Prop := ∀ B : Layout V r, ¬ B.Realized G

/-- A deletion set destroying all width-`r` books and a bounded-edge-load family of realized
    books, with distinct anchor edges and twice as many anchor edges as half the deletion set. -/
theorem delete_or_many (G : SimpleGraph V) (r : ℕ) :
    ∃ S : Finset (Layout V r), ∃ D ⊆ G.edgeFinset,
      Set.InjOn Layout.key (↑S : Set (Layout V r)) ∧
      (∀ B ∈ S, B.Realized G) ∧
      (∀ e : Sym2 V, PaletteCapacity.load Layout.uses S e ≤ 3*r+1) ∧
      D.card ≤ 2*S.card ∧ NoBook (G.deleteEdges D) r := by
  classical
  let _ : DecidableEq (Sym2 V) := Classical.decEq _
  let pool : Finset (Layout V r) := univ.filter (Layout.Realized G)
  let k := 3*r+1
  obtain ⟨S, hS, U, hsep, hcong, hB, hrem⟩ :=
    PaletteCapacity.exists_blocked pool Layout.key Layout.uses k k (fun a _ ↦ a.card_uses_le)
  have hk : 0 < k := Nat.succ_pos _
  have hsize : U.card ≤ S.card := Nat.le_of_mul_le_mul_right hB hk
  let D := (U ∪ S.image Layout.key) ∩ G.edgeFinset
  refine ⟨S,D, inter_subset_right, hsep, (fun B h ↦ (mem_filter.mp (hS h)).2), hcong, ?_, ?_⟩
  · calc
      D.card ≤ (U ∪ S.image Layout.key).card := card_le_card inter_subset_left
      _ ≤ U.card + (S.image Layout.key).card := card_union_le _ _
      _ ≤ 2*S.card := by have h := card_image_le (s:=S) (f:=Layout.key); omega
  · intro B h
    have ⟨hBg,hD⟩ := (Layout.delete_realized D).mp h
    have hsr : B.uses ⊆ G.edgeFinset := fun x hx ↦ mem_edgeFinset.mpr (B.only_used_edges hBg hx)
    have hUS : Disjoint B.uses U := disjoint_left.mpr fun {e} he hU ↦
      disjoint_left.mp hD he (mem_inter.mpr ⟨mem_union_left _ hU,hsr he⟩)
    have hkey := hrem B (mem_filter.mpr ⟨mem_univ _,hBg⟩) hUS
    obtain ⟨b,hb,hkey'⟩ := mem_image.mp hkey
    exact Finset.disjoint_left.mp hD B.key_mem (mem_inter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨b,hb,hkey'⟩),hsr B.key_mem⟩)

end Rich
end Erdos713.Books10
