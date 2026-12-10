import Submission.Core

/-! Ordered vertex strings, contiguous pieces, and path operations. Length always means
number of edges. No proof or graph is part of the data counted. -/
namespace E571

abbrev StringPath (V : Type) (n : ℕ) := Fin (n+1) → V

namespace StringPath

variable {V : Type} {n m j : ℕ}

def Edges (G : SimpleGraph V) (p : StringPath V n) : Prop :=
  ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)

def first (p : StringPath V n) := p 0
def last (p : StringPath V n) := p (Fin.last n)

def piece (p : StringPath V n) (a j : ℕ) (h : a+j ≤ n) : StringPath V j :=
  fun i => p ⟨a+i.val, by omega⟩

theorem edges_piece {G : SimpleGraph V} {p : StringPath V n} (hp : Edges G p)
    (a j : ℕ) (h : a+j ≤ n) : Edges G (piece p a j h) :=
  fun i => hp ⟨a+i.val, by omega⟩

theorem piece_piece (p : StringPath V n) {a b j m : ℕ} (h : a+j ≤ n) (h' : b+m ≤ j) :
    piece (piece p a j h) b m h' = piece p (a+b) m (by omega) := by
  funext i; apply congrArg p; apply Fin.ext; simp; omega

theorem piece_injective {p : StringPath V n} (hp : Function.Injective p)
    (a j : ℕ) (h : a+j ≤ n) : Function.Injective (piece p a j h) := by
  intro i j hij; apply Fin.ext; exact Nat.add_left_cancel (congrArg Fin.val (hp hij))

theorem eq_of_pieces {p q : StringPath V n} {a : ℕ} (h : a ≤ n)
    (h₁ : piece p 0 a (by omega) = piece q 0 a (by omega))
    (h₂ : piece p a (n-a) (by omega) = piece q a (n-a) (by omega)) : p = q := by
  funext i
  by_cases hi : i.val ≤ a
  · simpa [piece] using congrFun h₁ ⟨i.val, by omega⟩
  · have := congrFun h₂ ⟨i.val-a, by omega⟩
    simpa [piece, Nat.add_sub_of_le (by omega : a ≤ i.val)] using this

def rev (p : StringPath V n) : StringPath V n := fun i => p i.rev

@[simp] theorem rev_first (p : StringPath V n) : first (rev p) = last p := by simp [first, last, rev]
@[simp] theorem rev_last (p : StringPath V n) : last (rev p) = first p := by simp [first, last, rev]
@[simp] theorem rev_rev (p : StringPath V n) : rev (rev p) = p := by funext i; simp [rev]

theorem edges_rev {G : SimpleGraph V} {p : StringPath V n} (h : Edges G p) : Edges G (rev p) := by
  intro i; simpa [rev, Fin.rev_castSucc, Fin.rev_succ] using (h i.rev).symm

def verts [DecidableEq V] (p : StringPath V n) : Finset V := Finset.univ.image p

@[simp] theorem mem_verts [DecidableEq V] {x : V} {p : StringPath V n} :
    x ∈ verts p ↔ ∃ i, p i = x := by simp [verts]

theorem card_verts_le [DecidableEq V] (p : StringPath V n) : (verts p).card ≤ n+1 :=
  Finset.card_image_le.trans (by simp)

/-- The whole path is injective, and only its endpoint positions may belong to `Z`. -/
def Clear (p : StringPath V n) (Z : Finset V) : Prop := Function.Injective p ∧
  ∀ i : Fin (n+1), 0 < i.val → i.val < n → p i ∉ Z

def Link (G : SimpleGraph V) (n : ℕ) (x y : V) (Z : Finset V) : Prop :=
  ∃ p : StringPath V n, first p = x ∧ last p = y ∧ Edges G p ∧ Clear p Z

theorem clear_mono {p : StringPath V n} {Z Z' : Finset V} (h : Clear p Z') (hs : Z ⊆ Z') :
    Clear p Z := ⟨h.1, fun i hi hj hx => h.2 i hi hj (hs hx)⟩

theorem link_mono {G : SimpleGraph V} {x y : V} {Z Z' : Finset V}
    (h : Link G n x y Z') (hs : Z ⊆ Z') : Link G n x y Z := by
  obtain ⟨p, a, b, c, f⟩ := h; exact ⟨p, a, b, c, clear_mono f hs⟩

theorem link_symm {G : SimpleGraph V} {x y : V} {Z : Finset V}
    (h : Link G n x y Z) : Link G n y x Z := by
  obtain ⟨p, a, b, c, f, g⟩ := h
  refine ⟨rev p, (rev_first p).trans b, (rev_last p).trans a, edges_rev c,
    f.comp Fin.rev_injective, fun i hi hj => g i.rev ?_ ?_⟩ <;> simp only [Fin.val_rev] <;> omega

end StringPath
end E571
