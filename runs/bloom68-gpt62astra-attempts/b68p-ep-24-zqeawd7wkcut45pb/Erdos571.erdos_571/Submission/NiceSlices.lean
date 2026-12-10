import Submission.Interfaces

/-! Contiguous slices of oriented paths and the fixed-position multiplicity estimate. -/

namespace E571.Nice
noncomputable section
open Finset SimpleGraph
open scoped Classical

variable {W : Type}

/-- The `j` edges starting at position `a`, with the inherited orientation. -/
def cut {n : ℕ} (p : Seq W n) (a j : ℕ) (h : a+j ≤ n) : Seq W j :=
  fun i => p ⟨a+i.val, by have := i.isLt; omega⟩

@[simp] theorem cut_all {n : ℕ} (p : Seq W n) : cut p 0 n (by omega) = p := by
  funext i; simp [cut]

@[simp] theorem cut_cut {n : ℕ} (p : Seq W n) (a j : ℕ) (h : a+j ≤ n)
    (b l : ℕ) (hb : b+l ≤ j) :
    cut (cut p a j h) b l hb = cut p (a+b) l (by omega) := by
  funext i; simp [cut, Nat.add_assoc]

theorem path_cut {G : SimpleGraph W} {n : ℕ} {p : Seq W n} (hp : Path G p)
    (a j : ℕ) (h : a+j ≤ n) : Path G (cut p a j h) := by
  constructor
  · intro i t he
    have hv := congrArg Fin.val (hp.1 he)
    apply Fin.ext
    exact Nat.add_left_cancel hv
  · intro i
    exact hp.2 ⟨a+i.val, by have := i.isLt; omega⟩

/-- Equality of two slices gives equality at each position of their common interval. -/
theorem eq_on_cut {n a j : ℕ} {p q : Seq W n} {h : a+j ≤ n}
    (he : cut p a j h = cut q a j h) (i : Fin (n+1)) (hl : a ≤ i.val) (hr : i.val ≤ a+j) :
    p i = q i := by
  let t : Fin (j+1) := ⟨i.val-a, by omega⟩
  have hi : (⟨a+t.val, by have := t.isLt; omega⟩ : Fin (n+1)) = i := by
    apply Fin.ext; dsimp [t]; omega
  simpa only [cut, hi] using congrFun he t

/-- The current families in the deletion process consist of paths and are closed under cuts. -/
structure Hereditary (G : SimpleGraph W) (Q : (j : ℕ) → Finset (Seq W j)) : Prop where
  path : ∀ {n p}, p ∈ Q n → Path G p
  slice : ∀ {n p}, p ∈ Q n → ∀ a j (h : a+j ≤ n), cut p a j h ∈ Q j

/-- Split at the specified vertex. The two endpoint-constrained pieces determine the path. -/
theorem card_split {Q : (j : ℕ) → Finset (Seq W j)} {G : SimpleGraph W}
    (hq : Hereditary G Q) {n : ℕ} (x y z : W) (i : Fin (n+1)) :
    (fiber₃ (Q n) x y z i).card ≤
      (fiber₂ (Q i.val) x z).card * (fiber₂ (Q (n-i.val)) z y).card := by
  classical
  have hi : i.val ≤ n := by omega
  let left (p : Seq W n) := cut p 0 i.val (by omega)
  let right (p : Seq W n) := cut p i.val (n-i.val) (by omega)
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => (left p,right p))
  · intro p hp
    obtain ⟨hp',hz⟩ := mem_filter.mp hp
    obtain ⟨hpQ,hx,hy⟩ := mem_filter.mp hp'
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨hq.slice hpQ 0 i.val (by omega),hx,?_⟩, mem_filter.mpr ⟨hq.slice hpQ i.val (n-i.val) (by omega),hz,?_⟩⟩
    · simpa [left, cut] using hz
    · simpa [right, cut, Nat.add_sub_of_le hi, Fin.last] using hy
  · intro p _ q _ he
    funext t
    by_cases ht : t.val ≤ i.val
    · exact eq_on_cut (a := 0) (j := i.val) (h := by omega) (congrArg Prod.fst he) t (by omega) (by omega)
    · exact eq_on_cut (a := i.val) (j := n-i.val) (h := by omega) (congrArg Prod.snd he) t (by omega) (by omega)

/-- For edges, the two endpoints already determine the whole sequence. -/
theorem edge_fiber (S : Finset (Seq W 1)) (x y : W) : (fiber₂ S x y).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨_,hp₀,hp₁⟩ := mem_filter.mp hp
  obtain ⟨_,hq₀,hq₁⟩ := mem_filter.mp hq
  funext i
  fin_cases i
  · exact hp₀.trans hq₀.symm
  · exact hp₁.trans hq₁.symm

end
end E571.Nice
