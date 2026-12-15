import Submission.Extend

/-! Restricted model over a countable set of points. -/
namespace EP713.Tower
open Finset
open scoped Classical
noncomputable section
variable (T : Tower) (S : Set T.Point)
scoped instance (priority := high) decPoints : DecidableEq S := fun a b => Classical.propDecidable (a=b)

def subgraph : SimpleGraph S := T.graph.comap Subtype.val

def subrank (A : Finset S) := T.rank (A.image Subtype.val)

def Related {n : ℕ} (a b : Fin n → S) : Prop :=
  T.Twin (Subtype.val ∘ a) (Subtype.val ∘ b)

/-- Every one-point extension can be copied within the set, without losing
rank over any prescribed finite set. -/
def Rich : Prop :=
  ∀ {n : ℕ} (a b : Fin n → S), T.Related S a b → ∀ (x : S) (B : Finset S),
    ∃ y : S, T.Related S (vect x a) (vect y b) ∧
        T.subrank S (insert y B) - T.subrank S B ≥
        T.subrank S (insert x (pts a)) - T.subrank S (pts a)

lemma subrank_pts {n : ℕ} (a : Fin n → S) :
    T.subrank S (pts a) = T.dim (Subtype.val ∘ a) := by
  rw [subrank, ← T.rank_pts, pts, pts, image_image]

lemma subrank_insert_pts {n : ℕ} (a : Fin n → S) (x : S) :
    T.subrank S (insert x (pts a)) - T.subrank S (pts a) = T.sd x (Subtype.val ∘ a) := by
  rw [← pts_vect, T.subrank_pts, T.subrank_pts]
  have h : Subtype.val ∘ vect x a = vect x.val (Subtype.val ∘ a) := by
    ext i : 1
    cases i using Fin.cases <;> rfl
  rw [h, T.dim_chain, add_sub_cancel_left]

lemma related_pull {n m : ℕ} {a b : Fin n → S} (h : T.Related S a b) (f : Fin m → Fin n) :
    T.Related S (a ∘ f) (b ∘ f) := T.twin_pull h f

lemma related_eq {n : ℕ} {a b : Fin n → S} (h : T.Related S a b) (j l : Fin n) :
    a j = a l ↔ b j = b l := by
  rw [← Subtype.val_inj, ← Subtype.val_inj (a := b j)]
  exact T.twin_eq h j l

lemma related_adj {n : ℕ} {a b : Fin n → S} (h : T.Related S a b) (j l : Fin n) :
    (T.subgraph S).Adj (a j) (a l) ↔ (T.subgraph S).Adj (b j) (b l) := T.twin_adj h j l

lemma related_dim {n : ℕ} {a b : Fin n → S} (h : T.Related S a b) :
    T.subrank S (pts a) = T.subrank S (pts b) := by
  rw [T.subrank_pts, T.subrank_pts]
  exact T.twin_dim h

lemma subrank_isDim : IsDim (T.subrank S) := by
  constructor
  · simp [subrank, T.rank_isDim.empty]
  · exact fun h => T.rank_mono (image_mono _ h)
  · intro A B
    unfold subrank
    rw [image_union, image_inter _ _ Subtype.val_injective]
    exact T.rank_isDim.submod _ _

end
end EP713.Tower
