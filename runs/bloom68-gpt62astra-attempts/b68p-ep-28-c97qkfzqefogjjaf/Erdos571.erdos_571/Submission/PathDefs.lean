import Submission.Frame

namespace E571
open SimpleGraph Finset

abbrev Vec (W : Type) (l : ℕ) := Fin (l+1) → W

def IsPath {W : Type} (G : SimpleGraph W) {l : ℕ} (p : Vec W l) : Prop :=
  Function.Injective p ∧ ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)

def Rich {W : Type} (G : SimpleGraph W) (l M : ℕ) (x y : W) : Prop :=
  ∃ p : Fin M → Vec W l, (∀ a, IsPath G (p a) ∧ p a 0 = x ∧ p a (Fin.last l) = y) ∧
    ∀ a b, a ≠ b → ∀ i j, i ≠ 0 → i ≠ Fin.last l → p a i ≠ p b j

open scoped Classical in
noncomputable def richPairs {W : Type} [Fintype W] (G : SimpleGraph W) (l M : ℕ) (v : W) (Y : Finset W) : ℕ :=
  (((G.neighborFinset v) ×ˢ Y).filter (fun xy => Rich G l M xy.1 xy.2)).card

/-- With `l` fixed and `D` an upper degree bound, a heavy rectangle forces the anchored pattern. -/
def RichForces (S : Shape) (k : ℕ) : Prop :=
  ∀ (l : ℕ), 2 ≤ l → l ≤ k+1 → ∀ b : ℕ, ∃ M D₀ : ℕ,
    ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (D : ℕ),
    D₀ ≤ D → (∀ w, G.degree w ≤ D) → ∀ (v : W) (Y : Finset W), Y.card ≤ D^(l-1) →
    D^l ≤ b * richPairs G l M v Y → S.Anchored k G

open scoped Classical in
/-- Combinatorial conclusion of deleting paths with overrepresented subpaths. -/
def CleanPaths (S : Shape) (k K : ℕ) : Prop := ∃ B d₀ : ℕ,
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ),
  d₀ ≤ d → (∀ w, d ≤ G.degree w ∧ G.degree w ≤ K*d) → ¬ S.Anchored k G →
  ∃ A : Finset (Vec W (k+3)),
    Fintype.card W * d^(k+3) ≤ B * A.card ∧ (∀ p ∈ A, IsPath G p) ∧
    (∀ x y z, ∀ i : Fin (k+4), 1 < i.val → i.val < k+2 →
      (A.filter (fun p => p 0 = x ∧ p (Fin.last (k+3)) = y ∧ p i = z)).card ≤ B) ∧
    (∀ x y a b, (A.filter (fun p => p 0 = x ∧ p (Fin.last (k+3)) = y ∧ p 1 = a ∧
      p ⟨k+2,by omega⟩ = b)).card ≤ B)

/-- Vertices of a full tree, named by reverse root paths. -/
abbrev Node (m l : ℕ) := {w : List (Fin m) // w.length ≤ l}

def Fan {W : Type} (G : SimpleGraph W) (l M m : ℕ) : Prop :=
  ∃ f : (Unit ⊕ (Fin m ⊕ Node m l)) ↪ W,
    (∀ i, G.Adj (f (.inl ())) (f (.inr (.inl i)))) ∧
    (∀ (w : Node m l) (i : Fin m) (h : w.val.length < l),
      G.Adj (f (.inr (.inr w))) (f (.inr (.inr ⟨i :: w.val, by simpa using h⟩)))) ∧
    ∀ i (w : Node m l), w.val.length = l → Rich G l M (f (.inr (.inl i))) (f (.inr (.inr w)))

end E571
