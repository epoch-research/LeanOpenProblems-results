import Mathlib
namespace Erdos571.SP
open SimpleGraph Function Finset Fintype
variable {V : Type*} (G : SimpleGraph V)
abbrev Path (j : ℕ) := {f : Fin (j+1) ↪ V // ∀ i : Fin j, G.Adj (f i.castSucc) (f i.succ)}
variable {G}
def Path.start {j : ℕ} (p : Path G j) : V := p.val 0
def Path.finish {j : ℕ} (p : Path G j) : V := p.val (Fin.last j)
def Path.Avoids {j : ℕ} (p : Path G j) (S : Finset V) : Prop :=
  ∀ i : Fin (j+1), 0 < i.val → i.val < j → p.val i ∉ S
variable (G)
def Rich (j A : ℕ) (x y : V) : Prop := ∀ S : Finset V, S.card ≤ A →
    ∃ p : Path G j, p.start = x ∧ p.finish = y ∧ p.Avoids S
def Light {j : ℕ} (A : ℕ → ℕ) (p : Path G j) : Prop :=
  ∀ (a b : Fin (j+1)), 2 ≤ b.val-a.val → ¬ Rich G (b.val-a.val) (A (b.val-a.val)) (p.val a) (p.val b)
abbrev PathFamily (j : ℕ) := Finset (Path G j)
end Erdos571.SP
