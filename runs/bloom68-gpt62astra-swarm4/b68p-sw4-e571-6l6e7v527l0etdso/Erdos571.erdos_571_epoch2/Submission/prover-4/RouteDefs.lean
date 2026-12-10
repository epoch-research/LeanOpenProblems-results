import FormalConjecturesUtil
namespace Erdos571.Anchor
universe u
abbrev Seq (V : Type u) (l : ℕ) := Fin (l+1) → V
variable {V : Type u}
def Walking (G : SimpleGraph V) {l : ℕ} (p : Seq V l) : Prop := ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)
def Reaches (G : SimpleGraph V) (l : ℕ) (x y : V) : Prop := ∃ p : Seq V l, Walking G p ∧ p 0 = x ∧ p (Fin.last l) = y
def Clean (G : SimpleGraph V) (l : ℕ) (x y : V) (T : Finset V) : Prop := ∃ p : Seq V l, Walking G p ∧ Function.Injective p ∧ p 0 = x ∧ p (Fin.last l) = y ∧ ∀ i : Fin (l+1), i ≠ 0 → i ≠ Fin.last l → p i ∉ T
def Rich (G : SimpleGraph V) (l m : ℕ) (x y : V) : Prop := ∀ T : Finset V, T.card ≤ m → Clean G l x y T
def Tail (G : SimpleGraph V) (r : ℕ) (y : V) (S T : Finset V) : Prop := ∃ p : Seq V r, Walking G p ∧ Function.Injective p ∧ p 0 = y ∧ p (Fin.last r) ∈ S ∧ ∀ i : Fin (r+1), i ≠ 0 → p i ∉ T
def Rectangle (G : SimpleGraph V) (j h m c D : ℕ) : Prop := ∃ (v : V) (X S : Finset V), h ≤ X.card ∧ D^(j-1) ≤ c * S.card ∧ (∀ x ∈ X, G.Adj v x) ∧ (∀ s ∈ S, Reaches G (j-1) v s) ∧ ∀ x ∈ X, ∀ s ∈ S, Rich G j m x s
def Patch (G : SimpleGraph V) (k h m : ℕ) : Prop := ∃ (z w : V) (A B : Finset V), z ≠ w ∧ h ≤ A.card ∧ h ≤ B.card ∧ Disjoint A B ∧ (∀ x ∈ A, x ≠ w ∧ G.Adj z x) ∧ (∀ y ∈ B, y ≠ z ∧ G.Adj w y) ∧ ∀ x ∈ A, ∀ y ∈ B, Rich G k m x y
end Erdos571.Anchor
