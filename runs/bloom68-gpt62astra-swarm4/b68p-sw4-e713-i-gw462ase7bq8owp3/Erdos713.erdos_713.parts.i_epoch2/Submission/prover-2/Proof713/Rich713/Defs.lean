import Submission.Proof713.Seq713
open SimpleGraph Finset Filter Function Erdos713.Seq
open scoped Classical
noncomputable section
namespace Erdos713.Rich
abbrev I := Fin 7
variable {V : Type*} [Fintype V]
def row (G : SimpleGraph V) (k : ℕ) (p : V) : Finset V := univ.filter fun a => p ≠ a ∧ 3 ≤ cd G p a ∧ cd G p a ≤ k
def mass (G : SimpleGraph V) (k : ℕ) : ℕ := ∑ p, (row G k p).card
def core (G : SimpleGraph V) (k : ℕ) (a : I → V) : Finset V := univ.filter fun p => ∀ i, a i ∈ row G k p
def cross (G : SimpleGraph V) (T : ℕ) (a b : V) : ℕ := ∑ r ∈ nbr G a, ∑ s ∈ nbr G b, if r ≠ s ∧ T < cd G r s then cd G r s else 0
/-- Raw aligned net: ordinary distinctness and bounded joint codegrees of possible tags. -/
structure Raw (G : SimpleGraph V) (T : ℕ) where
  a : I ↪ V
  R : Finset V
  many : ∀ p ∈ R, ∀ i : I, 3 ≤ cd G (a i) p
  point_ne : ∀ p ∈ R, ∀ i, p ≠ a i
  not_flag : ∀ p ∈ R, ∀ i, ¬ G.Adj (a i) p
  own : ∀ p ∈ R, ∀ i j : I, i ≠ j → ∀ t ∈ common G (a i) p, ¬G.Adj (a j) t
  cap : ∀ p ∈ R, ∀ i j : I, i ≠ j → ∀ t ∈ common G (a i) p, ∀ u ∈ common G (a j) p, cd G t u ≤ T
/-- Label data used by greedy embedding. Distinct coordinates/pools always have distinct labels. -/
structure Net (G : SimpleGraph V) (T : ℕ) where
  a : I ↪ V
  R : Finset V
  z : I → Fin 3 → V → V
  point_ne : ∀ p ∈ R, ∀ i, p ≠ a i
  tag_ne_a : ∀ p ∈ R, ∀ i j (k : Fin 3), z i k p ≠ a j
  tag_ne_R : ∀ p ∈ R, ∀ i k, z i k p ∉ R
  anchor_adj : ∀ p ∈ R, ∀ i k, G.Adj (a i) (z i k p)
  corner_adj : ∀ p ∈ R, ∀ i k, G.Adj p (z i k p)
  pool : ∀ p ∈ R, ∀ q ∈ R, ∀ i j k l, z i k p = z j l q → i = j ∧ k = l
  cap : ∀ i j : I, i ≠ j → ∀ k l a b, (R.filter (fun p => z i k p = a ∧ z j l p = b)).card ≤ T
end Erdos713.Rich
