import Submission.Trident.Fan

/-! The block configurations used in the open-triple embedding argument. -/
namespace Trident.OpenTriple
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V]

abbrev Block (V : Type*) := V × (Fin 3 → V)

/-- Open at point zero, with three distinct points, all three pair multiplicities exactly k. -/
def IsBlock (G : SimpleGraph V) (k : ℕ) (e : Block V) : Prop :=
  Function.Injective e.2 ∧ (∀ i, G.Adj (e.2 i) e.1) ∧
  (∀ i j, i ≠ j → w G (e.2 i) (e.2 j) = k) ∧ cn G (e.2 0) (e.2 1) ≠ cn G (e.2 0) (e.2 2)
noncomputable def blocks (G : SimpleGraph V) (k : ℕ) : Finset (Block V) := univ.filter (IsBlock G k)
noncomputable def badPairs (G : SimpleGraph V) (k : ℕ) : Finset (V × V) :=
  univ.filter fun v => v.1 ≠ v.2 ∧ w G v.1 v.2 ≠ k

/-- Points of a block family. -/
abbrev pts {I : Type*} (f : I → Block V) (u : I × Fin 3) : V := (f u.1).2 u.2

/-- Clean block family: different point positions never collide, have multiplicity exactly k,
and only same-block triples can be on a common line. No point can equal a line label. -/
structure Layout {I : Type*} (G : SimpleGraph V) (k : ℕ) (f : I → Block V) : Prop where
  good : ∀ z, IsBlock G k (f z)
  inj : Function.Injective (pts f)
  indep : ∀ u v, ¬G.Adj (pts f u) (pts f v)
  counts : ∀ u v, u ≠ v → w G (pts f u) (pts f v) = k
  mixed : ∀ (a b c : I × Fin 3) (l : V), a ≠ b → b ≠ c → a ≠ c →
    G.Adj (pts f a) l → G.Adj (pts f b) l → G.Adj (pts f c) l → a.1 = b.1 ∧ b.1 = c.1
end Trident.OpenTriple
