import FormalConjecturesUtil

/-! # Parameters and path requirements for a cluster reservoir -/

namespace Erdos184.CFS
open SimpleGraph

def CoreRoute {V : Type*} (G : SimpleGraph V) (U : Finset V) (wc ec lc : ℕ) : Prop :=
  ∀ x y, x ≠ y → x ∉ U → y ∉ U → ∀ (W : Finset V) (F : Finset (Sym2 V)),
    W ⊆ U → W.card ≤ wc → (∀ e ∈ F, ∀ z ∈ e, z ∈ U) → F.card ≤ ec →
    ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ lc ∧
      (∀ z ∈ p.support, z = x ∨ z = y ∨ (z ∈ U ∧ z ∉ W)) ∧
      Disjoint p.edgeSet (F : Set (Sym2 V)) ∧ (∀ e ∈ p.edgeSet, ∃ z ∈ U, z ∈ e)

noncomputable def powerD (n : ℕ) : ℕ := ⌈(n:ℝ) ^ (2 / 100 : ℝ)⌉₊
noncomputable def routeLength (n : ℕ) : ℕ := 4 * (powerD n)^2 + 3
noncomputable def portalR (n : ℕ) : ℕ := ⌈(n:ℝ) ^ (45 / 100 : ℝ)⌉₊

end Erdos184.CFS
