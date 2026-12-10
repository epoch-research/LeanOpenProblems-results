import Submission.EG.Interface

/-! The degree budget for peeling cycles before performing a local retirement. -/
open SimpleGraph
open scoped Classical
namespace Research184

noncomputable def weight (d : ℕ) : ℝ := (d : ℝ) ^ (-(101 / 100 : ℝ))

noncomputable def energy {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∑ v, ∑ i ∈ Finset.range (G.degree v), weight (i + 1)

noncomputable def mass {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} (p : G.Walk v v) : ℝ :=
  ∑ w ∈ p.support.toFinset, weight (G.degree w)

def Progress {V : Type*} [Fintype V] (G : SimpleGraph V) (K : ℕ) : Prop :=
  (∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ 1 ≤ mass p) ∨
    ∃ (B : Finset V) (J : SimpleGraph V), B.Nonempty ∧ Retires G J B ∧ Good J (K * B.card)

end Research184
