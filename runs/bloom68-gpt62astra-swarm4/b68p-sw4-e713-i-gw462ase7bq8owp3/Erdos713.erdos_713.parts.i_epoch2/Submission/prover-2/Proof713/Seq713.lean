import Submission.Proof713.Alias713

/-! Near extremal ordinary graph sequences, with ordered common-neighbor counts. -/
open SimpleGraph Finset Filter
open scoped Classical
noncomputable section
namespace Erdos713.Seq
variable {V : Type*} [Fintype V]

def nbr (G : SimpleGraph V) (x : V) : Finset V := G.neighborFinset x

def common (G : SimpleGraph V) (x y : V) := nbr G x ∩ nbr G y

def cd (G : SimpleGraph V) (x y : V) : ℕ := (common G x y).card

def exc (G : SimpleGraph V) (j : ℕ) : ℕ := ∑ x, ∑ y : V, if x = y then 0 else cd G x y - j

def tail (G : SimpleGraph V) (K : ℕ) : ℕ := ∑ x, ∑ y : V, if x ≠ y ∧ K < cd G x y then cd G x y else 0

def sqdeg (G : SimpleGraph V) : ℕ := ∑ x : V, (nbr G x).card^2

def density (G : SimpleGraph V) : ℝ := 2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V))

/-- Clip by isolating all vertices of degree greater than `D` (no vertices removed). -/
def clip (G : SimpleGraph V) (D : ℝ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((nbr G x).card : ℝ) ≤ D ∧ ((nbr G y).card : ℝ) ≤ D
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

@[simp] lemma mem_nbr {G : SimpleGraph V} {x y : V} : y ∈ nbr G x ↔ G.Adj x y := G.mem_neighborFinset _ _
@[simp] lemma mem_common {G : SimpleGraph V} {x y z : V} : z ∈ common G x y ↔ G.Adj x z ∧ G.Adj y z := by simp [common]
lemma cd_comm (G : SimpleGraph V) (x y : V) : cd G x y = cd G y x := by simp [cd,common, inter_comm]
lemma nbr_card (G : SimpleGraph V) (x : V) : (nbr G x).card = G.degree x := G.card_neighborFinset_eq_degree x

def Rare {n : ℕ → ℕ} (f : ℕ → ℕ) (p : ℕ) : Prop := Tendsto (fun k => (f k : ℝ)/(n k : ℝ)^p) atTop (nhds 0)

/-- A two-join pair with appreciably different witness neighborhoods. -/
def loose (G : SimpleGraph V) (δ : ℝ) : ℕ :=
  ((univ : Finset (V × V)).filter fun p => p.1 ≠ p.2 ∧ cd G p.1 p.2 = 2 ∧
    ∃ w ∈ common G p.1 p.2, ∃ s ∈ common G p.1 p.2,
      w ≠ s ∧ δ * Real.sqrt (Fintype.card V) < ((nbr G w \ nbr G s).card : ℝ)).card

end Erdos713.Seq
