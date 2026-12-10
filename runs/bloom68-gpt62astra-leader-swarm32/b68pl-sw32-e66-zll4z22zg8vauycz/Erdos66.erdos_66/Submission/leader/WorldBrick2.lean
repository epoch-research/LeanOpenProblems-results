import Submission.RollWorld9
import Submission.GridBrick2

/-! # Uniform edge weights on the actual chosen schedule -/
namespace Erdos66.Roll.World9

variable {C : ℕ} {pmin : ℕ → ℕ} (w : World9 C pmin)

/-- The numeral label capacities of every realized factor satisfy all grid-brick
hypotheses, uniformly over both endpoint epochs. -/
theorem safeBrick2 : BrickSafe2 w.G w.M :=
  ⟨w.layout.k_eq,w.layout.left_eq,w.layout.b_eq,
    fun c _i hi => (w.fact c).nz hi,fun c _i hi _j hj => (w.fact c).sum_nz hi hj⟩

theorem brickAny2 {n v r s : ℕ} {keep : ℕ → ℕ → Prop} {E : Finset (ℕ × ℕ)}
    (hv : r ≤ v ∨ s ≤ v) (hE : E ⊆ w.M.pairs n r s keep) (i j : Key) :
    w.M.edges r s E i j ≤ 2^(w.G.width v) := w.safeBrick2.any hv hE i j

theorem brickGood2 {n r s : ℕ} {keep : ℕ → ℕ → Prop} {E : Finset (ℕ × ℕ)}
    (hE : E ⊆ w.M.pairs n r s keep) (hgood : ∀ e ∈ E, ¬w.M.bad n r s e.1 e.2) (i j : Key) :
    w.M.edges r s E i j ≤ 1 := w.safeBrick2.good hE hgood i j

theorem brickAny2_real {n v r s : ℕ} {keep : ℕ → ℕ → Prop} {E : Finset (ℕ × ℕ)}
    (hv : r ≤ v ∨ s ≤ v) (hE : E ⊆ w.M.pairs n r s keep) (i j : Key) :
    (w.M.edges r s E i j : ℝ) ≤ (2:ℝ)^(w.G.width v) := by exact_mod_cast w.brickAny2 hv hE i j

theorem brickGood2_real {n r s : ℕ} {keep : ℕ → ℕ → Prop} {E : Finset (ℕ × ℕ)}
    (hE : E ⊆ w.M.pairs n r s keep) (hgood : ∀ e ∈ E, ¬w.M.bad n r s e.1 e.2) (i j : Key) :
    (w.M.edges r s E i j : ℝ) ≤ 1 := by exact_mod_cast w.brickGood2 hE hgood i j

end Erdos66.Roll.World9
