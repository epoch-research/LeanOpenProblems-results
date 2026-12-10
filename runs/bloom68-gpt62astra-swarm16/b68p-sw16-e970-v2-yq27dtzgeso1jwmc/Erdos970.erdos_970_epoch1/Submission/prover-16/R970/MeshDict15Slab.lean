import Submission.R970.MeshDict15
import Submission.R970.MeshDict15SlabBridge

/-! The unconditional user-facing adapter: no mesh or per-tag dictionary assumptions. -/
namespace Erdos970.MeshDict15
open MarkedBox12 Forced12 Filter Real

theorem eventually_slab_dict (Cg C : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ phase : ℕ → ℤ, ∃ D : Finset ℚ,
      (D.card : ℝ) ≤ (log H)^(Cg+4*C+6) ∧
      (∀ b ∈ D, (b.num.natAbs : ℝ) ≤ (H : ℝ)^3 ∧ (b.den : ℝ) ≤ (H : ℝ)^3) ∧
      ∀ {s : ℕ} {Q : ℝ} {B : Config}, Slab12.Dims B s H Cg Q →
      ∀ {a j c : List ℕ} (sh : Shape B.s B.η B.lo B.hi a j c) {rho : ℝ}, (log H)^(-C) ≤ rho →
        Pair14.dictionary ((H : ℝ)^3) (cell B.η sh.rowKey15) phase (rho^2/8) ⊆ D :=
  slab_of_source15 Pair14.dictionary Cg C (eventually_dict Cg C)

end Erdos970.MeshDict15
