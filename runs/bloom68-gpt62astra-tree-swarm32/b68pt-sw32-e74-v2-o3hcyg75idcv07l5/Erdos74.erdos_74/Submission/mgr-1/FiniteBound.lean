import Submission.BranchBase
import Submission.FiniteColor

/-! ## Uniform size bounds forcing four-colorability of the finite graphs -/
namespace E74

/-- Critical test sizes for all the successive neighborhoods in the coloring procedure. -/
def testSize (cap : ℕ → ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  branchBound cap k (Glue.supportRadius (k+1))

theorem colorable_finite_of_small (cap : ℕ → ℕ → ℕ → ℕ) (f : ℕ → ℕ)
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcap : ∀ (S : Finset V) (r : ℕ) (D : Finset (Sym2 V)),
      ¬ Patch G (ball G S r) D →
      ∃ W : Finset V, W ⊆ ball G S r ∧ W.card ≤ cap S.card r D.card ∧ ¬ Patch G W D)
    (hslow : ∀ k n, n ≤ testSize cap k → f n ≤ k)
    (h : ∀ W, Repair G W (f W.card)) : G.Colorable 4 := by
  apply finiteColor
  intro k S hS
  apply local_repair_of_cap cap G k _ _ S hS (hcap S _)
  intro W hW
  obtain ⟨E, hE, hp⟩ := h W
  exact ⟨E, hE.trans (hslow k W.card hW), hp⟩
end E74
