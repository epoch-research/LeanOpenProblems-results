import Submission.RegularPeel

/-! The minimum-degree core after the high-degree cap has been enforced. -/
namespace E571.Regular
open SimpleGraph

/-- Applying peeling at `E/(4n)` turns a maximum-degree cap into an almost-regular
copy, retaining more than `E/4` edges. The number `n` may count vertices before trimming. -/
lemma capped_core {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    {n E t : ℕ} (hn : 0 < n) (hcard : Fintype.card W ≤ n)
    (hcap : ∀ w, n * G.degree w ≤ 2*t*E) (hmass : (E:ℝ)/2 < edges G) :
    ∃ (U : Type) (_ : Fintype U) (A : SimpleGraph U) (_ : DecidableRel A.Adj) (d : ℕ),
      Nonempty (Copy A G) ∧ (∀ u, d ≤ A.degree u ∧ A.degree u ≤ 8*t*d) ∧
      (E:ℝ)/4 < edges A := by
  let r := (E:ℝ)/(4*n)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr : 0 ≤ r := by dsimp [r]; positivity
  obtain ⟨U,hU,A,hA,⟨f⟩,hmin,hret⟩ := peel r hr W G
  refine ⟨U,hU,A,hA,⌈r⌉₊,⟨f⟩,fun u => ⟨Nat.ceil_le.mpr (hmin u),?_⟩,?_⟩
  · apply (f.degree_le u).trans
    have h : (n:ℝ) * G.degree (f u) ≤ 2*(t:ℝ)*E := by exact_mod_cast hcap (f u)
    have h' : (G.degree (f u) : ℝ) ≤ 8*(t:ℝ)*r := by
      apply le_of_mul_le_mul_left _ hn'
      calc _ ≤ _ := h
           _ = _ := by dsimp [r]; field_simp; ring
    exact_mod_cast h'.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil r) (by positivity))
  · have h : r * (Fintype.card W : ℝ) ≤ (E:ℝ)/4 := by
      calc r * (Fintype.card W : ℝ) ≤ r * n := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hr
           _ = _ := by dsimp [r]; field_simp
    linarith

end E571.Regular
