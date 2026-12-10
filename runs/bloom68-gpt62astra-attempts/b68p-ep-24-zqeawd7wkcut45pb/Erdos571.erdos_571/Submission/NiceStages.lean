import Submission.NiceClean
import Submission.NiceGreedy

/-! Finite induction on the length of the slices already cleaned. -/

namespace E571.Nice
noncomputable section
open Finset SimpleGraph
open scoped Classical

/-- Stage `m` has cleaned through length `m+1`. The short-fiber bound and minimum
required degree are chosen *before* the host. `Q n` is the family of simple paths of
length `n` avoiding all heavy slices through the current stage. -/
theorem stages {V E : Type} {P : Pat V E} {k : ℕ} (heavy : HeavyStep P k) (K B m : ℕ)
    (hm : m ≤ k) : ∃ F d₀ : ℕ,
    ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) (c : W → Bool) (d : ℕ),
      d₀ ≤ d → Proper G c → bounds G K d → ¬ P.JFound k G →
      ∃ Q : (n : ℕ) → Finset (Seq W n), Hereditary G Q ∧
        (∀ j, 1 ≤ j → j ≤ m+1 → ∀ x y, (fiber₂ (Q j) x y).card ≤ F) ∧
        B * (allPaths G (k+3)).card ≤ B * (Q (k+3)).card +
          m * charge K (k+3) * (Fintype.card W * d^(k+3)) := by
  classical
  induction m with
  | zero =>
    refine ⟨1,0,?_⟩
    intro W _ _ G _ _ _ _ _ _
    refine ⟨allPaths G, ⟨fun h => mem_allPaths.mp h, fun h a j ha =>
      mem_allPaths.mpr (path_cut (mem_allPaths.mp h) a j ha)⟩, ?_, by simp⟩
    intro j h₁ h₂ x y
    obtain rfl : j = 1 := by omega
    exact edge_fiber _ x y
  | succ m ih =>
    obtain ⟨F,d₁,h₁⟩ := ih (by omega)
    obtain ⟨T,d₂,h₂⟩ := heavy (m+2) (by omega) (by omega) K B (F*F)
    refine ⟨max F T, max d₁ d₂, ?_⟩
    intro W _ _ G c d hd hc hdeg hfree
    obtain ⟨Q,hQ,hsmall,hvol⟩ := h₁ W G c d ((le_max_left ..).trans hd) hc hdeg hfree
    let H := heavySet (Q (m+2)) T
    have hheavy : B * H.card ≤ Fintype.card W * d^(m+2) := by
      apply h₂ W G c d ((le_max_right ..).trans hd) hc hdeg hfree (Q (m+2)) (fun _ h => hQ.path h)
      intro x y z i hi hj
      exact (card_split hQ x y z i).trans (Nat.mul_le_mul (hsmall i.val (by omega) (by omega) x z)
        (hsmall (m+2-i.val) (by omega) (by omega) z y))
    refine ⟨avoid Q H, hereditary_avoid hQ H, ?_, ?_⟩
    · intro j hlow hhigh x y
      by_cases hnew : j = m+2
      · subst j; exact (new_fiber Q _ T x y).trans (le_max_right ..)
      · exact (fiber_mono (show avoid Q H j ⊆ Q j from filter_subset ..) x y).trans
          ((hsmall j hlow (by omega) x y).trans (le_max_left ..))
    · have hstep := scaled_cost (L := k+3) hQ (fun x => (hdeg x).2) (by omega) H hheavy
      refine hvol.trans ((Nat.add_le_add_right hstep _).trans ?_)
      exact le_of_eq (by ring)

end
end E571.Nice
