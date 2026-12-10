import Submission.E571.Model
import Submission.E571.PathClean
import Submission.E571.PathPadding
import Submission.E571.PathFold

/-!
# Light paths from sparse actual links

All tests and counts use `E571.Model` without changing the sampling law. The
three path transfers are `HostSeq.light_of_thin`, `HostSeq.thin_of_even_padding`,
and `HostSeq.thin_of_fold`. This file combines them in increasing order of
path length. A long-socket input only has to test actual `k`-links on ordinary
paths with **at least three** edges. The two short inputs need not provide a
vanishing count at a fixed threshold: `Thin` (threshold after error) suffices.
-/
noncomputable section
open SimpleGraph Function Filter
open scoped Classical Topology
namespace Erdos571.Upper.HostSeq
variable {β : ℝ} (H : HostSeq β)

/-- A fixed-threshold vanishing count is stronger than the error-dependent
thinness test at the same pair of lengths. -/
theorem thin_of_rare_link {m k A : ℕ}
    (rare : H.Rare (Path m) (fun i f => Link (H.G i) k A (f 0) (f (Fin.last m)))) : H.Thin m k :=
  fun ε hε => ⟨A,(H.rare_iff _ _).mp rare ε hε⟩

/-- Away from the short cases, route from `k` down to `j` with at most one
fold on the scaffold, then even padding on the actual link. -/
theorem thin_of_long_socket {k j : ℕ} (hj : 3 ≤ j) (hjk : j ≤ k)
    (notShort : ¬ (j = 3 ∧ Even k)) (arm : H.Light (j-1))
    (long : ∀ m, 3 ≤ m → m ≤ k → H.Thin m k) : H.Thin j j := by
  let h := (k-j)/2
  apply H.thin_of_even_padding (h := h) (by omega) _ arm
  have parity : k = j+2*h ∨ k = (j+2*h)+1 := by dsimp only [h]; omega
  rcases parity with he | he
  · rw [← he]; exact long j hj hjk
  · apply H.thin_of_fold (by omega) (by omega)
    rw [← he]
    apply long _ _ (by omega)
    by_contra! hn
    exact notShort ⟨by omega,⟨h+2,by omega⟩⟩

/-- Increasing path induction. The short-case estimates may depend on lightness
at the lower lengths: no circular choices of thresholds are required. -/
theorem light_le_of_thin_links {k : ℕ} (long : ∀ m, 3 ≤ m → m ≤ k → H.Thin m k)
    (short₂ : 2 ≤ k → H.Thin 2 2) (short₃ : 3 ≤ k → Even k → H.Light 2 → H.Thin 3 3) :
    ∀ j ≤ k, H.Light j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hjk
    by_cases hsmall : j ≤ 1
    · exact H.light_of_le_one hsmall
    have lower (l : ℕ) (_ : 1 ≤ l) (hl : l < j) : H.Light l := ih l hl (by omega)
    apply H.light_of_thin _ lower
    by_cases h₂ : j = 2
    · subst j; exact short₂ hjk
    by_cases hs : j = 3 ∧ Even k
    · obtain ⟨rfl,hEven⟩ := hs; exact short₃ hjk hEven (lower 2 (by decide) (by decide))
    exact H.thin_of_long_socket (by omega) hjk hs (lower _ (by omega) (by omega)) long

/-- Fixed-threshold rare actual `k`-links on all long scaffolds, together with
thinness at the short cases in the routing table, give lightness through `k`
(including the singleton and one-edge scaffolds). -/
theorem light_le_of_rare_links {k : ℕ}
    (long : ∀ m, 3 ≤ m → m ≤ k → ∃ A, H.Rare (Path m)
      (fun i f => Link (H.G i) k A (f 0) (f (Fin.last m))))
    (short₂ : H.Thin 2 2) (short₃ : Even k → H.Thin 3 3) : ∀ j ≤ k, H.Light j := by
  apply H.light_le_of_thin_links _ (fun _ => short₂) (fun _ hk _ => short₃ hk)
  intro m hm hmk
  obtain ⟨A,hr⟩ := long m hm hmk
  exact H.thin_of_rare_link hr

end Erdos571.Upper.HostSeq
