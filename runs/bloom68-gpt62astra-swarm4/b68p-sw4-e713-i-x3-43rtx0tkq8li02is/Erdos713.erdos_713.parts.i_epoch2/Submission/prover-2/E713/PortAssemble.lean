import Submission.E713.PortAdmissible
import Submission.E713.PortDiagonal
import Submission.E713.PortRegular
import Submission.E713.PortTrim

/-! # Reduction of ordinary `F`-free families

For each fixed tolerance we use one trimmed graph for both the dart loss and
all three panel bounds. Only the final diagonal selection varies the tolerance.
The two upstream estimates are inequalities on finite graphs; no extremal
number or asymptotic equivalence is assumed.
-/

namespace E713.Port
open Filter

/-- A uniform hereditary constant on the given family and a uniform arc bound
on ordinary `F`-free graphs suffice. Freeness of the family need only be eventual. -/
theorem reduction_of_free_bounds {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i)))
    (hn : Tendsto n atTop atTop) (hf : ∀ᶠ i in atTop, F.Free (G i))
    (hHer : ∃ L : ℝ, 0 < L ∧ ∀ i, HereditaryBound (G i) L)
    {R : ℝ} (hArc : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), F.Free H →
      (arcCount H : ℝ) ≤ R * (m : ℝ) ^ (5 / 3 : ℝ)) : Nonempty (Reduction G) := by
  obtain ⟨L, hL, hh⟩ := hHer
  apply reduction_of_approximate G
  intro ε hε
  obtain ⟨t⟩ := trim_free_family F F_isBipartite G hn hL hε hh hf
  have hp := regular_panels_eventually_within t.graph hn hL t.low_pos t.high_pos
    (Eventually.of_forall t.hereditary) (Eventually.of_forall t.regular)
    (t.free.mono fun i hi => hArc (t.graph i) hi) t.near
    (fun η hη => (t.edge η hη).mono fun _ hi a b hab => Nat.lt_ceil.mpr (hi a b hab)) ε hε
  filter_upwards [hp] with i hi
  obtain ⟨d, hd⟩ := hi
  exact ⟨t.graph i, t.sub i, d, t.loss i, hd⟩

/-- Apply the two global finite-graph estimates directly to an everywhere
ordinary `F`-free sequence. The constants can be supplied existentially. -/
theorem reduction_of_global_free_bounds {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i)))
    (hn : Tendsto n atTop atTop) (hf : ∀ i, F.Free (G i))
    (hHer : ∃ L : ℝ, 0 < L ∧ ∀ {m : ℕ} (H : SimpleGraph (Fin m)),
      F.Free H → HereditaryBound H L)
    (hArc : ∃ R : ℝ, ∀ {m : ℕ} (H : SimpleGraph (Fin m)), F.Free H →
      (arcCount H : ℝ) ≤ R * (m : ℝ) ^ (5 / 3 : ℝ)) : Nonempty (Reduction G) := by
  obtain ⟨L, hL, hh⟩ := hHer
  obtain ⟨R, hR⟩ := hArc
  exact reduction_of_free_bounds G hn (Eventually.of_forall hf)
    ⟨L, hL, fun i => hh (G i) (hf i)⟩ (R := R) hR

end E713.Port
