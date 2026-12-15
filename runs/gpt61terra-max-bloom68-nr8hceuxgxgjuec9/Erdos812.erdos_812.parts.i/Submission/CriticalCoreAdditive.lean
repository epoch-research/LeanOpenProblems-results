import Submission.AnchorRewire
import Submission.StrongAdditive

/-!
# Induced-core preserving additive extension

Every actual critical `n`-free graph, not just some colouring of that order,
extends without recolouring to an `(n+1)`-free graph with `4n-2` additional
vertices. This is additive and does not solve Erdős 812.
-/

open Combinatorics
open Erdos812Gap Erdos812Rewire Erdos812StrongAdditive

namespace Erdos812CriticalCoreAdditive

/-- The two off-diagonal constructions can be composed while keeping any
fixed critical core. The displayed addition is `4*n-2` for `n ≥ 5`. -/
theorem preserve_critical_plus {n : ℕ} (hn : 5 ≤ n)
    (G : SimpleGraph (Fin (R n - 1)))
    (hr : G.CliqueFree n) (hb : Gᶜ.CliqueFree n) :
    ∃ (H : SimpleGraph (Fin ((R n - 1 + (2*n-2)) + (2*(n+1)-2))))
      (old : Fin (R n - 1) ↪ Fin ((R n - 1 + (2*n-2)) + (2*(n+1)-2))),
      H.CliqueFree (n+1) ∧ Hᶜ.CliqueFree (n+1) ∧ H.comap old = G := by
  classical
  have htop : ∃ C : Finset (Fin (R n - 1)), G.IsNClique (n-1) C := by
    have ht := offCritical_contains_top_red (s := n) (t := n) (by omega) (by omega)
    rw [offRamsey_diagonal] at ht
    exact ht G hr hb
  obtain ⟨C, hC⟩ := htop
  obtain ⟨H1, e1, hr1, hb1, hp1⟩ :=
    offDiagonal_extension_preserving (s := n) (t := n) hn G C hC.isClique hC.card_eq hr hb
  have hRpos : 0 < R n := by
    have h := offRamsey_pos (s := n) (t := n) (by omega) (by omega)
    simpa only [offRamsey_diagonal] using h
  have hlarge : R n ≤ (Finset.univ : Finset (Fin (R n - 1 + (2*n-2)))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hlarge
  obtain ⟨B, _, hBcard, hBclique⟩ := ramsey_subset H1 S hScard
  have hBblue : H1ᶜ.IsClique B := by
    rcases hBclique with h | h
    · exact (hr1 B ⟨h, hBcard⟩).elim
    · exact h
  have hdouble : (H1ᶜ)ᶜ.CliqueFree n := by simpa using hr1
  have hBsize : B.card = (n + 1) - 1 := by omega
  obtain ⟨H2, e2, hr2, hb2, hp2⟩ :=
    offDiagonal_extension_preserving (s := n + 1) (t := n) (by omega)
      H1ᶜ B hBblue hBsize hb1 hdouble
  have hp2c : H2ᶜ.comap e2 = H1 := by
    rw [← compl_comap_embedding H2 e2, hp2]
    simp
  refine ⟨H2ᶜ, e1.trans e2, ?_, ?_, ?_⟩
  · exact hb2
  · simpa using hr2
  · ext u v
    change (H2ᶜ.comap e2).Adj (e1 u) (e1 v) ↔ G.Adj u v
    rw [hp2c]
    change (H1.comap e1).Adj u v ↔ G.Adj u v
    rw [hp1]

#print axioms preserve_critical_plus

end Erdos812CriticalCoreAdditive
