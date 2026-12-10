import Submission.NearBook
import Submission.Research12.Transfer

/-! Rounding a near-extremal book-free graph using its two-radius stability certificate. -/

namespace BookRound10
open Erdos713.Cluster Filter
open scoped Classical

/-- The raw near-book bound supplies all nine fields of the finite ball certificate. -/
theorem ballStability : BallStability (fun d _ R ↦ Book713.IsBookFree R (2*d+3)) := by
  intro τ hτ _
  obtain ⟨ε, hε, hε', hd⟩ := MarkStab.near_book_raw τ hτ
  refine ⟨ε, hε, hε', ?_⟩
  filter_upwards [hd] with d hd
  filter_upwards [hd] with m hm
  intro R hf he
  obtain ⟨G, hGR, r, s, t, hr, hrτ, hst, hc, hl, hdeg, hmass, hin, hout⟩ := hm R hf he
  have balls (x : Fin (d*m^2)) (a : ℝ) : rawBall G t x a = MarkStab.twinBall G t x a := by
    unfold rawBall MarkStab.twinBall MarkStab.distN
    congr!
  exact ⟨G, hGR, r, s, t, hr, hrτ, hst, hc, hl, hdeg, hmass,
    by simpa only [balls] using hin, by simpa only [balls] using hout⟩

/-- Uniform rounding for actual book-free hosts: the density slack is chosen before `d` and `m`. -/
theorem eventually_rounded {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ᶠ d : ℕ in atTop, 10^6 ≤ d ∧ ∀ᶠ m : ℕ in atTop,
      ∀ R : SimpleGraph (Fin (d*m^2)), Book713.IsBookFree R (2*d+3) →
        (1-ε)*(d:ℝ)^2*(m:ℝ)^3 ≤ 2*R.edgeFinset.card →
          ∃ G ≤ R, ∃ C S H, Rounded G d m 200 (1000*(d+1)) (10^12) γ C S H :=
  Erdos713.Cluster.eventually_rounded ballStability hγ hγ'

end BookRound10
