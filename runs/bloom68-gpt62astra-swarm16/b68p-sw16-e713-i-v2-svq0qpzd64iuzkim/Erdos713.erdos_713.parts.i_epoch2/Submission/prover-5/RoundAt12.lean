import Submission.Research12.Transfer
import Submission.C4Lift8
import Submission.MarkNF8

/-! The rounding certificate for the marked-graph endgame. The conclusion unfolds
`Mark.RoundAt` and `Mark.NearQuotient` so this module does not depend on `MarkEnd7`. -/

namespace Erdos713.Mark
open Filter SimpleGraph
open scoped Classical

/-- Ball stability for `P`, together with book-freeness of its hosts, gives the `RoundAt`
certificate. The slack `ε` is chosen before either `d` or `m`. -/
theorem roundAt_of_ballStability {P : (d n : ℕ) → SimpleGraph (Fin n) → Prop}
    (hStab : Cluster.BallStability P)
    (hBook : ∀ d n (R : SimpleGraph (Fin n)), P d n R → (E713.Book.D (2*d+3)).Free R) :
    ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ᶠ d : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ R : SimpleGraph (Fin (d*m^2)),
        (MarkNF d).Free R → P d (d*m^2) R →
        (1-ε)*(d:ℝ)^2*(m:ℝ)^3 ≤ 2*R.edgeFinset.card →
        ∃ C : Finset (Fin (d*m^2)), ∃ Q : SimpleGraph C,
          (cycleGraph 4).Free Q ∧ E713.NF.Free Q ∧
          9*m^2 ≤ 10*Fintype.card C ∧ 10*Fintype.card C ≤ 11*m^2 ∧
          (1-γ)*Real.sqrt (Fintype.card C)^3 ≤ 2*(Q.edgeFinset.card:ℝ) := by
  intro γ hγ hγ'
  obtain ⟨ε,hε,hε',hround⟩ := Cluster.eventually_rounded hStab hγ hγ'
  refine ⟨ε,hε,hε',?_⟩
  filter_upwards [hround] with d h
  obtain ⟨hd,hm⟩ := h
  filter_upwards [hm] with m hR
  intro R hMarkR hP hmass
  obtain ⟨G,hG,C,S,H,r⟩ := hR R hP hmass
  have hMarkG : (MarkNF d).Free G := fun e ↦ hMarkR (e.trans (.of_le hG))
  have hBookG : (E713.Book.D (2*d+3)).Free G := fun e ↦ hBook d _ R hP (e.trans (.of_le hG))
  have hNF := MarkLift.quotient_nf_free G H S r.pw hd r.sizeLo r.missing r.deg
    (fun i x hx y hy _ ↦ r.co i x hx y hy) hMarkG
  have hC4 : (cycleGraph 4).Free H := by
    apply C4Lift.quotient_c4_free G (le_trans (by decide : 100 ≤ 10^6) hd)
      H S r.pw r.sizeLo r.sizeHi ?_ ?_ hBookG
    · intro i j hij
      rw [C4Lift.Dense, C4Lift.missing_eq_sum, ← pow_two]
      exact (Nat.mul_le_mul_right _ (by decide : 10000 ≤ 10^12)).trans (r.missing i j hij)
    · intro i x hx y hy _
      exact (show 10*d+10 ≤ 1000*(d+1) by omega).trans (r.co i x hx y hy)
  refine ⟨C,H,hC4,hNF,?_⟩
  simpa only [Fintype.card_coe] using And.intro r.ordLo (And.intro r.ordHi r.edges)

end Erdos713.Mark
