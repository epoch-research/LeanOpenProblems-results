import Submission.Proof.LayerWallFollow
import Submission.Proof.LayerWallReading

/-!
# LayerBatch → moving first-jet walls → matched physical reading

For the field-valued statement use `follow_two_walls` or `scalar_two_walls`.
`SampleWall.capture` applies to every high-hit endpoint, including nonsampled
ones. For the numerical statement below the matching data live at one fixed
place, not a generic or necessarily unramified place. They can, in particular,
be supplied by `reads_of_taylor`. No slice or quantitative discriminant bound
is implicit in this interface.
-/

namespace Audit104.LayerWall
noncomputable section
open Audit104.Height Audit104.LocalDeriv Audit104.SpanWall Audit104.PoleLayer Module Finset
open scoped Classical

/-- Count distinct physical endpoint pairs, not repeated incidences of the
same pair. Thus the site lower bound also forces coverage in both pin roles. -/
theorem onWalls_le_ends {I E W : Type*} [Field W] (T : Table I E) (G : Finset E) (z v : I → W) (p q : PlanePoly W) :
    (onWalls T G z v p q).card ≤ (T.lefts.filter fun i ↦ atPoint p (z i) (v i) = 0).card *
      (T.rights.filter fun i ↦ atPoint q (z i) (v i) = 0).card := by
  rw [← card_product]
  apply card_le_card_of_injOn T.edge _ T.qr_inj.injOn
  intro e he
  obtain ⟨_,hp,hq⟩ := mem_filter.mp he
  exact mem_product.mpr ⟨mem_filter.mpr ⟨T.q_mem e,hp⟩,mem_filter.mpr ⟨T.r_mem e,hq⟩⟩

variable {F I E ι : Type*} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F]
  [FunctionField ℂ F] [Fintype E] [Fintype ι] {t : F}
  (T : Table I E) (V : Finset (Place ℂ F)) (pin : I → FollowLocal.Point F) (site : E → FollowLocal.Point F)
  (tol : V → E → ℕ) (bars : FollowLocal.Bars T pin site) (sep : Set.InjOn (fun i ↦ (pin i).y) ↑T.ends)
local notation "M" => FollowLocal.followModel T V pin site tol bars sep

/-- Concrete captured-count endpoint. The output polynomials are literally in
`VelocityReflect.Input` format. The matching premises concern the input pins,
not the interpolant, its coefficients, its smoothness, or a chosen component.
The physical site count and the role-wise endpoint product both obey the
original batch density lower bound. -/
theorem matched_follow_count (b : Basis ι (RatFunc ℂ) F) {A : Div ℂ F} (hb : ∀ j, b j ∈ SpanWall.L A)
    (ht : Transcendental ℂ t) (G : Finset E) {L N n : ℕ} (hL : 0 < L) (hN : 0 < N)
    (hNn : N ≤ n) (hn : T.ends.card ≤ n) {a C J : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (hJ : 0 < J)
    (hx : ∀ i ∈ T.hubs, (height ℂ (pin i).x : ℝ) ≤ C*J) (hy : ∀ i ∈ T.ends, (height ℂ (pin i).y : ℝ) ≤ C*J)
    (hm : ∀ i, (T.incident G i).Nonempty → a*n*J ≤ (∑ l ∈ (M).layers, ((M).neighbors G L l i).card : ℕ))
    (high : (tickCost N ⌊C*J⌋₊ (jetLossDiv ht 1).degree A.degree : ℝ) < a*N*J/(4*L))
    (P : Place ℂ F) (z w : I → ℂ)
    (matched : ∀ i ∈ T.ends, Reads P (pin i).y (z i) ∧ Reads P (paramDeriv ℂ ht (pin i).y) (w i)) :
    ∃ p q : MvPolynomial (Fin 2) ℂ, p ≠ 0 ∧ q ≠ 0 ∧ p.totalDegree ≤ 8*N.sqrt ∧ q.totalDegree ≤ 8*N.sqrt ∧
      (a/(16*L*C))^2 * G.card ≤ ((G.filter fun e ↦ MvPolynomial.eval ![z (T.q e),w (T.q e)] p = 0 ∧
        MvPolynomial.eval ![z (T.r e),w (T.r e)] q = 0).card : ℝ) ∧
      (a/(16*L*C))^2 * G.card ≤ ((T.lefts.filter fun i ↦ atPoint p (z i) (w i) = 0).card : ℝ) *
        ((T.rights.filter fun i ↦ atPoint q (z i) (w i) = 0).card : ℝ) := by
  have h := follow_two_walls T V pin site tol bars sep b hb ht G hL hN hNn hn ha hC hJ hx
    (fun i hi ↦ Nat.le_floor (hy i hi)) (Nat.floor_le (mul_pos hC hJ).le) hm high
  obtain ⟨p,q,hp,hq,hd,he,hc⟩ := (TwoWalls.specialize P h matched).captured_count
  have hh : 2*wallDegree N = 8*N.sqrt := by unfold wallDegree; omega
  have hends := Nat.cast_le (α := ℝ) |>.mpr (onWalls_le_ends T G z w p q)
  rw [Nat.cast_mul] at hends
  exact ⟨p,q,hp,hq,hd.trans_eq hh,he.trans_eq hh,hc,hc.trans hends⟩

end
end Audit104.LayerWall
