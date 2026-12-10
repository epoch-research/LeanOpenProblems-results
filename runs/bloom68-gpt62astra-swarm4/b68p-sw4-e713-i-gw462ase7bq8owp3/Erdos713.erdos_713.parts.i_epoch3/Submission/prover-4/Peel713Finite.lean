import Submission.Peel713Iteration
import Submission.Peel713Budget
import Submission.Peel713Concentration

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # One-order near-peak reduction, with all error terms displayed -/
namespace Erdos713.Peel
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- `H` is already degree-trimmed. `a`, `D` and the W-error are *fixed* for
this invocation. This form retains the quantitative small active set and its
actual removal certificate; it needs no global extremal upper bound. -/
theorem finite_reduction (H : SimpleGraph V) {q a D u z : ℝ}
    (hq : 0 < q) (hn : (Fintype.card V : ℝ) = 5*q^2) (hz : 0 < z) (hz' : z ≤ 1) (hu : u = z^2/400)
    (ha : 0 < a) (hD : 0 < D) (hpack : 56*a ≤ 5*u) (hdiag : D*q ≤ u*(Fintype.card V : ℝ))
    (hd : ∀ x, (H.degree x : ℝ) ≤ D*q) (hW : WAt H q a (u*a/D)) (hc : CoverageAt (Fintype.card V) u)
    (hH : (1-2*u)*(5*(Fintype.card V : ℝ)*q) ≤ twice H) :
    ∃ (Y : Finset V) (L : SimpleGraph V), L ≤ keep H Y ∧ D9Free L ∧
      ((univ \ Y).card : ℝ) ≤ 45*u*(Fintype.card V : ℝ) ∧ (1-z)*(5*(Fintype.card V : ℝ)*q) ≤ twice L := by
  let n : ℝ := Fintype.card V
  let p := 5*n*q
  have hn0 : 0 < n := by dsimp only [n]; rw [hn]; positivity
  have hnn : 0 < Fintype.card V := by dsimp only [n] at hn0; exact_mod_cast hn0
  have hpp : p^2 = 5*n^3 := by dsimp only [p,n]; rw [hn]; ring
  have hu0 : 0 < u := hu ▸ by positivity
  obtain ⟨Y,L,_,hL,hf,hcost,hrep⟩ := peel_from H hq hD ha hu0 hnn hd hW univ
  let X := univ \ Y
  have hX : (X.card : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast card_le_univ X
  have hlin : degreeMass H X ≤ u*n^2 := calc
    _ ≤ ∑ _x ∈ X, u*n := sum_le_sum fun x _ => (hd x).trans hdiag
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right hX (mul_pos hu0 hn0).le).trans_eq (by ring)
  have hrep' : (repeatMass H X : ℝ) ≤ u*n^2 := hrep.trans ((mul_le_mul_of_nonneg_left hX (mul_pos hu0 hn0).le).trans_eq (by ring))
  have hcov := terminal_coverage hc H L Y (card_le_univ _) hL hf
  have hpair := energy_budget H L Y hL
  change energy H X + (covered L).card ≤ n^2 + repeatMass H X + degreeMass H X at hpair
  have budget : energy H X + twice L^2/(5*(Y.card : ℝ)) ≤ (1+3*u)*n^2 := by
    change _ ≤ (covered L).card + u*n^2 at hcov; linarith only [hcov,hpair,hrep',hlin]
  have hdual := weighted_budget H L Y hL
  have hfac : 0 ≤ 5*n-X.card := by linarith
  have hdual' := hdual.trans (mul_le_mul_of_nonneg_left budget hfac)
  have hprime : degreeMass H X^2 ≤ (X.card : ℝ)*((1+3*u)*n^2) := by
    have primal : degreeMass H X^2 ≤ (X.card : ℝ)*energy H X := sq_sum_le_card_mul_sum_sq
    apply primal.trans; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [budget,show 0 ≤ twice L^2/(5*(Y.card : ℝ)) by positivity]
  have pk : 56*a*q*n ≤ u*p := calc
    _ ≤ 5*u*q*n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpack hq.le) hn0.le
    _ = _ := by dsimp only [p]; ring
  have hret : (1-3*u)*p ≤ 2*degreeMass H X+twice L := by
    change (1-2*u)*p ≤ _ at hH; change _ ≤ _ + 56*a*q*n at hcost
    have ht : twice H ≤ twice (keep H Y) + 2*degreeMass H X := twice_keep H Y
    linarith only [hH,ht,hcost,pk]
  obtain ⟨cnt,fin⟩ := concentrate hn0 (Nat.cast_nonneg X.card) (by dsimp only [p]; positivity) hpp hz hz' u hu hret hdual' hprime
  exact ⟨Y,L,hL,hf,cnt,fin⟩

end
end Erdos713.Peel
