import Submission.ScalarTemplate
import Submission.GateJacobian

/-! # Jacobian and clearing properties of a frozen decoder -/
noncomputable section
open MvPolynomial Finset
namespace Erdos104.ScalarTemplate.Chart
open GateJacobian
variable {k I E : Type*} [Field k] [Fintype I] {s : Finset I} {M : ℕ} (A : Chart s k M)

/-- The full box of the cleared score depends only on the original score box and
on the template roster. There is no factor from the cardinality of the seed set. -/
theorem clear_box (p : MvPolynomial (I × Bool) k) :
    width (clearNum A.N A.D p) ≤ width p * M ∧ width (clearDen A.D p) ≤ width p * M := by
  classical
  let B (i : I × Bool) (l : Seeds s) := max ((A.N i).degreeOf l) ((A.D i).degreeOf l)
  have hB (i) : (∑ l, B i l) ≤ M := (sum_le_sum (fun l _ => (max_le (Nat.le_add_right ..) (Nat.le_add_left ..) :
    B i l ≤ (A.N i).degreeOf l + (A.D i).degreeOf l))).trans (A.box_sum i)
  have h : ∑ l, ∑ i, p.degreeOf i * B i l ≤ width p * M := by
    rw [sum_comm]
    calc
      _ = ∑ i, p.degreeOf i * ∑ l, B i l := sum_congr rfl (fun _ _ => (mul_sum ..).symm)
      _ ≤ ∑ i, p.degreeOf i * M := sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hB i))
      _ = _ := (sum_mul ..).symm
  exact ⟨(sum_le_sum (fun l _ => (clear_degrees A.N A.D p l).1)).trans h,
         (sum_le_sum (fun l _ => (clear_degrees A.N A.D p l).2)).trans h⟩

omit [Fintype I] in
/-- The snapshot equations in the orientation used by `pullback_rank` and `chart_bank`. -/
theorem mul_eq {z : I × Bool → k} (hm : A.Matches z) (i : I × Bool) :
    eval₂ (RingHom.id k) (values s z) (A.N i) = eval₂ (RingHom.id k) (values s z) (A.D i) * z i := by
  rw [eval₂_id,eval₂_id,mul_comm]
  exact (div_eq_iff (hm i).1).mp (hm i).2

/-- Direct rank test at an original snapshot. -/
theorem rank {z : I × Bool → k} (hm : A.Matches z) (P : E → MvPolynomial (I × Bool) k)
    (he : ∀ e, eval z (P e)=0) {B : ℕ} (hB : Fintype.card (I × Bool) ≤ (derivMatrix (RingHom.id k) z P).rank+B) :
    Fintype.card (Seeds s) ≤ (derivMatrix (RingHom.id k) (values s z) (clearNum A.N A.D ∘ P)).rank+B :=
  pullback_rank (RingHom.id k) _ _ _ _ _ (A.mul_eq hm) (fun i => (hm i).1) he
    (ratio_injective _ _ _ _ _ (owner s) A.seed_N A.seed_D) B hB

end Erdos104.ScalarTemplate.Chart
