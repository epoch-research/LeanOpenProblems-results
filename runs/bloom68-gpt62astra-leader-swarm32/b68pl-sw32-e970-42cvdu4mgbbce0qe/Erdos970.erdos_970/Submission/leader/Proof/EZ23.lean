import Submission.Proof.F23
import Submission.Proof.W23

/-! Inverse Euler weights and the corresponding truncated positive divisor bank. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Euler23
open Finset Real Masked23
open scoped Classical
noncomputable section

def Z (P : Finset ℕ) : ℝ := ∏ p∈P, (1-(p:ℝ)⁻¹)⁻¹

def spt (P : Finset ℕ) (R : ℕ) : Finset ℕ := (Icc 1 R).filter (fun n ↦ n.primeFactors ⊆ P)

theorem inv_local {p : ℕ} (hp : p.Prime) : (1-(p:ℝ)⁻¹)⁻¹=(p:ℝ)/(p-1) := by
  have h0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have h1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  field_simp [ne_of_gt (sub_pos.2 h1)]

theorem Z_pos {P : Finset ℕ} (hp : ∀ p∈P,p.Prime) : 0<Z P :=
  prod_pos (fun p hm ↦ inv_pos.2 (sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hp p hm).one_lt))))

theorem Z_eq_ratio {P : Finset ℕ} (hp : ∀ p∈P,p.Prime) : Z P=∏p∈P, (p:ℝ)/(p-1) :=
  prod_congr rfl (fun p hm ↦ inv_local (hp p hm))

theorem Z_union {P Q : Finset ℕ} (hd : Disjoint P Q) : Z (P∪Q)=Z P*Z Q := prod_union hd

theorem vol_cancel {P : Finset ℕ} (hp : ∀ p∈P,p.Prime) : (∏p∈P, (1-(p:ℝ)⁻¹))*Z P=1 := by
  rw [Z,prod_inv_distrib]
  exact mul_inv_cancel₀ (ne_of_gt (prod_pos (fun p hm ↦ sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hp p hm).one_lt)))))

end
end Erdos970.Euler23
