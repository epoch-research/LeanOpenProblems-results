import Submission.E713.PrismRepair

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The deterministic cancellation estimate. The last factor on each of two
extended words has been matched to a common output translation. -/
noncomputable section
open Erdos713Partial.Prism.Repair
namespace Erdos713Partial.Prism.PRV
variable {X : Type}

lemma tr_square (t : Table X) (x : X) : t.tr x * t.tr x = 1 := by
  ext a; exact t.inv x a

lemma tr_self_inv (t : Table X) (x : X) : (t.tr x)⁻¹ = t.tr x := by
  calc (t.tr x)⁻¹ = (t.tr x)⁻¹ * (t.tr x * t.tr x) := by rw [tr_square,mul_one]
       _ = t.tr x := inv_mul_cancel_left _ _

lemma cancel_match [Finite X] (t : Table X) (p : Equiv.Perm X) (x y z z' b : X) {ε : ℝ}
    (hx : (hamming X).d (p * t.tr x * t.tr z') (t.tr b) ≤ ε)
    (hy : (hamming X).d (p * t.tr y * t.tr z) (t.tr b) ≤ ε) :
    (hamming X).d (t.tr x * t.tr y * t.tr z) (t.tr z * t.tr y * t.tr x) ≤ 4*ε := by
  let D := hamming X
  let q := t.tr x * t.tr y * t.tr z
  have collapse : (p * t.tr x) * q = p * t.tr y * t.tr z := calc
    _ = p * ((t.tr x * t.tr x) * (t.tr y * t.tr z)) := by simp only [q,mul_assoc]
    _ = _ := by rw [tr_square,one_mul,mul_assoc]
  have near : D.d q (t.tr z') ≤ 2*ε := by
    rw [← D.left (p * t.tr x),collapse]
    have ht := D.tri (p*t.tr y*t.tr z) (t.tr b) (p*t.tr x*t.tr z')
    rw [D.symm (t.tr b)] at ht
    change D.d _ _ ≤ _ at hx hy; linarith
  have invNear : D.d (t.tr z') q⁻¹ ≤ 2*ε := calc
    _ = D.d (t.tr z')⁻¹ q⁻¹ := by rw [tr_self_inv]
    _ = D.d q (t.tr z') := (D.inv_eq _ _).trans (D.symm _ _)
    _ ≤ _ := near
  have rev : q⁻¹ = t.tr z * t.tr y * t.tr x := by simp only [q,mul_inv_rev,tr_self_inv,mul_assoc]
  change D.d q _ ≤ _; rw [← rev]; linarith [D.tri q (t.tr z') q⁻¹]

end Erdos713Partial.Prism.PRV
