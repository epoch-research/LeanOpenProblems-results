import Mathlib
import Submission.Proof.CleanupPeeling

/-! Real-threshold interface to the actual spanning current-degree algorithm.
All degrees, deletion costs, and scales use the original vertex carrier. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset SimpleGraph
open scoped Classical
namespace F160Bridge.NormalForm
noncomputable section
variable {V : Type*} [Fintype V]

lemma ceil_sub_one_le (t : ℝ) (ht : 0 ≤ t) : ((⌈t⌉₊ - 1 : ℕ) : ℝ) ≤ t := by
  by_cases hk : ⌈t⌉₊ = 0
  · simpa only [hk,Nat.zero_sub,Nat.cast_zero] using ht
  · have hk1 : 1 ≤ ⌈t⌉₊ := by omega
    rw [Nat.cast_sub hk1,Nat.cast_one]
    have h := Nat.ceil_lt_add_one ht
    linarith

/-- Actual deletion of positive CURRENT degrees below `a sqrt(original n)`. -/
def realPeel (G : SimpleGraph V) (a : ℝ) : SimpleGraph V :=
  Cleanup.peeled G ⌈a * Real.sqrt (Fintype.card V)⌉₊

lemma realPeel_le (G : SimpleGraph V) (a : ℝ) : realPeel G a ≤ G :=
  Cleanup.peeled_le G _

lemma realPeel_degree (G : SimpleGraph V) (a : ℝ) (x : V)
    (hx : 0 < (realPeel G a).degree x) :
    a * Real.sqrt (Fintype.card V) ≤ ((realPeel G a).degree x : ℝ) := by
  rcases Cleanup.peeled_degree G ⌈a * Real.sqrt (Fintype.card V)⌉₊ x with hz | hk
  · change (realPeel G a).degree x = 0 at hz
    omega
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)

lemma realPeel_bill (G : SimpleGraph V) (a : ℝ) (ha : 0 ≤ a) :
    (G.edgeFinset.card : ℝ) - ((realPeel G a).edgeFinset.card : ℝ) ≤
      a * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) := by
  have hN := Cleanup.peeled_loss G ⌈a * Real.sqrt (Fintype.card V)⌉₊
  have hR : (G.edgeFinset.card : ℝ) ≤ ((realPeel G a).edgeFinset.card : ℝ) +
      ((⌈a * Real.sqrt (Fintype.card V)⌉₊ - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast hN
  have hceil := ceil_sub_one_le (a * Real.sqrt (Fintype.card V))
    (mul_nonneg ha (Real.sqrt_nonneg _))
  have hmul := mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg (Fintype.card V) :
    (0 : ℝ) ≤ Fintype.card V)
  nlinarith only [hR,hmul]

end
end F160Bridge.NormalForm
