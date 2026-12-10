import Submission.TriCRTCount
import Submission.TriCRTFourier
import Submission.FlatTailCRTBase

/-! The whole triangle is exactly the sum of the products of the three Fourier
coefficients on ONE common branch. Finite orthogonality on the ambient modulus proves
this without any independent choice of an alias for a slot. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

private lemma sum_triple {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → ℂ) (g : Y → ℂ) (h : Z → ℂ) :
    (∑ x, f x)*(∑ y, g y)*(∑ z, h z) = ∑ p : X × Y × Z, f p.1*g p.2.1*h p.2.2 := by
  simp only [Fintype.sum_prod_type, mul_assoc, ← mul_sum, ← sum_mul]

lemma wave_neg_val {s : ℕ} [NeZero s] (e : ℤˣ) (k : ℕ) (r : ZMod s) :
    wave e (-(k:ZMod s)) r = turn (-(e:ℤ)*(k:ℝ)*r.val/s) := by
  have h := wave_int (s := s) e (-(k:ℤ)) (r.val:ℤ)
  simpa [mul_neg] using h

namespace Row
variable (R : Row)

def waves (j : ZMod R.Q) (r : R.Box) := wave R.e₁ (-(j.val : ZMod R.s₁)) r.1 *
  wave R.e₂ (-(j.val : ZMod R.s₂)) r.2.1 * wave R.e₃ (-(j.val : ZMod R.s₃)) r.2.2

/-- The ambient character sum tests membership of exactly our signed kernel. -/
theorem sum_waves (r : R.Box) : (∑ j : ZMod R.Q, R.waves j r) = if R.On r then (R.Q:ℂ) else 0 := by
  let n := R.form r.1.val r.2.1.val r.2.2.val
  have hr : R.On r ↔ (R.Q:ℤ) ∣ n := by
    simpa [n] using R.on_intCast r.1.val r.2.1.val r.2.2.val
  have h (j : ZMod R.Q) : R.waves j r = turn (grid j * (↑(-n):ℝ)) := by
    simp only [waves, wave_neg_val, ← turn_add, grid, Int.cast_neg, n]
    congr 1
    rw [show (j.val:ℝ)/R.Q * -(↑(R.form r.1.val r.2.1.val r.2.2.val):ℝ) =
        -(j.val:ℝ)*((↑(R.form r.1.val r.2.1.val r.2.2.val):ℝ)/R.Q) by ring,
      form_div]; push_cast; ring
  simp_rw [h]; rw [sum_grid]; simp only [dvd_neg, hr]

def packet (A : ZMod R.s₁ → ℂ) (B : ZMod R.s₂ → ℂ) (C : ZMod R.s₃ → ℂ) (j : ZMod R.Q) :=
  coeff R.e₁ A j.val * coeff R.e₂ B j.val * coeff R.e₃ C j.val

theorem triangle_eq_packets (A : ZMod R.s₁ → ℂ) (B : ZMod R.s₂ → ℂ) (C : ZMod R.s₃ → ℂ) :
    R.triangle A B C = ∑ j : ZMod R.Q, R.packet A B C j := by
  let F (r : R.Box) := A r.1 * B r.2.1 * C r.2.2
  have h (j : ZMod R.Q) : R.packet A B C j = (∑ r : R.Box, F r * R.waves j r)/(R.Q:ℂ)^2 := by
    simp only [packet, coeff, div_mul_div_comm, sum_triple]
    congr 1
    · apply sum_congr rfl; intros; unfold F waves; ring
    · simp only [s₁,s₂,s₃,Q,Nat.cast_mul]; ring
  rw [triangle_full]; simp_rw [h, ← sum_div]; rw [sum_comm]
  simp_rw [← mul_sum, sum_waves]
  have sc (r : R.Box) : F r*(if R.On r then (R.Q:ℂ) else 0) = (R.Q:ℂ)*
      (F r * (if R.On r then 1 else 0)) := by split_ifs <;> ring
  simp_rw [sc, ← mul_sum]; change _ = (R.Q:ℂ)*_/_
  dsimp [F]; field_simp [R.ha,R.hb,R.hc,Q]

/-- The simultaneous residue indices in a packet really are one (unique) branch as in f135. -/
theorem packet_unique (j : ZMod R.Q) : ∃! l : Fin R.Q, FlatTailCRT.Branch R.a R.b R.c
    ((j.val:ZMod R.s₁).val) ((j.val:ZMod R.s₂).val) ((j.val:ZMod R.s₃).val) l := by
  have H (s : ℕ) : j.val ≡ (j.val:ZMod s).val [MOD s] := by simp only [ZMod.val_natCast, Nat.ModEq, Nat.mod_mod]
  exact FlatTailCRT.unique_branch R.ha R.hb R.hc R.ab R.ac
    ((H R.s₁).of_mul_left _ |>.symm.trans ((H R.s₂).of_mul_left _))
    ((H R.s₁).of_mul_right _ |>.symm.trans ((H R.s₃).of_mul_left _))
    ((H R.s₂).of_mul_right _ |>.symm.trans ((H R.s₃).of_mul_right _))

/-- A nonzero top triangle implies one common j with all three coefficients above
threshold; the cutoffs may differ from slot to slot. -/
theorem common_top (A : ZMod R.s₁ → ℂ) (B : ZMod R.s₂ → ℂ) (C : ZMod R.s₃ → ℂ)
    (u v w : ℝ) (hn : R.triangle (top R.e₁ A u) (top R.e₂ B v) (top R.e₃ C w) ≠ 0) :
    ∃ j : ZMod R.Q, u ≤ ‖coeff R.e₁ A j.val‖ ∧ v ≤ ‖coeff R.e₂ B j.val‖ ∧ w ≤ ‖coeff R.e₃ C j.val‖ := by
  rw [triangle_eq_packets] at hn
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hn
  simp only [packet, mul_ne_zero_iff] at hj
  exact ⟨j,le_of_coeff_top_ne hj.1.1,le_of_coeff_top_ne hj.1.2,le_of_coeff_top_ne hj.2⟩

end Row
end
end Erdos773.TriCRT
