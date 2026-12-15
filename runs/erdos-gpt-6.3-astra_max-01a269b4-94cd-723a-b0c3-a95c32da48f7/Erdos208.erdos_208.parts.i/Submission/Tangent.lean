import Submission.MomentReduction

/-! # The first derivative test on the prime bases of a cluster -/

namespace Erdos208
open Finset Polynomial

/-- Ordinary polynomial differentiation on the prime bases gives the
required centered moments, including their denominator. -/
theorem power_moments_of_differentiation {ι : Type*} (U : Finset ι) (b : ι)
    (p q : ι → ℕ) (e r : ℕ) (hr : 2 ≤ r) (he : 0 < e) (hp : 0 < p b)
    (hq : q b = p b ^ e) (hu : ∀ i ∈ U, q i = p i ^ e)
    (c : ι → ℤ) (v : ℤ)
    (hd : ∀ F : ℝ[X], F.natDegree ≤ e*r →
      (∑ i ∈ U, (c i:ℝ) * F.eval (p i : ℝ)) = (v:ℝ) * F.derivative.eval (p b : ℝ)) :
    let u (i : ι) : ℝ := 1 - (q i:ℝ)/q b
    (∑ i ∈ U, (c i:ℝ)) = 0 ∧
    (∑ i ∈ U, (c i:ℝ) * u i) = ((-(e:ℤ)*v : ℤ):ℝ)/p b ∧
    ∀ j : ℕ, 2 ≤ j → j < r → (∑ i ∈ U, (c i:ℝ) * u i^j) = 0 := by
  let F : ℝ[X] := 1 - X ^ e * C ((p b:ℝ)^e)⁻¹
  have hdeg : F.natDegree ≤ e := by
    unfold F
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · apply natDegree_mul_le.trans
      simp
  have p0 : (p b:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have f0 : F.eval (p b : ℝ) = 0 := by simp [F,p0]
  have f1 : F.derivative.eval (p b : ℝ) = -(e:ℝ)/(p b:ℝ) := by
    simp [F,derivative_pow]
    have ht : (p b:ℝ)^e = (p b:ℝ)^(e-1) * p b := by
      rw [← pow_succ, Nat.sub_add_cancel he]
    rw [ht]; field_simp
  have ev (i : ι) (hi : i ∈ U) : F.eval (p i : ℝ) = 1-(q i:ℝ)/q b := by
    simp [F,hu i hi,hq,div_eq_mul_inv]; ring
  have hle : e ≤ e*r := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨by simpa using hd 1 (by simp),?_,?_⟩
  · have h := hd F (hdeg.trans hle)
    rw [f1] at h
    refine (sum_congr rfl (fun i hi => congrArg (fun x : ℝ => (c i:ℝ) * x) (ev i hi).symm)).trans (h.trans ?_)
    push_cast; ring
  · intro j hj hj'
    have hjd : (F^j).natDegree ≤ e*r := by rw [natDegree_pow]; rw [Nat.mul_comm e r]; gcongr
    have h := hd (F^j) hjd
    have hn : j-1 ≠ 0 := by omega
    simp [derivative_pow,f0,zero_pow hn] at h
    refine (sum_congr rfl ?_).trans h
    intro i hi
    rw [ev i hi]

end Erdos208
