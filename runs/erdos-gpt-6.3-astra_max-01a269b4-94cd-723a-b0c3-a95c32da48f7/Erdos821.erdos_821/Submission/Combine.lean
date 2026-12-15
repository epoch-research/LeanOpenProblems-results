import Submission.Mellin
import Submission.Cutoff

/-! Rational additive characters reduce the centered exponential sum to residue boxes. -/
noncomputable section
namespace E821
open Finset

lemma e_rat_mod (z : ℕ × ℕ) (x y : ℕ) (h : x ≡ y [MOD z.1]) :
    e ((x:ℝ)*ratf z) = e ((y:ℝ)*ratf z) := by
  have hp : e (ratf z) ^ z.1 = 1 := by
    rw [← e_nat_mul, ratf]
    by_cases hq : z.1 = 0
    · simp [hq]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq), e_nat]
  have red (n : ℕ) : e (ratf z) ^ n = e (ratf z) ^ (n % z.1) := by
    conv_lhs => rw [← Nat.mod_add_div n z.1, pow_add, pow_mul, hp, one_pow, mul_one]
  rw [e_nat_mul, e_nat_mul, red x, red y, show x % z.1 = y % z.1 from h]

lemma e_rat_orth (Q : ℕ) (z : ℕ × ℕ) (hz : z ∈ freq Q) (a : ℕ) :
    ∑ b ∈ range z.1, e (((a*b:ℕ):ℝ)*ratf z) = if z.1 ∣ a then (z.1:ℂ) else 0 := by
  obtain ⟨hlt, hc⟩ := (mem_filter.mp hz).2
  have hq : 0 < z.1 := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hone : e ((a:ℝ)*ratf z) = 1 ↔ z.1 ∣ a := by
    refine Iff.trans ?_ (hc.symm.dvd_mul_right (m := a))
    rw [← Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hq.ne', e, Real.fourierChar_apply, ratf]
    push_cast
    ring_nf
  have phase (b : ℕ) : e (((a*b:ℕ):ℝ)*ratf z) = e ((a:ℝ)*ratf z)^b := by
    rw [← e_nat_mul, Nat.cast_mul, mul_comm (a:ℝ), mul_assoc]
  simp_rw [phase]
  by_cases ha : z.1 ∣ a
  · simp [hone.mpr ha, ha]
  rw [if_neg ha, geom_sum_eq (mt hone.mp ha), ← phase,
    e_rat_mod z _ 0 (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))]
  simp

private lemma sum_residues {q : ℕ} (hq : 0 < q) (s : Finset ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ s, f n = ∑ r ∈ range q, ∑ n ∈ s with n % q = r, f n :=
  (sum_fiberwise_of_maps_to (g := fun n => n % q)
    (fun n _ => mem_range.mpr (Nat.mod_lt n hq)) f).symm

private lemma residue_eq {q r n : ℕ} {s : Finset ℕ} (hr : r ∈ range q)
    (hn : n ∈ s.filter fun x => x % q = r) : n ≡ r [MOD q] := by
  rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hr)]
  exact (mem_filter.mp hn).2

private lemma sum_bal (Q : ℕ) (z : ℕ × ℕ) (hz : z ∈ freq Q) (H : ℕ) (φ : ℕ → ℂ) (a : ℕ) :
    (∑ c ∈ dy H, e (((a*c:ℕ):ℝ)*ratf z) * φ (a*c)) -
      (if z.1 ∣ a then (a:ℂ)⁻¹ * ∑ n ∈ dy (a*H), φ n else 0) =
    ∑ b ∈ range z.1, e (((a*b:ℕ):ℝ)*ratf z) * bal a H z.1 b φ := by
  have hq : 0 < z.1 := lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp hz).2.1
  simp only [bal, mul_sub, sum_sub_distrib, ← sum_mul, e_rat_orth Q z hz]
  congr 1
  · rw [sum_residues hq (dy H)]
    refine sum_congr rfl fun b hb => ?_
    rw [slab, Nat.mod_eq_of_lt (mem_range.mp hb), mul_sum]
    refine sum_congr rfl fun c hc => ?_
    rw [e_rat_mod z _ _ ((residue_eq hb hc).mul_left a)]
  · split
    · rw [fill, mul_inv, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'), one_mul]
    · rw [zero_mul]

private lemma bound_range (q : ℕ) (f : ℕ → ℂ) (B : ℝ)
    (h : ∀ r ∈ range q, ‖f r‖ ≤ B) : ‖∑ r ∈ range q, f r‖ ≤ (q:ℝ) * B := by
  exact (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq (by simp))

theorem combine (D S : Finset ℕ) (A : ℕ → ℂ) (H : ℕ) (φ : ℕ → ℂ) (Q : ℕ)
    (z : ℕ × ℕ) (hz : z ∈ freq Q) (M : ℝ)
    (hb : ∀ (D' S' : Finset ℕ), D' ⊆ D → S' ⊆ S → ∀ b : ℕ, ‖box D' S' A H z.1 b φ‖ ≤ M) :
    ‖∑ d ∈ D, ∑ j ∈ S, A d * ((∑ c ∈ dy H, e (((d*j*c : ℕ) : ℝ) * ratf z) * φ (d*j*c)) -
      if z.1 ∣ d*j then ((↑(d*j:ℕ):ℂ)⁻¹ * ∑ n ∈ dy (d*j*H), φ n) else 0)‖ ≤ (z.1:ℝ)^3 * M := by
  have hq : 0 < z.1 := lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp hz).2.1
  simp_rw [sum_bal Q z hz H φ, mul_sum, sum_comm (s := S) (t := range z.1)]
  rw [sum_comm, show (z.1:ℝ)^3 * M = z.1 * (z.1 * (z.1 * M)) by ring]
  refine bound_range _ _ _ fun b _ => ?_
  rw [sum_residues hq D]
  refine bound_range _ _ _ fun r hr => ?_
  simp_rw [sum_residues hq S]
  rw [sum_comm]
  refine bound_range _ _ _ fun s hs => ?_
  let D' := D.filter fun d => d % z.1 = r
  let S' := S.filter fun j => j % z.1 = s
  calc
    _ = ‖e (((r*s*b:ℕ):ℝ)*ratf z) * box D' S' A H z.1 b φ‖ := by
      congr 1
      rw [box, mul_sum]
      refine sum_congr rfl fun d hd => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have h := ((residue_eq hr hd).mul (residue_eq hs hj)).mul_right b
      rw [e_rat_mod z _ _ h, mul_left_comm]
    _ ≤ M := by
      rw [norm_mul, norm_e, one_mul]
      exact hb D' S' (filter_subset _ _) (filter_subset _ _) b

end E821
