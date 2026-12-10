import Submission.TriCRT773

/-! The dual certificate for a cyclic Fourier tail. The test table is conjugated;
its pairing against the original table is the *squared* residual energy. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section
variable {s : ℕ} [NeZero s]

private lemma coeff_sub_apply (e : ℤˣ) (A B : ZMod s → ℂ) (k : ZMod s) :
    coeff e (A - B) k = coeff e A k - coeff e B k := by
  simp only [coeff_dft, map_sub, Pi.sub_apply, mul_sub]

/-- A coefficient on the threshold is included in the head, so its residual is zero.
Conjugation reverses the unsigned frequency, but leaves the cap unchanged. -/
theorem conj_tail_dft_le (e : ℤˣ) (A : ZMod s → ℂ) {τ : ℝ} (hτ : 0 ≤ τ) (k : ZMod s) :
    ‖(s:ℂ)⁻¹ * ZMod.dft (fun r => conj ((A - top e A τ) r)) k‖ ≤ τ := by
  rw [top_eq_unsigned e]
  let T := A - top 1 A τ
  have h := coeff_dft (1 : ℤˣ) (fun r => conj (T r)) k
  simp only [Units.val_one, Int.cast_one, one_mul] at h
  have hc : coeff 1 (fun r => conj (T r)) k = conj (coeff 1 T (-k)) := by
    simp only [coeff, map_div₀, map_natCast, map_sum, map_mul, conj_wave, neg_neg]
  change ‖(s:ℂ)⁻¹ * ZMod.dft (fun r => conj (T r)) k‖ ≤ τ
  rw [← h, hc, Complex.norm_conj, show coeff 1 T (-k) = _ from coeff_sub_apply .., coeff_top]
  split_ifs with hhead
  · simpa only [sub_self, norm_zero] using hτ
  · simpa only [sub_zero] using (lt_of_not_ge hhead).le

/-- Parseval with the conjugate residual. On each frequency, either the residual
vanishes or it is the full coefficient, giving exact head/tail orthogonality. -/
theorem tail_energy_eq_pairing (e : ℤˣ) (A : ZMod s → ℂ) (τ : ℝ) :
    ((l2 (A - top e A τ)^2 : ℝ) : ℂ) = 𝔼 r, A r * conj ((A - top e A τ) r) := by
  have h := inner_synth e A (coeff e (A - top e A τ))
  simp only [synth_coeff] at h
  rw [cyclic_parseval e, Complex.ofReal_sum, h]
  apply sum_congr rfl; intro k _
  rw [coeff_sub_apply, coeff_top]
  split_ifs <;> simp [Complex.mul_conj, Complex.sq_norm]

/-- The spatial sup bound uses only the table sup and the Parseval `top_l1_le`.
There is no factor counting all the residues or all the head modes. -/
theorem conj_tail_norm_le (e : ℤˣ) (A : ZMod s → ℂ) {τ U : ℝ} (hτ : 0 < τ)
    (hA : ∀ r, ‖A r‖ ≤ U) (r : ZMod s) : ‖conj ((A - top e A τ) r)‖ ≤ U + U^2/τ := by
  have hE : l2 A^2 ≤ U^2 := by
    rw [sq_l2, ← Fintype.expect_const (ι := ZMod s) (U^2)]
    exact expect_le_expect fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hA k) 2
  have htop : ‖top e A τ r‖ ≤ l2 A^2/τ := calc
    _ = ‖synth e (coeff e (top e A τ)) r‖ := by rw [synth_coeff]
    _ ≤ ∑ k, ‖coeff e (top e A τ) k‖ := by
      simpa only [synth, norm_mul, wave, AddChar.norm_apply, mul_one] using
        norm_sum_le univ (fun k => coeff e (top e A τ) k * wave e k r)
    _ ≤ _ := top_l1_le e A hτ
  rw [Complex.norm_conj, Pi.sub_apply]
  exact (norm_sub_le ..).trans (add_le_add (hA r) (htop.trans (div_le_div_of_nonneg_right hE hτ.le)))

lemma turn_mul_int (u : ℝ) (x : ℤ) : turn (u*x) = turn u ^ x := by
  unfold turn; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring

/-- Undo residue collection in a pairing with *any* test, preserving the signed
turn on the actual integer x (including negative x). Normalization is by N. -/
theorem table_pairing (V : Finset ℤ) (N : ℕ) [NeZero N] (e : ℤˣ) (g : ℤ → ℂ)
    (θ : ℝ) (c : ZMod s → ℂ) :
    (𝔼 r, table V N s e g θ r * c r) =
      (∑ x ∈ V, g x * c (x : ZMod s) * turn (-(e:ℤ)*θ/s)^x) / (N:ℂ) := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  unfold table
  simp_rw [mul_assoc ((s:ℂ)/N), ← mul_sum, sum_collect]
  have ht (x : ℤ) : turn (-(e:ℤ)*θ*x/s) = turn (-(e:ℤ)*θ/s)^x := by
    rw [← turn_mul_int]; congr 1; ring
  have hp (x : V) : g x * turn (-(e:ℤ)*θ*x/s) * c (x:ℤ) =
      g x * c (x:ℤ) * turn (-(e:ℤ)*θ/s)^(x:ℤ) := by rw [ht]; ring
  simp_rw [hp]
  rw [sum_coe_sort V (fun x => g x * c (x:ZMod s) * turn (-(e:ℤ)*θ/s)^x)]
  field_simp [NeZero.ne s, NeZero.ne N]

end
end Erdos773.TriCRT
