import Submission.TriCRTGrid

/-! Signed cyclic Fourier coefficients, top projections and exact agreement with the
ordinary integer Fourier transform. Frequencies are in turns. -/
namespace Erdos773.TriCRT
open Finset Complex
open scoped BigOperators ComplexConjugate
noncomputable section

variable {s : ℕ} [NeZero s]

def wave (e : ℤˣ) (k r : ZMod s) := ZMod.stdAddChar ((↑(e:ℤ):ZMod s)*k*r)
def coeff (e : ℤˣ) (A : ZMod s → ℂ) (k : ZMod s) := (∑ r, A r * wave e (-k) r) / s
def synth (e : ℤˣ) (b : ZMod s → ℂ) (r : ZMod s) := ∑ k, b k * wave e k r

theorem wave_int (e : ℤˣ) (k x : ℤ) : wave e (k : ZMod s) x = turn ((e:ℤ)*(k:ℝ)*x/s) := by
  rw [show ((e:ℤ)*(k:ℝ)*x/s) = (↑((e:ℤ)*k*x) : ℝ)/s by push_cast; rfl,
    turn_int_div]; simp [wave]

lemma wave_symm (e : ℤˣ) (k r : ZMod s) : wave e k r = wave e r k := by
  unfold wave; congr 1; ring
lemma wave_neg_symm (e : ℤˣ) (k r : ZMod s) : wave e (-k) r = wave e (-r) k := by
  unfold wave; congr 1; ring

lemma orthogonal (e : ℤˣ) (j k : ZMod s) :
    (∑ r, wave e j r * wave e (-k) r) = if j=k then (s:ℂ) else 0 := by
  have u : IsUnit ((e:ℤ) : ZMod s) := e.isUnit.map (Int.castRingHom _)
  have term (r : ZMod s) : wave e j r * wave e (-k) r =
      ZMod.stdAddChar (r * ((↑(e:ℤ):ZMod s)*(j-k))) := by
    rw [wave, wave, ← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [term]; rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card]
  by_cases he : j=k
  · simp [he]
  · have h : (↑(e:ℤ):ZMod s)*(j-k) ≠ 0 := by
      rw [← u.unit_spec, Ne, Units.mul_right_eq_zero, sub_eq_zero]; exact he
    simp [he,h]

theorem coeff_synth (e : ℤˣ) (b : ZMod s → ℂ) (k : ZMod s) : coeff e (synth e b) k = b k := by
  unfold coeff synth; simp_rw [sum_mul]; rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum, orthogonal, mul_ite, mul_zero]
  simp [NeZero.ne s]

theorem synth_coeff (e : ℤˣ) (A : ZMod s → ℂ) (r : ZMod s) : synth e (coeff e A) r = A r := by
  unfold synth coeff; simp_rw [div_mul_eq_mul_div, ← sum_div, sum_mul]; rw [sum_comm]
  conv_lhs => enter [1,2,x,2,k]; rw [mul_assoc, mul_comm (wave e (-k) x), wave_symm e k r,
    wave_neg_symm e k x]
  simp_rw [← mul_sum, orthogonal, mul_ite, mul_zero]; simp [NeZero.ne s]

/-- Exact frequency identity even if k is a *noncanonical* representative from a much
larger common modulus. -/
theorem coeff_table (S : Finset ℤ) (N : ℕ) (e : ℤˣ) (g : ℤ → ℂ) (θ : ℝ) (k : ℤ) :
    coeff e (table S N s e g θ) (k : ZMod s) = hat S N g ((e:ℤ)*(θ+k)/s) := by
  unfold coeff table
  simp_rw [mul_assoc, ← mul_sum, sum_collect]
  have h (x : S) : turn (-(e:ℤ)*(θ*(x:ℤ))/s) * wave e (-(k:ZMod s)) (x:ℤ) =
      turn (-((e:ℤ)*(θ+k)/s)*(x:ℤ)) := by
    rw [← Int.cast_neg k, wave_int, ← turn_add]; congr 1; push_cast; ring
  simp only [mul_assoc, h]; rw [sum_coe_sort S (fun x => g x * turn (-((e:ℤ)*(θ+k)/s)*x))]
  unfold hat; field_simp [NeZero.ne s]

/-- Fourier projection onto coefficients of modulus at least τ. -/
def top (e : ℤˣ) (A : ZMod s → ℂ) (τ : ℝ) :=
  synth e (fun k => if τ ≤ ‖coeff e A k‖ then coeff e A k else 0)
@[simp] theorem coeff_top (e : ℤˣ) (A : ZMod s → ℂ) (τ : ℝ) (k : ZMod s) :
    coeff e (top e A τ) k = if τ ≤ ‖coeff e A k‖ then coeff e A k else 0 := coeff_synth ..

theorem le_of_coeff_top_ne {e : ℤˣ} {A : ZMod s → ℂ} {τ : ℝ} {k : ZMod s}
    (h : coeff e (top e A τ) k ≠ 0) : τ ≤ ‖coeff e A k‖ := by
  by_contra! hn; simp [hn.not_ge] at h

end
end Erdos773.TriCRT
