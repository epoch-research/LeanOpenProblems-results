import Submission.Harness

/-! Frequencies for the split prime projections. -/
noncomputable section
namespace Moat
namespace Fourier
open Finset
open scoped BigOperators ComplexConjugate Real

def ph (t : ℝ) := Complex.exp (2 * π * Complex.I * t)

@[simp] theorem ph_zero : ph 0 = 1 := by simp [ph]
@[simp] theorem norm_ph (t : ℝ) : ‖ph t‖ = 1 := by simp [ph, Complex.norm_exp]

theorem ph_add (t u : ℝ) : ph (t+u) = ph t * ph u := by
  simp only [ph, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem ph_neg (t : ℝ) : ph (-t) = conj (ph t) := by
  simp [ph, ← Complex.exp_conj, map_ofNat]

theorem ph_sub (t u : ℝ) : ph (t-u) = ph t * conj (ph u) := by
  rw [sub_eq_add_neg, ph_add, ph_neg]

theorem ph_zmod {n : ℕ} [NeZero n] (a : ℤ) :
    ph ((a:ℝ)/n) = ZMod.stdAddChar (a : ZMod n) := by
  rw [ZMod.stdAddChar_coe, ph, Complex.ofReal_div]; push_cast; ring_nf

theorem ph_zmod_val {n : ℕ} [NeZero n] (k : ZMod n) (a : ℤ) :
    ph ((k.val:ℝ)/n * a) = ZMod.stdAddChar (k * (a:ZMod n)) := by
  simpa [div_mul_eq_mul_div] using ph_zmod (n:=n) ((k.val:ℤ)*a)

abbrev Fr := (i : SP) × F i

def nontriv (I : Finset SP) : Finset Fr := I.sigma (fun _ ↦ univ.erase 0)

theorem mem_nontriv {I : Finset SP} {x : Fr} : x ∈ nontriv I ↔ x.1 ∈ I ∧ x.2 ≠ 0 := by
  simp [nontriv]

def freqX (x : Fr) := (x.2.val:ℝ) / x.1.p

def freqY (x : Fr) := ((x.2*x.1.rt).val:ℝ) / x.1.p

def pix (n : ℕ) (a : ℝ) := (⌊a*n⌋₊ : ZMod n)

def wave (r s : ℝ) (z : GaussianInt) := ph (r*z.re) * ph (s*z.im)

theorem wave_eq (i : SP) (a : F i) (z : GaussianInt) :
    wave (freqX ⟨i,a⟩) (freqY ⟨i,a⟩) z = ZMod.stdAddChar (a * red i z) := by
  change ph ((a.val:ℝ)/i.p * z.re) * ph (((a*i.rt).val:ℝ)/i.p * z.im) = _
  rw [ph_zmod_val, ph_zmod_val, red_eq, mul_add, AddChar.map_add_eq_mul]
  congr 2; ring

/-- Global sampling inequality in terms of an arbitrary wave kernel. -/
def Bessel {ι : Type*} (S : Finset GaussianInt) (T : Finset ι)
    (V : ι → GaussianInt → ℂ) (B : ℝ) : Prop :=
  ∀ f : GaussianInt → ℂ, ∑ t ∈ T, ‖∑ z ∈ S, f z * V t z‖ ^ 2 ≤ B * ∑ z ∈ S, ‖f z‖ ^ 2

end Fourier
end Moat
