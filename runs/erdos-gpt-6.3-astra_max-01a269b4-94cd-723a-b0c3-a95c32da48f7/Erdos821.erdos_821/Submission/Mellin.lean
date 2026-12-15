import Submission.Log
/-! Tests on the multiplicative circle and the centering on each dyadic box. -/
noncomputable section
namespace E821
open Finset Real

def dy (V : ℕ) := Ico V (2*V)
def modes (T : ℕ) := Icc (-(T:ℤ)) T

def mch (P : ℝ) (m : ℤ) (n : ℕ) := e ((m : ℝ) / P * log n)
@[simp] lemma mch_norm (P : ℝ) (m : ℤ) (n : ℕ) : ‖mch P m n‖ = 1 := norm_e _
lemma mch_mul (P : ℝ) (m : ℤ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    mch P m (x*y) = mch P m x * mch P m y := by
  simp only [mch, Nat.cast_mul, Real.log_mul (by positivity : (x:ℝ) ≠ 0) (by positivity : (y:ℝ) ≠ 0),
    mul_add,e_add]

def dir (P : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (m : ℤ) := ∑ n ∈ s, A n * mch P m n
def slab (H q b : ℕ) := (dy H).filter fun c => c % q = b % q

def fill (a H q : ℕ) (v : ℕ → ℂ) := ((q:ℂ)*a)⁻¹ * ∑ n ∈ dy (a*H), v n

def bal (a H q b : ℕ) (v : ℕ → ℂ) := (∑ c ∈ slab H q b, v (a*c)) - fill a H q v

def box (D S : Finset ℕ) (A : ℕ → ℂ) (H q b : ℕ) (v : ℕ → ℂ) :=
  ∑ d ∈ D, ∑ j ∈ S, A d * bal (d*j) H q b v
@[simp] lemma dy_card (H : ℕ) : (dy H).card = H := by simp [dy, two_mul]
lemma dy_pos {H n : ℕ} (h : n ∈ dy H) : 0 < n := by simp [dy] at h; omega
end E821
