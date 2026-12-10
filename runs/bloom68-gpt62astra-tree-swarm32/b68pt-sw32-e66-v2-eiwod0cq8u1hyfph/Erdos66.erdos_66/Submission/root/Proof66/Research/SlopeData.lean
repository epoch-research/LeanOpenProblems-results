import FormalConjecturesUtil

/-! # Cleared slopes and their square identities -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
namespace Erdos66.SlopeData
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def c (d : ι → ℕ) (η : ℕ) (s : ι → Bool) (i : ι) : ℕ := d i * (if s i then η else 1)
def mass (d : ι → ℕ) (η : ℕ) := η * ∏ i, d i
def amp (d : ι → ℕ) (η : ℕ) (s : ι → Bool) (i j : ι) : ℕ :=
  (if s i || s j then 1 else η) * ∏ k ∈ univ.erase i, d k
def theta {R : Type*} [Semiring R] (d : ι → ℕ) (η : ℕ) (s : ι → Bool) (α : ι → R) (i j : ι) :=
  (amp d η s i j : R) * α i * α j

def signClass (s : ι → Bool) (i j : ι) := (s i ^^ s j).toNat

private theorem amp_sq_mul (d : ι → ℕ) (η : ℕ) (s : ι → Bool) (i j : ι) :
    (amp d η s i j)^2 * c d η s i * c d η s j * d i * η ^ signClass s i j =
      (mass d η)^2 * d j := by
  rw [mass,← mul_prod_erase univ d (mem_univ i)]
  unfold amp c signClass
  cases h : s i <;> cases h' : s j <;> simp <;> ring

theorem theta_sq_mul {R : Type*} [CommSemiring R]
    (d : ι → ℕ) (η : ℕ) (s : ι → Bool) {α : ι → R} (hα : ∀ i, α i ^ 2 = (c d η s i : R))
    (i j : ι) : (theta d η s α i j)^2 * (d i : R) * (η : R) ^ signClass s i j =
        (mass d η : R)^2 * (d j : R) := by
  simp only [theta, mul_pow, hα]
  exact_mod_cast congrArg (Nat.cast : ℕ → R) (amp_sq_mul d η s i j)

section Field
variable {R : Type*} [Field R]

private theorem cast_ne_zero_of_mass_ne {d : ι → ℕ} {η : ℕ} (hm : (mass d η : R) ≠ 0)
    (i : ι) : (d i : R) ≠ 0 := by
  intro hi
  apply hm
  simp [mass, ← mul_prod_erase univ d (mem_univ i), hi]

theorem theta_ne_zero {d : ι → ℕ} {η : ℕ} {s : ι → Bool} {α : ι → R}
    (hm : (mass d η : R) ≠ 0) (hα : ∀ i, α i ^ 2 = (c d η s i : R)) (i j : ι) :
    theta d η s α i j ≠ 0 := by
  intro h
  have hs := theta_sq_mul d η s hα i j
  simp only [h, zero_pow (by decide : 2 ≠ 0), zero_mul] at hs
  exact (mul_ne_zero (pow_ne_zero _ hm) (cast_ne_zero_of_mass_ne hm j)) hs.symm

theorem eq_first_of_theta_sq_eq {d : ι → ℕ} {η : ℕ} {s : ι → Bool} {α β : ι → R}
    (hm : (mass d η : R) ≠ 0) (hd : Function.Injective fun i ↦ (d i : R))
    (hα : ∀ i, α i ^ 2 = (c d η s i : R)) (hβ : ∀ i, β i ^ 2 = (c d η s i : R))
    {i j k l : ι} (hsum : (d i : R) + (d j : R) = (d k : R) + (d l : R))
    (hsum0 : (d i : R) + (d j : R) ≠ 0) (hs : signClass s i j = signClass s k l)
    (heq : (theta d η s α i j)^2 = (theta d η s β k l)^2) : i = k := by
  have h₁ := theta_sq_mul d η s hα i j
  have h₂ := theta_sq_mul d η s hβ k l
  have hcross : (mass d η : R)^2 * ((d j : R) * (d k : R)) =
      (mass d η : R)^2 * ((d l : R) * (d i : R)) := by
    calc
      _ = (theta d η s α i j)^2 * (d i : R) * (η : R)^signClass s i j * (d k : R) := by
        rw [h₁]; ring
      _ = (theta d η s β k l)^2 * (d k : R) * (η : R)^signClass s k l * (d i : R) := by
        rw [heq, hs]; ring
      _ = _ := by rw [h₂]; ring
  have hc := mul_left_cancel₀ (pow_ne_zero _ hm) hcross
  apply hd
  apply mul_left_cancel₀ hsum0
  calc
    ((d i : R) + (d j : R)) * (d i : R) = ((d k : R) + (d l : R)) * (d i : R) := by rw [hsum]
    _ = (d i : R) * (d k : R) + (d l : R) * (d i : R) := by ring
    _ = ((d i : R) + (d j : R)) * (d k : R) := by rw [← hc]; ring

end Field

omit [Fintype ι] [DecidableEq ι] in
theorem exists_roots_of_legendre {p : ℕ} [Fact p.Prime] {d : ι → ℕ} {η : ℕ} {s : ι → Bool}
    (hd : ∀ i, legendreSym p (d i) = if s i then -1 else 1) (hη : legendreSym p η = -1) :
    ∃ α : ι → ZMod p, ∀ i, α i ^ 2 = (c d η s i : ZMod p) := by
  classical
  have h (i : ι) : IsSquare (c d η s i : ZMod p) := by
    by_contra! hn
    have hbad := (legendreSym.eq_neg_one_iff' p).mpr hn
    cases hs : s i <;> simp [c, hs, legendreSym.mul, hd, hη] at hbad
  choose α hα using h
  exact ⟨α, fun i ↦ by simpa [pow_two] using (hα i).symm⟩

end Erdos66.SlopeData
