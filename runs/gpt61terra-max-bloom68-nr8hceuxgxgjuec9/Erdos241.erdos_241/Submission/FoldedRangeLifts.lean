import Mathlib

/-! Arithmetic needed to partition a folded 4-difference fiber into its
at most four integer lifts. -/

open Finset
namespace IndependentUpperRange

/-- In any interval [-2n,2n), a fixed residue has at most four explicit lifts. -/
theorem four_lift_candidates {n y : ℤ} (hn : 0<n) (hlo : -2*n ≤ y) (hhi : y < 2*n) :
    y ∈ ({y%n-2*n, y%n-n, y%n, y%n+n} : Finset ℤ) := by
  by_cases h0 : 0 ≤ y
  · by_cases h1 : y < n
    · have hm : y%n=y := Int.emod_eq_of_lt h0 h1
      simp [hm]
    · have hl : 0 ≤ y-n := by omega
      have hr : y-n < n := by omega
      have hmod : (y-n)%n=y%n := by
        simpa using Int.add_mul_emod_self_left y n (-1)
      have hm : y%n=y-n := by rw [←hmod, Int.emod_eq_of_lt hl hr]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      right; right; right
      omega
  · by_cases h1 : -n ≤ y
    · have hl : 0 ≤ y+n := by omega
      have hr : y+n < n := by omega
      have hmod : (y+n)%n=y%n := by
        simpa using Int.add_mul_emod_self_left y n 1
      have hm : y%n=y+n := by rw [←hmod, Int.emod_eq_of_lt hl hr]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      right; left
      omega
    · have hl : 0 ≤ y+2*n := by omega
      have hr : y+2*n < n := by omega
      have hmod : (y+2*n)%n=y%n := by
        simpa [mul_comm] using Int.add_mul_emod_self_left y n 2
      have hm : y%n=y+2*n := by rw [←hmod, Int.emod_eq_of_lt hl hr]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      left
      omega

/-- In the strict interval (-2n,2n), the zero residue has only -n,0,n as lifts. -/
theorem zero_lift_candidates {n y : ℤ} (hn : 0<n) (hlo : -2*n < y) (hhi : y < 2*n)
    (hm : y%n=0) : y ∈ ({-n,0,n} : Finset ℤ) := by
  have h := four_lift_candidates hn (le_of_lt hlo) hhi
  simp only [hm, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with h | h | h | h <;> omega

#print axioms four_lift_candidates
#print axioms zero_lift_candidates
end IndependentUpperRange
