import FormalConjecturesUtil

/-! Upper-tail path count and an integer harmonic column on Pascal's graph. -/
namespace PascalHarm13
open Finset

/-- Terminal paths reaching a label at least `a`, counted from `(i,j)` at depth `m`. -/
def mass (a m i j : ℕ) : ℕ :=
  ∑ k ∈ range (m-i+1), if a ≤ j+k then (m-i).choose k else 0

private lemma rec_sum (a n j : ℕ) :
    (∑ k ∈ range ((n+1)+1), if a ≤ j+k then (n+1).choose k else 0) =
      (∑ k ∈ range (n+1), if a ≤ j+k then n.choose k else 0) +
      (∑ k ∈ range (n+1), if a ≤ (j+1)+k then n.choose k else 0) := by
  let f := fun k ↦ if a ≤ j+k then n.choose k else 0
  let g := fun k ↦ if a ≤ j+1+k then n.choose k else 0
  have hf : f (n+1) = 0 := by simp [f]
  have hshift : (∑ k ∈ range (n+1), f (k+1)) + f 0 = ∑ k ∈ range (n+1), f k := by
    rw [← sum_range_succ', sum_range_succ _ (n+1), hf, add_zero]
  rw [sum_range_succ' _ (n+1)]
  have hrec (k : ℕ) : (if a ≤ j+(k+1) then (n+1).choose (k+1) else 0) =
      g k + f (k+1) := by
    simp only [g, f, Nat.choose_succ_succ, show j + 1 + k = j + (k + 1) by omega]
    split <;> simp_all
  simp_rw [hrec, sum_add_distrib]
  change (∑ k ∈ range (n+1), g k) + (∑ k ∈ range (n+1), f (k+1)) + _ =
    (∑ k ∈ range (n+1), f k) + ∑ k ∈ range (n+1), g k
  simp only [Nat.choose_zero_right, add_zero, f] at hshift ⊢
  omega

theorem mass_step {a m i j : ℕ} (hi : i < m) :
    mass a m i j = mass a m (i+1) j + mass a m (i+1) (j+1) := by
  unfold mass
  rw [show m - i = (m - (i+1)) + 1 by omega]
  exact rec_sum _ _ _

@[simp] theorem mass_end (a m j : ℕ) :
    mass a m m j = if a ≤ j then 1 else 0 := by simp [mass]

theorem mass_root (a m : ℕ) :
    mass a m 0 0 = ∑ k ∈ Icc a m, m.choose k := by
  simp only [mass, Nat.sub_zero, Nat.zero_add]
  rw [← sum_filter]
  congr 1
  ext k
  simp; omega

/-- Integer harmonic potential (the power of two clears all denominators). -/
def pot (a m i j : ℕ) : ℤ := (2 : ℤ)^i * mass a m i j

theorem pot_step {a m i j : ℕ} (hi : i < m) :
    2 * pot a m i j = pot a m (i+1) j + pot a m (i+1) (j+1) := by
  simp only [pot, mass_step (a:=a) (j:=j) hi, Nat.cast_add, pow_succ]; ring

@[simp] theorem pot_end (a m j : ℕ) :
    pot a m m j = if a ≤ j then (2 : ℤ)^m else 0 := by
  by_cases h : a ≤ j <;> simp [pot,h]

@[simp] theorem pot_root (a m : ℕ) :
    pot a m 0 0 = (∑ k ∈ Icc a m, (m.choose k : ℤ)) := by
  simp [pot, mass_root]

end PascalHarm13
