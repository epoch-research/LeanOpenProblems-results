import Submission.Round.SwitchTable
import Mathlib.InformationTheory.Hamming
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! # Finite permutation metrics used in rounding the pencil table -/

namespace Detour713.PermRound

open Finset Equiv
open scoped Classical

abbrev Perms (m : ℕ) := Equiv.Perm (Fin m)

/-- Unnormalized Hamming distance. -/
def pd {m : ℕ} (a b : Perms m) : ℕ := hammingDist (a : Fin m → Fin m) b

variable {m : ℕ} (a b c : Perms m)

@[simp] theorem pd_self : pd a a = 0 := hammingDist_self _
theorem pd_comm : pd a b = pd b a := hammingDist_comm ..
theorem pd_triangle : pd a c ≤ pd a b + pd b c := hammingDist_triangle ..
theorem pd_le : pd a b ≤ m := by simpa [pd] using (hammingDist_le_card_fintype (x := (a : Fin m → Fin m)) (y := (b : Fin m → Fin m)))

@[simp] theorem pd_mul_left : pd (c*a) (c*b) = pd a b := by
  simp [pd,hammingDist, Equiv.Perm.mul_apply]

@[simp] theorem pd_mul_right : pd (a*c) (b*c) = pd a b := by
  classical
  unfold pd hammingDist
  apply card_bij' (fun x _ ↦ c x) (fun y _ ↦ c.symm y)
  · intro x hx; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro y hy; apply mem_filter.mpr; exact ⟨mem_univ _, by simpa only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using (mem_filter.mp hy).2⟩
  · simp
  · simp

theorem pd_mul (a b c d : Perms m) : pd (a*b) (c*d) ≤ pd a c + pd b d := by
  simpa only [pd_mul_right, pd_mul_left] using pd_triangle (a*b) (c*b) (c*d)

@[simp] theorem pd_inv : pd a⁻¹ b⁻¹ = pd a b := by
  calc
    _ = pd (a * a⁻¹ * b) (a * b⁻¹ * b) := by simp only [pd_mul_right, pd_mul_left]
    _ = _ := by simp [mul_assoc, pd_comm b a]

/-- A separated, mostly closed family of approximate involutions.
Constants are absolute. Successful products are measured for each retained
left factor and may use only elements of the same retained set as outputs. -/
structure IsFamily (S : Finset (Perms m)) : Prop where
  large : 9*m ≤ 10*S.card
  cap : S.card ≤ m
  sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 9*m ≤ 10*pd a b
  invol : ∀ a ∈ S, 100*pd (a*a) 1 ≤ m
  mul : ∀ a ∈ S, 99*S.card ≤ 100*(S.filter fun b ↦ ∃ c ∈ S, 100*pd (a*b) c ≤ m).card

end Detour713.PermRound
