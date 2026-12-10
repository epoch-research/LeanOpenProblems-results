import Mathlib

open Finset
namespace Erdos713.Latin
open scoped Classical

noncomputable def hd {X : Type*} [Fintype X] (p q : Equiv.Perm X) : ℝ :=
  (hammingDist (fun x => p x) (fun x => q x) : ℝ) / (Fintype.card X : ℝ)

noncomputable def matchingRows {X : Type*} [Fintype X] (S : Finset (Equiv.Perm X))
    (u : Equiv.Perm X) (ε : ℝ) : Finset (Equiv.Perm X) :=
  S.filter fun p => ∃ q ∈ S, hd (u * p) q ≤ ε

/-- A partially-filled Latin square on padded row, column, and symbol sets. -/
structure Table (X : Type*) where
  dom : X → Finset X
  entry : X → X → X
  rowInj : ∀ i x y, x ∈ dom i → y ∈ dom i → entry i x = entry i y → x = y
  colInj : ∀ i j x, x ∈ dom i → x ∈ dom j → entry i x = entry j x → i = j
  flip : ∀ i j x y, x ∈ dom i → y ∈ dom i → x ∈ dom j → y ∈ dom j →
    entry i x = entry j y → entry i y = entry j x

/-- Normalized permutations with retained cells witnessing the approximate Latin property. -/
structure RowSystem (X : Type*) [Fintype X] (θ : ℝ) where
  S : Finset (Equiv.Perm X)
  filled : Equiv.Perm X → Finset X
  size_lo : (1-θ)*(Fintype.card X : ℝ) ≤ S.card
  size_hi : S.card ≤ Fintype.card X
  full : ∀ s ∈ S, (1-θ)*(Fintype.card X : ℝ) ≤ (filled s).card
  latin : ∀ s ∈ S, ∀ t ∈ S, ∀ x ∈ filled s, x ∈ filled t → s x = t x → s = t
  invol : ∀ s ∈ S, hd (s*s) 1 ≤ θ
  commute : ∀ s ∈ S, ∀ t ∈ S, hd (s*t) (t*s) ≤ θ

@[simp] theorem hd_self {X : Type*} [Fintype X] (p : Equiv.Perm X) : hd p p = 0 := by simp [hd]

theorem hd_comm {X : Type*} [Fintype X] (p q : Equiv.Perm X) : hd p q = hd q p := by
  rw [hd, hd, hammingDist_comm]

theorem hd_nonneg {X : Type*} [Fintype X] (p q : Equiv.Perm X) : 0 ≤ hd p q := by
  unfold hd; positivity

theorem hd_triangle {X : Type*} [Fintype X] (p q r : Equiv.Perm X) : hd p r ≤ hd p q + hd q r := by
  unfold hd; rw [← add_div, ← Nat.cast_add]; gcongr; apply hammingDist_triangle

@[simp] theorem hd_mul_left {X : Type*} [Fintype X] (u p q : Equiv.Perm X) : hd (u*p) (u*q) = hd p q := by
  unfold hd; change ((hammingDist (fun i => u (p i)) (fun i => u (q i)) : ℕ) : ℝ) / _ = _
  rw [hammingDist_comp (fun _i (z : X) => u z) (fun _i => u.injective)]

@[simp] theorem hd_mul_right {X : Type*} [Fintype X] (p q u : Equiv.Perm X) : hd (p*u) (q*u) = hd p q := by
  classical
  unfold hd hammingDist; congr 2
  exact card_bij' (fun a _ => u a) (fun a _ => u.symm a)
    (by intro a ha; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)
    (by intro a ha; refine mem_filter.mpr ⟨mem_univ _, ?_⟩; change p (u (u.symm a)) ≠ q (u (u.symm a)); simpa only [Equiv.apply_symm_apply] using (mem_filter.mp ha).2)
    (by simp) (by simp)

theorem hd_mul_mul_le {X : Type*} [Fintype X] (p q r s : Equiv.Perm X) :
    hd (p*q) (r*s) ≤ hd p r + hd q s := by
  simpa using hd_triangle (p*q) (r*q) (r*s)

end Erdos713.Latin
