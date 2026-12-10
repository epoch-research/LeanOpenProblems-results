import Submission.Rigidity713.Defs

/-! # Absolute counts for the near-Latin extraction

All estimates are in `ℕ`: `bit` is the indicator of an event and `diff` is the
indicator that two entries differ. In particular no conditioning on nonempty
fibres or division of Hamming distances is needed.
-/

open Finset Fintype
open scoped Classical

namespace Rigidity713.Latin

variable {V : Type*} [Fintype V]

noncomputable def bit (P : Prop) : ℕ := if P then 1 else 0

noncomputable def diff {α : Type*} (x y : α) : ℕ := bit (x ≠ y)

@[simp] theorem diff_self {α : Type*} (x : α) : diff x x = 0 := by simp [diff, bit]

theorem diff_le_one {α : Type*} (x y : α) : diff x y ≤ 1 := by
  by_cases h : x = y <;> simp [diff, bit, h]

/-- Charge a failed prerequisite at unit cost in a pointwise union bound. -/
theorem guard_bit {v c : ℕ} {P : Prop} (hv : v ≤ 1) (h : P → v ≤ c) :
    v ≤ bit (¬P) + c := by
  by_cases hp : P
  · simpa [bit, hp] using h hp
  · simp [bit, hp]; omega

theorem sum_bit (P : V → Prop) [d : DecidablePred P] :
    ∑ x, bit (P x) = (univ.filter P).card := by
  calc
    _ = ∑ x, @ite ℕ (P x) (d x) 1 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : P x <;> simp [bit, h]
    _ = _ := sum_boole P univ

theorem ham_as_sum (p q : Equiv.Perm V) : ham p q = ∑ x, diff (p x) (q x) :=
  (sum_bit (fun x => p x ≠ q x)).symm

theorem ham_flip (p q : Equiv.Perm V) : ham p q = ham q p :=
  hammingDist_comm (β := fun _ : V => V) p q

theorem ham_triangle (p q r : Equiv.Perm V) : ham p r ≤ ham p q + ham q r :=
  hammingDist_triangle (β := fun _ : V => V) p q r

@[simp] theorem ham_mul_left (c p q : Equiv.Perm V) : ham (c * p) (c * q) = ham p q := by
  simp [ham, Equiv.Perm.mul_apply]

@[simp] theorem ham_mul_right (p q c : Equiv.Perm V) : ham (p * c) (q * c) = ham p q := by
  simp only [ham_as_sum, Equiv.Perm.mul_apply]
  exact Equiv.sum_comp c (fun x => diff (p x) (q x))

/-- Relabel both indices of an array by permutations. -/
theorem sum₂_perm (p q : Equiv.Perm V) (a : V → V → ℕ) :
    ∑ i, ∑ j, a (p i) (q j) = ∑ i, ∑ j, a i j := by
  simp only [Equiv.sum_comp q (a _)]
  exact Equiv.sum_comp p (fun i => ∑ j, a i j)

/-- Cost of the holes in a single column (the first coordinate of `present`). -/
noncomputable def missing (present : V → V → Prop) (i : V) : ℕ :=
  ∑ z, bit (¬present i z)

theorem sum_missing (present : V → V → Prop) : ∑ i, missing present i = holes present := by
  calc
    _ = ∑ p : V × V, bit (¬present p.1 p.2) := (sum_prod_type _).symm
    _ = _ := sum_bit (fun p : V × V => ¬present p.1 p.2)

/-- Choose an index with cost no greater than the mean, without fractions. -/
theorem exists_small [Nonempty V] (a : V → ℕ) : ∃ i, card V * a i ≤ ∑ j, a j := by
  obtain ⟨i, _, hi⟩ := univ.exists_min_image a univ_nonempty
  refine ⟨i, ?_⟩
  simpa using (sum_le_sum (s := univ) (f := fun _j => a i) (g := a) (hi · ·))

/-- Counting Markov bound, valid also at a zero threshold. -/
theorem threshold_bound (a : V → ℕ) (t : ℕ) :
    t * (univ.filter (fun x => t < a x)).card ≤ ∑ x, a x := by
  classical
  calc
    _ = t * ∑ x, bit (t < a x) := congrArg (t * ·) (sum_bit (fun x => t < a x)).symm
    _ = _ := mul_sum _ _ _
    _ ≤ _ := ?_
  apply sum_le_sum
  intro i _
  by_cases h : t < a i
  · simpa [bit, h] using h.le
  · simp [bit, h]

end Rigidity713.Latin
