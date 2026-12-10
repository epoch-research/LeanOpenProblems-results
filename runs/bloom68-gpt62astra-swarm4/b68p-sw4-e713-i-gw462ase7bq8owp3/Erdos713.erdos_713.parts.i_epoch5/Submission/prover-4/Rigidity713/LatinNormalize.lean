import Submission.Rigidity713.LatinDefect

/-! # Normalization and repair at a typical base point

Choose a column with at most the mean hole cost. Choose a base point by averaging
the *sum* of two charges: failed commutations there, and twice the order of the
square per missing cell there. The latter pays for repairing both indices in the
operation table when extending the real base-point labels to a permutation.
-/

open Finset Fintype
open scoped Classical
namespace Rigidity713.Latin

variable {V : Type*} [Fintype V]

noncomputable def commMass (u : V → Equiv.Perm V) : ℕ :=
  ∑ i, ∑ j, ham (u i * u j) (u j * u i)

noncomputable def commAt (u : V → Equiv.Perm V) (b : V) : ℕ :=
  ∑ i, ∑ j, diff ((u i * u j) b) ((u j * u i) b)

noncomputable def holeAt (present : V → V → Prop) (p : Equiv.Perm V) (b : V) : ℕ :=
  ∑ i, bit (¬present i (p b))

/-- Number of noncommuting ordered pairs for the operation `x * y := g x y`. -/
noncomputable def swapMass (g : V → Equiv.Perm V) : ℕ :=
  ∑ x, ∑ y, diff (g x y) (g y x)

theorem sum_commAt (u : V → Equiv.Perm V) : ∑ b, commAt u b = commMass u := by
  unfold commAt commMass
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [ham_as_sum]

theorem sum_holeAt (present : V → V → Prop) (p : Equiv.Perm V) :
    ∑ b, holeAt present p b = holes present := by
  unfold holeAt
  rw [sum_comm, ← sum_missing]
  apply Finset.sum_congr rfl
  intro i _
  exact Equiv.sum_comp p (fun z => bit (¬present i z))

variable {f : V → Equiv.Perm V} {present : V → V → Prop}

theorem commMass_bound (h : NearLatin f present) {k : V}
    (hk : card V * missing present k ≤ holes present) :
    commMass (normalized f k) ≤ 12 * card V * holes present := by
  let m := missing present
  have hm : (∑ i, m i) = holes present := sum_missing present
  have inner (i : V) : ∑ j, 4 * (m i + m j + m k) =
      4 * (card V * m i + holes present + card V * m k) := by
    rw [← mul_sum]
    simp only [sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, hm]
  calc
    _ ≤ ∑ i, ∑ j, 4 * (m i + m j + m k) :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => normalized_comm h k i j))
    _ = 4 * (card V * holes present + card V * holes present + card V * (card V * m k)) := by
      simp_rw [inner]
      rw [← mul_sum]
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Nat.nsmul_eq_mul, hm]
    _ ≤ _ := by
      change card V * m k ≤ _ at hk
      linarith [Nat.mul_le_mul_left (card V) hk]

/-- Joint choice of a base point for the two tests that will use the *same* point. -/
theorem exists_base [Nonempty V] {u : V → Equiv.Perm V} {p : Equiv.Perm V}
    (hu : commMass u ≤ 12 * card V * holes present) :
    ∃ b, commAt u b + 2 * card V * holeAt present p b ≤ 14 * holes present := by
  let cost b := commAt u b + 2 * card V * holeAt present p b
  obtain ⟨b, hb⟩ := exists_small cost
  refine ⟨b, Nat.le_of_mul_le_mul_left (hb.trans ?_) card_pos⟩
  unfold cost
  rw [sum_add_distrib, sum_commAt, ← mul_sum, sum_holeAt]
  linarith

/-- Extend the labels `normalized f k i b` on the set of columns in which the
base-point symbol is real. There is no condition on labels outside that set. -/
theorem repair_labels (h : NearLatin f present) (k b : V) :
    ∃ p : Equiv.Perm V, ∀ i, present i ((f k)⁻¹ b) → p i = normalized f k i b := by
  let D := {i : V // present i ((f k)⁻¹ b)}
  let source (a : D) : V := a.val
  let target (a : D) : V := normalized f k a.val b
  have ht : Function.Injective target := by
    intro i j hij
    exact Subtype.ext (h.latin _ _ _ i.property j.property hij)
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair source target Subtype.val_injective ht
  exact ⟨p, fun i hi => hp ⟨i,hi⟩⟩

theorem swapMass_repair (u : V → Equiv.Perm V) (p q : Equiv.Perm V) (b : V)
    (hp : ∀ i, present i (q b) → p i = u i b) :
    swapMass (fun x => u (p.symm x)) ≤ commAt u b + 2 * card V * holeAt present q b := by
  let g x := u (p.symm x)
  let err i := bit (¬present i (q b))
  let atb i j := diff ((u i * u j) b) ((u j * u i) b)
  have pt (i j : V) : diff (g (p i) (p j)) (g (p j) (p i)) ≤ err i + (err j + atb i j) := by
    apply guard_bit (diff_le_one _ _)
    intro hi
    apply guard_bit (diff_le_one _ _)
    intro hj
    simp only [g, Equiv.symm_apply_apply]
    rw [hp i hi, hp j hj]
    exact le_rfl
  calc
    _ = ∑ i, ∑ j, diff (g (p i) (p j)) (g (p j) (p i)) :=
      (sum₂_perm p p (fun x y => diff (g x y) (g y x))).symm
    _ ≤ _ := sum_le_sum (fun i _ => sum_le_sum (fun j _ => pt i j))
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, ← mul_sum]
      change card V * (∑ i, err i) + (card V * (∑ i, err i) + commAt u b) =
        commAt u b + 2 * card V * (∑ i, err i)
      ring

/-- Absolute estimates in the label coordinates used by `RoundData`. The
weights `m x` are exactly the hole counts of the corresponding original columns. -/
structure Stats (g : V → Equiv.Perm V) (m : V → ℕ) (H : ℕ) : Prop where
  total : ∑ x, m x = H
  sep : ∀ {x y}, x ≠ y → card V ≤ ham (g x) (g y) + m x + m y
  square : ∀ x y, ham ((g x * (g y)⁻¹)^2) 1 ≤ 2 * (m x + m y)
  comm : commMass g ≤ 12 * card V * H
  swap : swapMass g ≤ 14 * H

theorem exists_stats [Nonempty V] (h : NearLatin f present) :
    ∃ (g : V → Equiv.Perm V) (m : V → ℕ), Stats g m (holes present) := by
  obtain ⟨k, hk⟩ := exists_small (missing present)
  rw [sum_missing] at hk
  let u := normalized f k
  have hu : commMass u ≤ 12 * card V * holes present := commMass_bound h hk
  obtain ⟨b, hb⟩ := exists_base (p := (f k)⁻¹) hu
  obtain ⟨p, hp⟩ := repair_labels h k b
  refine ⟨fun x => u (p.symm x), fun x => missing present (p.symm x), ?_⟩
  constructor
  · exact (Equiv.sum_comp p.symm _).trans (sum_missing present)
  · intro x y hxy
    simpa only [u, normalized, ham_mul_right] using sep_bound h (p.symm.injective.ne hxy)
  · intro x y
    rw [square_rel]
    exact normalized_rel h k _ _
  · exact (sum₂_perm p.symm p.symm (fun i j => ham (u i * u j) (u j * u i))).le.trans hu
  · exact (swapMass_repair u p (f k)⁻¹ b hp).trans hb

end Rigidity713.Latin
