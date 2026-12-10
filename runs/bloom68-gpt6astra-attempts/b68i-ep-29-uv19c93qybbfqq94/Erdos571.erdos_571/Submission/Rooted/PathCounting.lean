import Mathlib

/-!
# Integral incident-edge charges on a finite path

A path with `m` internal vertices has `m+1` edges.  If any vertex is selected,
its number of incident edges is at least the number of selected internal vertices
plus one.  The resulting integral charge inequality is the local ingredient for
Ψ-balancedness.  It uses neither max-flow nor a fractional balance certificate.
-/

namespace Erdos571.Rooted.PathCounting

open Finset

open Classical in
/-- Selected internal vertices, at positions `1,...,m`. -/
noncomputable def internalCount (m : ℕ) (P : ℕ → Prop) : ℕ := by
  classical
  exact ∑ i ∈ range m, if P (i + 1) then 1 else 0

open Classical in
/-- Edges with a selected endpoint, for the edges `0--1,...,m--(m+1)`. -/
noncomputable def incidentCount (m : ℕ) (P : ℕ → Prop) : ℕ := by
  classical
  exact ∑ i ∈ range (m + 1), if P i ∨ P (i + 1) then 1 else 0

open Classical in
@[simp] theorem internalCount_zero (P : ℕ → Prop) : internalCount 0 P = 0 := by
  simp [internalCount]

open Classical in
@[simp] theorem incidentCount_zero (P : ℕ → Prop) :
    incidentCount 0 P = if P 0 ∨ P 1 then 1 else 0 := by
  classical
  simp only [incidentCount, sum_range_succ, sum_range_zero, Nat.zero_add]

open Classical in
theorem internalCount_succ (m : ℕ) (P : ℕ → Prop) :
    internalCount (m + 1) P = internalCount m P + if P (m + 1) then 1 else 0 := by
  classical
  simp only [internalCount, sum_range_succ]

open Classical in
theorem incidentCount_succ (m : ℕ) (P : ℕ → Prop) :
    incidentCount (m + 1) P = incidentCount m P + if P (m + 1) ∨ P (m + 2) then 1 else 0 := by
  classical
  simp only [incidentCount, sum_range_succ, Nat.add_assoc]

open Classical in
theorem internalCount_le (m : ℕ) (P : ℕ → Prop) : internalCount m P ≤ m := by
  classical
  calc
    internalCount m P ≤ ∑ _i ∈ range m, 1 := by
      apply sum_le_sum
      intro i _
      split_ifs <;> omega
    _ = m := by simp

open Classical in
/-- If a selected vertex occurs on the path, the incident-edge count exceeds the
selected-internal-vertex count by at least one. -/
theorem counts (m : ℕ) (P : ℕ → Prop) :
    internalCount m P ≤ incidentCount m P ∧
      ((∃ j, j ≤ m + 1 ∧ P j) → internalCount m P + 1 ≤ incidentCount m P) := by
  classical
  induction m with
  | zero =>
    constructor
    · simp
    · rintro ⟨j, hj, hP⟩
      have he : P 0 ∨ P 1 := by
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl <;> tauto
      simp [he]
  | succ m ih =>
    rw [internalCount_succ, incidentCount_succ]
    by_cases h : P (m + 1)
    · have hs := ih.2 ⟨m + 1, le_rfl, h⟩
      simp only [h, true_or, if_true]
      constructor <;> omega
    · by_cases h' : P (m + 2)
      · simp only [h, h', false_or, if_false, if_true, Nat.add_zero]
        constructor <;> omega
      · simp only [h, h', or_self, if_false, Nat.add_zero]
        refine ⟨ih.1, ?_⟩
        rintro ⟨j, hj, hP⟩
        have hj' : j ≤ m + 1 := by
          by_contra hh
          have : j = m + 2 := by omega
          subst j
          exact h' hP
        exact ih.2 ⟨j, hj', hP⟩

open Classical in
theorem internalCount_eq_zero (m : ℕ) (P : ℕ → Prop)
    (h : ¬ ∃ j, j ≤ m + 1 ∧ P j) : internalCount m P = 0 := by
  classical
  apply sum_eq_zero
  intro i hi
  have hP : ¬ P (i + 1) := by
    intro hP
    exact h ⟨i + 1, by have := mem_range.mp hi; omega, hP⟩
  simp [hP]

open Classical in
/-- The positive-block charge: `D p - B k ≥ a`, with
`D = a + m b`, `B = a + (m+1)b`.  Natural-number form avoids subtraction. -/
theorem positive_charge (a b m : ℕ) (P : ℕ → Prop)
    (h : ∃ j, j ≤ m + 1 ∧ P j) :
    (a + (m + 1) * b) * internalCount m P + a ≤ (a + m * b) * incidentCount m P := by
  have hk := Nat.mul_le_mul_left b (internalCount_le m P)
  have hp := Nat.mul_le_mul_left (a + m * b) ((counts m P).2 h)
  nlinarith

open Classical in
/-- The endpoint charge used in the rooted balance proof.  In real-number
notation this is `p - rho' k ≥ (a/D) * 1_{endpoint selected}`. -/
theorem charge (a b m : ℕ) (P : ℕ → Prop) :
    (a + (m + 1) * b) * internalCount m P +
      a * (if P 0 ∨ P (m + 1) then 1 else 0) ≤
        (a + m * b) * incidentCount m P := by
  classical
  by_cases h : ∃ j, j ≤ m + 1 ∧ P j
  · have hc := positive_charge a b m P h
    split_ifs <;> simp_all only [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    omega
  · have hk := internalCount_eq_zero m P h
    have he : ¬ (P 0 ∨ P (m + 1)) := by
      rintro (hP | hP)
      · exact h ⟨0, by omega, hP⟩
      · exact h ⟨m + 1, le_rfl, hP⟩
    simp [hk, he]

/-! ## Fin-indexed interface -/

open Classical in
/-- Extend a predicate on the path's vertices by false outside the path. -/
noncomputable def extend (m : ℕ) (P : Fin (m + 2) → Prop) (j : ℕ) : Prop :=
  if h : j < m + 2 then P ⟨j, h⟩ else False

open Classical in
@[simp] theorem extend_fin (m : ℕ) (P : Fin (m + 2) → Prop) (j : Fin (m + 2)) :
    extend m P j.val ↔ P j := by simp [extend, j.isLt]

open Classical in
/-- Internal positions in the `Fin`-indexed path. -/
def internalPos (m : ℕ) (i : Fin m) : Fin (m + 2) := ⟨i.val + 1, by omega⟩

open Classical in
noncomputable def selectedInternals (m : ℕ) (P : Fin (m + 2) → Prop) : Finset (Fin m) := by
  classical
  exact univ.filter (fun i => P (internalPos m i))

open Classical in
noncomputable def incidentSteps (m : ℕ) (P : Fin (m + 2) → Prop) : Finset (Fin (m + 1)) := by
  classical
  exact univ.filter (fun i => P i.castSucc ∨ P i.succ)

open Classical in
theorem internalCount_extend (m : ℕ) (P : Fin (m + 2) → Prop) :
    internalCount m (extend m P) = (selectedInternals m P).card := by
  classical
  rw [internalCount, ← Fin.sum_univ_eq_sum_range]
  rw [selectedInternals, card_filter]
  apply sum_congr rfl
  intro i _
  simp only [extend, internalPos, show i.val + 1 < m + 2 by omega, dif_pos]
  rfl

open Classical in
theorem incidentCount_extend (m : ℕ) (P : Fin (m + 2) → Prop) :
    incidentCount m (extend m P) = (incidentSteps m P).card := by
  classical
  rw [incidentCount, ← Fin.sum_univ_eq_sum_range]
  rw [incidentSteps, card_filter]
  apply sum_congr rfl
  intro i _
  simp only [extend, show i.val < m + 2 by omega, show i.val + 1 < m + 2 by omega, dif_pos]
  rfl

open Classical in
/-- The local path lemma in the form directly usable with finite graph vertices. -/
theorem fin_charge (a b m : ℕ) (P : Fin (m + 2) → Prop) :
    (a + (m + 1) * b) * (selectedInternals m P).card +
      a * (if P 0 ∨ P (Fin.last (m + 1)) then 1 else 0) ≤
        (a + m * b) * (incidentSteps m P).card := by
  classical
  have h₀ := extend_fin m P (0 : Fin (m + 2))
  have h₁ := extend_fin m P (Fin.last (m + 1))
  simp only [Fin.val_zero] at h₀
  simp only [Fin.val_last] at h₁
  simpa only [internalCount_extend, incidentCount_extend, h₀, h₁] using charge a b m (extend m P)

end Erdos571.Rooted.PathCounting
