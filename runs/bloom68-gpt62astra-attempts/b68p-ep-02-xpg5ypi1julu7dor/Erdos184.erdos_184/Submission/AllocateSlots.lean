import Submission.Core

/-! Below unit incident weight a vertex cannot block `2*h` slots in `[6*h,12*h)`. -/

namespace EG.Allocation

open Finset
open scoped Classical

/-- Total weight carried by a vertex; later removing a vertex does not undo any rod. -/
noncomputable def incidentWeight (P : Finset Rod) (d : ℕ → ℕ) (x : ℕ) : ℝ :=
  ∑ p ∈ P with x ∈ p.verts, 1 / (p.level d : ℝ)

variable {P : Finset Rod} {d : ℕ → ℕ} {slot : Rod → ℕ} {h : ℕ}

private def occupants (P : Finset Rod) (slot : Rod → ℕ) (h x : ℕ) : Finset Rod :=
  P.filter fun q => x ∈ q.verts ∧ slot q < 12 * h

private theorem few_occupants
    (bounded : ∀ q ∈ P, 6 * q.level d ≤ slot q ∧ slot q < 12 * q.level d)
    (hh : 0 < h) {x : ℕ} (hx : incidentWeight P d x < 1) :
    (occupants P slot h x).card < 2 * h := by
  let S := occupants P slot h x
  have sub : S ⊆ P.filter (fun q => x ∈ q.verts) := by
    intro q hq
    obtain ⟨hp, hv, _⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hp, hv⟩
  have hpos : (0 : ℝ) < 2 * h := by positivity
  have hsum : (S.card : ℝ) ≤ (2 * h : ℝ) * incidentWeight P d x := calc
    (S.card : ℝ) = ∑ _q ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ S, (2 * h : ℝ) * (1 / (q.level d : ℝ)) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hp, _, hj⟩ := mem_filter.mp hq
      obtain ⟨hlo, hhi⟩ := bounded q hp
      have hl : 0 < q.level d := by omega
      have hu : q.level d ≤ 2 * h := by omega
      rw [← div_eq_mul_one_div, one_le_div (by exact_mod_cast hl)]
      exact_mod_cast hu
    _ = (2 * h : ℝ) * ∑ q ∈ S, 1 / (q.level d : ℝ) := (mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hpos.le
      exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  have hl : (S.card : ℝ) < 2 * h := hsum.trans_lt (by simpa using mul_lt_mul_of_pos_left hx hpos)
  exact_mod_cast hl

/-- Find a single slot free at all three vertices of a proposed rod. -/
theorem free_slot (p : Rod) (hh : 0 < p.level d)
    (bounded : ∀ q ∈ P, 6 * q.level d ≤ slot q ∧ slot q < 12 * q.level d)
    (light : ∀ x ∈ p.verts, incidentWeight P d x < 1) :
    ∃ j, (6 * p.level d ≤ j ∧ j < 12 * p.level d) ∧
      ∀ q ∈ P, slot q = j → Disjoint p.verts q.verts := by
  let h := p.level d
  let B (x : ℕ) := (occupants P slot h x).image slot
  have few (x : ℕ) (hx : x ∈ p.verts) : (B x).card < 2 * h :=
    card_image_le.trans_lt (few_occupants bounded hh (light x hx))
  let used := B p.a ∪ B p.b ∪ B p.c
  have small : used.card < (Ico (6 * h) (12 * h)).card := by
    have ha := few p.a (by simp [Rod.verts])
    have hb := few p.b (by simp [Rod.verts])
    have hc := few p.c (by simp [Rod.verts])
    have hab := card_union_le (B p.a) (B p.b)
    have habc := card_union_le (B p.a ∪ B p.b) (B p.c)
    dsimp only [used]
    rw [Nat.card_Ico]
    omega
  obtain ⟨j, hj, hfree⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨j, mem_Ico.mp hj, ?_⟩
  intro q hq hslot
  apply disjoint_left.mpr
  intro x hx hqx
  have hblock : j ∈ B x := mem_image.mpr ⟨q,
    mem_filter.mpr ⟨hq, hqx, hslot ▸ (mem_Ico.mp hj).2⟩, hslot⟩
  apply hfree
  simp only [Rod.verts, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact mem_union_left _ (mem_union_left _ hblock)
  · exact mem_union_left _ (mem_union_right _ hblock)
  · exact mem_union_right _ hblock

end EG.Allocation
