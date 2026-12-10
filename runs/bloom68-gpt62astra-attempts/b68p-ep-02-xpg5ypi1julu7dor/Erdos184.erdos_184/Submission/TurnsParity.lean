import Submission.Core

/-! Sparse parity correction by counting vertex parity patterns. -/
namespace EG.Turns
open Finset
open scoped symmDiff Classical

/-- Neighbors restricted to the given vertex set. -/
def neighbors (V : Finset ℕ) (A : Edges) (x : ℕ) := V.filter fun y => s(x,y) ∈ A

@[simp] theorem mem_neighbors {V : Finset ℕ} {A : Edges} {x y : ℕ} :
    y ∈ neighbors V A x ↔ y ∈ V ∧ s(x,y) ∈ A := mem_filter

def EvenRows (V : Finset ℕ) (A : Edges) := ∀ x ∈ V, Even (neighbors V A x).card

private theorem even_symmDiff {s t : Finset ℕ} (h : s.card % 2 = t.card % 2) :
    Even (s ∆ t).card := by
  have hd : Disjoint (s \ t) (t \ s) := by simp [disjoint_left, mem_sdiff]; tauto
  rw [Finset.symmDiff_def, card_union_of_disjoint hd, Nat.even_iff]
  have h₁ := card_sdiff_add_card_inter s t
  have h₂ := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at h₂
  omega

private theorem row_symmDiff (V : Finset ℕ) (A B : Edges) (x : ℕ) :
    neighbors V (A ∆ B) x = neighbors V A x ∆ neighbors V B x := by
  ext; simp only [mem_neighbors, mem_symmDiff]; tauto

/-- More edges than vertices force a nonempty even subset: two subsets have
identical parity patterns, and their symmetric difference is the witness. -/
private theorem even_piece {V : Finset ℕ} {F : Edges} (h : V.card < F.card) :
    ∃ D ⊆ F, D.Nonempty ∧ EvenRows V D := by
  let sig (S : Edges) := V.filter fun x => (neighbors V S x).card % 2 = 0
  have hc : V.powerset.card < F.powerset.card := by
    simpa only [card_powerset] using Nat.pow_lt_pow_right (by decide : 1 < 2) h
  obtain ⟨A, ha, B, hb, hn, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := sig) (fun S _ => mem_powerset.mpr (filter_subset ..))
  refine ⟨A ∆ B, symmDiff_subset_union.trans (union_subset (mem_powerset.mp ha)
    (mem_powerset.mp hb)), symmDiff_nonempty.mpr hn, ?_⟩
  intro x hx
  rw [row_symmDiff]
  apply even_symmDiff
  have iff : x ∈ sig A ↔ x ∈ sig B := eq ▸ Iff.rfl
  simp only [sig, mem_filter, hx, true_and] at iff
  omega

private theorem even_union {V : Finset ℕ} {A B : Edges} (hd : Disjoint A B)
    (ha : EvenRows V A) (hb : EvenRows V B) : EvenRows V (A ∪ B) := by
  intro x hx
  have eq : neighbors V (A ∪ B) x = neighbors V A x ∪ neighbors V B x := by
    ext; simp only [mem_neighbors, mem_union]; tauto
  have dj : Disjoint (neighbors V A x) (neighbors V B x) := disjoint_left.mpr fun _ h₁ h₂ =>
    disjoint_left.mp hd (mem_neighbors.mp h₁).2 (mem_neighbors.mp h₂).2
  rw [eq, card_union_of_disjoint dj]
  exact (ha x hx).add (hb x hx)

/-- Extract an even subgraph with at most `V.card` residual edges. -/
theorem parity_correction (V : Finset ℕ) (E : Edges) :
    ∃ A ⊆ E, EvenRows V A ∧ (E \ A).card ≤ V.card := by
  classical
  let U := E.powerset.filter (EvenRows V)
  have hu : ∅ ∈ U := by simp [U, EvenRows, neighbors]
  obtain ⟨A, hA, hm⟩ := U.exists_max_image card ⟨_, hu⟩
  obtain ⟨ha, he⟩ := mem_filter.mp hA
  refine ⟨A, mem_powerset.mp ha, he, ?_⟩
  by_contra! h
  obtain ⟨D, hd, hn, hD⟩ := even_piece h
  have dj : Disjoint A D := by
    exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hd hy)).2 hx
  have hh := hm (A ∪ D) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset
    (mem_powerset.mp ha) (hd.trans sdiff_subset)), even_union dj he hD⟩)
  rw [card_union_of_disjoint dj] at hh
  have := card_pos.mpr hn
  omega

end EG.Turns
