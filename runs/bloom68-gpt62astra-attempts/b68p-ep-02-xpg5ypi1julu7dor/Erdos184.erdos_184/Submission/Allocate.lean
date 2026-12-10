import Submission.Core
import Submission.AllocateMax
import Submission.AllocateWeights

/-! Allocate disjoint pairs of incoming demands to integer slots, then mark heavy vertices. -/

namespace EG

open Finset
open scoped Classical

namespace Allocation

variable {V : Finset ℕ} {E : Edges} {t : Targets V E}

private theorem pos_of_arc {x y : ℕ} (ha : (x, y) ∈ t.A) : 0 < t.d x := by
  have hy : y ∈ outN t.A x := mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨ha, rfl⟩, rfl⟩
  have hc := card_pos.mpr ⟨y, hy⟩
  have hl := t.load x (t.ori.1 x y ha).1
  omega

/-- The head map on remaining demands is injective: two different tails would give an
extension of the maximum placement, since all three proposed vertices are light. -/
private theorem leftover_bound (ho : On E V) {P : Finset Rod} {slot : Rod → ℕ}
    (F : Feasible t P slot) (hmax : ∀ Q s, Feasible t Q s → Q.card ≤ P.card)
    (R : Finset ℕ) (light : ∀ x ∈ R, incidentWeight P t.d x < 1) :
    ((t.A.filter (fun e => e.1 ∈ R ∧ e.2 ∈ R)) \ P.biUnion Rod.arcs).card ≤ V.card := by
  let L := (t.A.filter (fun e => e.1 ∈ R ∧ e.2 ∈ R)) \ P.biUnion Rod.arcs
  have parts {x y : ℕ} (h : (x, y) ∈ L) :
      ((x, y) ∈ t.A ∧ x ∈ R ∧ y ∈ R) ∧ (x, y) ∉ P.biUnion Rod.arcs :=
    ⟨mem_filter.mp (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have single {x y z : ℕ} (h₁ : (x, y) ∈ L) (h₂ : (z, y) ∈ L) : x = z := by
    by_contra hne
    obtain ⟨⟨ha, hx, hy⟩, hu⟩ := parts h₁
    obtain ⟨⟨hc, hz, _⟩, hv⟩ := parts h₂
    let p : Rod := ⟨x, y, z⟩
    have arcs : p.arcs ⊆ t.A := insert_subset ha (singleton_subset_iff.mpr hc)
    have unused : Disjoint p.arcs (P.biUnion Rod.arcs) := by
      apply disjoint_left.mpr
      intro e he
      simp only [p, Rod.arcs, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact hu
      · exact hv
    have low : ∀ a ∈ p.verts, incidentWeight P t.d a < 1 := by
      intro a h
      apply light
      simp only [p, Rod.verts, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> assumption
    have pos : 0 < p.level t.d := lt_min (pos_of_arc ha) (pos_of_arc hc)
    obtain ⟨j, hj, hsep⟩ := free_slot p pos F.bounded low
    obtain ⟨Q, s, hQ, hlt⟩ := F.extend p j ⟨arcs, hne⟩ unused hj hsep
    exact hlt.not_ge (hmax Q s hQ)
  apply card_le_card_of_injOn (s := L) Prod.snd
  · rintro ⟨x, y⟩ h
    exact (ho x y (t.ori.1 x y (parts h).1.1).2.2.1).2.1
  · rintro ⟨x, y⟩ h₁ ⟨z, w⟩ h₂ he
    change y = w at he
    subst w
    exact Prod.ext (single h₁ h₂) rfl

end Allocation

/-- Place a maximum number of disjoint pairs of demands. Only vertices are marked
at the end: all rods and all their original slot assignments are preserved. -/
theorem allocate {V : Finset ℕ} {E : Edges} (ho : On E V) (t : Targets V E) :
    Nonempty (Placed t) := by
  obtain ⟨P, slot, F, hmax⟩ := Allocation.exists_max t
  obtain ⟨R, sub, retained, light⟩ := Allocation.light_part (fun p hp => (F.valid p hp).1) F.fresh
  exact ⟨{
    R := R
    P := P
    slot := slot
    sub := sub
    large := by omega
    valid := F.valid
    fresh := F.fresh
    bounded := F.bounded
    sep := F.sep
    leftover := Allocation.leftover_bound ho F hmax R light }⟩

end EG
