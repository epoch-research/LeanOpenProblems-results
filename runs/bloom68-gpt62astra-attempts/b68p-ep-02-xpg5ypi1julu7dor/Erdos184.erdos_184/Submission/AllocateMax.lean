import Submission.Core

/-! Maximum partial placements. Adding a rod never changes the slots of old rods. -/

namespace EG.Allocation

open Finset
open scoped Classical

variable {V : Finset ℕ} {E : Edges} {t : Targets V E}

/-- The placement conditions that do not refer to the remaining set of vertices. -/
structure Feasible (t : Targets V E) (P : Finset Rod) (slot : Rod → ℕ) : Prop where
  valid : ∀ p ∈ P, p.arcs ⊆ t.A ∧ p.a ≠ p.c
  fresh : (P : Set Rod).PairwiseDisjoint Rod.arcs
  bounded : ∀ p ∈ P, 6 * p.level t.d ≤ slot p ∧ slot p < 12 * p.level t.d
  sep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → slot p = slot q → Disjoint p.verts q.verts

variable {P : Finset Rod} {slot : Rod → ℕ}

private theorem Feasible.card_le (F : Feasible t P slot) : P.card ≤ t.A.card := by
  have arc (p : Rod) : (p.a, p.b) ∈ p.arcs := by simp [Rod.arcs]
  apply card_le_card_of_injOn (fun p : Rod => (p.a, p.b))
  · exact fun p hp => (F.valid p hp).1 (arc p)
  · intro p hp q hq he
    change (p.a, p.b) = (q.a, q.b) at he
    exact F.fresh.elim_finset hp hq _ (arc p) (by rw [he]; exact arc q)

/-- Only the attainable *sizes* need to be maximized, not the slot functions. -/
theorem exists_max (t : Targets V E) :
    ∃ P slot, Feasible t P slot ∧ ∀ Q s, Feasible t Q s → Q.card ≤ P.card := by
  classical
  let sizes := (range (t.A.card + 1)).filter fun n => ∃ Q s, Feasible t Q s ∧ Q.card = n
  have mem {Q s} (F : Feasible t Q s) : Q.card ∈ sizes :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le F.card_le), Q, s, F, rfl⟩
  have empty : Feasible t ∅ (fun _ => 0) := ⟨by simp, by simp, by simp, by simp⟩
  obtain ⟨n, hn, hmax⟩ := exists_max_image sizes id ⟨_, mem empty⟩
  obtain ⟨P, slot, hP, rfl⟩ := (mem_filter.mp hn).2
  exact ⟨P, slot, hP, fun _ _ F => hmax _ (mem F)⟩

/-- Two unused arcs forming a rod in a free slot strictly extend a placement. -/
theorem Feasible.extend (F : Feasible t P slot) (p : Rod) (j : ℕ)
    (hv : p.arcs ⊆ t.A ∧ p.a ≠ p.c) (hd : Disjoint p.arcs (P.biUnion Rod.arcs))
    (hb : 6 * p.level t.d ≤ j ∧ j < 12 * p.level t.d)
    (hs : ∀ q ∈ P, slot q = j → Disjoint p.verts q.verts) :
    ∃ Q s, Feasible t Q s ∧ P.card < Q.card := by
  have ha : (p.a, p.b) ∈ p.arcs := by simp [Rod.arcs]
  have hnew : p ∉ P := fun hp => disjoint_left.mp hd ha (mem_biUnion.mpr ⟨p, hp, ha⟩)
  have hne {q} (hq : q ∈ P) : q ≠ p := fun h => hnew (h ▸ hq)
  let s (q : Rod) := if q = p then j else slot q
  have old {q} (hq : q ∈ P) : s q = slot q := if_neg (hne hq)
  have newslot : s p = j := if_pos rfl
  refine ⟨insert p P, s, ⟨?_, ?_, ?_, ?_⟩, by simp [card_insert_of_notMem hnew]⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hv
    · exact F.valid q hq
  · rw [coe_insert]
    exact F.fresh.insert_of_notMem hnew ((disjoint_biUnion_right ..).mp hd)
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · rwa [newslot]
    · rw [old hq]; exact F.bounded q hq
  · intro q hq r hr hqr hslot
    rcases mem_insert.mp hq with eq | hqP
    · subst q
      have hrP := (mem_insert.mp hr).resolve_left hqr.symm
      exact hs _ hrP ((old hrP).symm.trans (hslot.symm.trans newslot))
    · rcases mem_insert.mp hr with eq | hrP
      · subst r
        exact (hs _ hqP ((old hqP).symm.trans (hslot.trans newslot))).symm
      · exact F.sep _ hqP _ hrP hqr ((old hqP).symm.trans (hslot.trans (old hrP)))

end EG.Allocation
