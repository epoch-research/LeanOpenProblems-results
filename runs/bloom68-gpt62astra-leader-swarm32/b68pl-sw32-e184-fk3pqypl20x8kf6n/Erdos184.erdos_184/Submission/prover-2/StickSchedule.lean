import Submission.PortalPair
import Submission.CyclicBins

/-! # Demands for cyclically connecting the sticks of a portal pairing -/

namespace Erdos184.PortalPair.Pairing

open Finset MatchingBins
open scoped Classical

variable {X C P V : Type*} {home : C → P} {cross : Finset (X × C)} (B : Pairing home cross)

/-- Maximum number of cyclic batches used to route the sticks. -/
abbrev nBins (d L : ℕ) := 3*d + B.sticks.card / L + 1

/-- The scheduling data before choosing the paths in the core. -/
structure Schedule (d L : ℕ) where
  bin : B.sticks → Fin (B.nBins d L)
  size_le : ∀ b, size bin b ≤ L
  occ_le : ∀ b, (occupied bin (fun i ↦ i.1.verts) b).card ≤ L * 3
  disj : ∀ i j : B.sticks, i ≠ j → bin i = bin j → Disjoint i.1.verts j.1.verts
  load : ∀ v : X ⊕ C, (univ.filter fun i : B.sticks ↦ v = .inr i.1.snd ∨
    v = .inr (next bin i).1.fst).card ≤ d

set_option maxHeartbeats 800000 in
/-- Construct the actual batch indices from the degree caps on the two parts of `cross`. -/
theorem exists_schedule {d L : ℕ} (hL : 0 < L)
    (hx : ∀ x, (cross.filter (fun e ↦ e.1 = x)).card ≤ d)
    (hc : ∀ c, (cross.filter (fun e ↦ e.2 = c)).card ≤ d) : Nonempty (B.Schedule d L) := by
  classical
  let supp : B.sticks → Finset (X ⊕ C) := fun i ↦ i.1.verts
  have hs (i : B.sticks) : (supp i).card ≤ 3 := (i.1.card_verts_of_ne (B.good i.1 i.2).1).le
  have hload (v : X ⊕ C) : (univ.filter fun i : B.sticks ↦ v ∈ supp i).card ≤ d := by
    have h : (univ.filter fun i : B.sticks ↦ v ∈ supp i).card ≤
        (B.sticks.filter fun t ↦ v ∈ t.verts).card := by
      apply card_le_card_of_injOn Subtype.val
      · intro i hi; exact mem_filter.mpr ⟨i.2, (mem_filter.mp hi).2⟩
      · exact Subtype.val_injective.injOn
    refine h.trans ?_
    cases v with
    | inl x => exact (B.mid_load x).trans (hx x)
    | inr c => exact (B.end_load c).trans (hc c)
  have hcard : Fintype.card B.sticks = B.sticks.card := Fintype.card_coe _
  have h := exists_batches (d:=d) supp hL hs (by
    intro v
    convert! hload v using 2
    congr 1)
  rw [hcard] at h
  obtain ⟨bin,hsz,hocc,hdis⟩ := h
  refine ⟨{ bin := bin, size_le := hsz, occ_le := hocc, disj := hdis, load := ?_ }⟩
  intro v
  have hsum := endpoint_load_le (d:=d) bin supp
      (fun i ↦ Sum.inr i.1.fst) (fun i ↦ Sum.inr i.1.snd)
      (fun i h ↦ (B.good i.1 i.2).1 (Sum.inr.inj h)) (fun i ↦ by simp [supp])
      (fun i ↦ by simp [supp]) (by intro w; convert! hload w using 2; congr 1) v
  let A := univ.filter fun i : B.sticks ↦ (Sum.inr i.1.snd : X ⊕ C) = v
  let T := univ.filter fun i : B.sticks ↦ (Sum.inr (next bin i).1.fst : X ⊕ C) = v
  calc _ ≤ (A ∪ T).card := card_le_card (by
          intro i hi
          rcases (mem_filter.mp hi).2 with hi | hi
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hi.symm⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hi.symm⟩))
       _ ≤ A.card + T.card := card_union_le A T
       _ ≤ d := by convert! hsum using 2 <;> congr 2 <;> ext i <;> simp [A,T]

namespace Schedule

variable {B} {d L : ℕ} (s : B.Schedule d L)

/-- Number of demands in one batch (in the form required by `route_walks`). -/
lemma batch_bound (i : B.sticks) :
    (univ.filter fun j ↦ s.bin j = s.bin i).card ≤ L := by
  classical
  have h := s.size_le (s.bin i)
  rw [size_eq] at h
  convert! h using 2
  congr 1

/-- Demand source, in the original ambient vertex type. -/
def source (vert : X ⊕ C ≃ V) (i : B.sticks) := vert (.inr i.1.snd)
/-- Demand target is the left endpoint of the cyclically following stick. -/
noncomputable def target (vert : X ⊕ C ≃ V) (i : B.sticks) := vert (.inr (next s.bin i).1.fst)

lemma source_ne_target (vert : X ⊕ C ≃ V) (i : B.sticks) : source vert i ≠ s.target vert i := by
  classical
  intro hh
  exact demand_ne s.bin (fun j ↦ j.1.verts) (fun j ↦ Sum.inr j.1.fst) (fun j ↦ Sum.inr j.1.snd)
    (fun j h ↦ (B.good j.1 j.2).1 (Sum.inr.inj h)) (fun j ↦ by simp) (fun j ↦ by simp)
    s.disj i (vert.injective hh)

lemma demand_load (vert : X ⊕ C ≃ V) (v : V) :
    (univ.filter fun i : B.sticks ↦ v = source vert i ∨ v = s.target vert i).card ≤ d := by
  classical
  apply le_trans (card_le_card ?_) (s.load (vert.symm v))
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases (mem_filter.mp hi).2 with hh | hh
  · exact Or.inl ((vert.symm_apply_eq).mpr hh)
  · exact Or.inr ((vert.symm_apply_eq).mpr hh)

/-- All item vertices in one's batch, in ambient order. -/
noncomputable def avoid (vert : X ⊕ C ≃ V) (i : B.sticks) : Finset V :=
  (occupied s.bin (fun j ↦ j.1.verts) (s.bin i)).map vert.toEmbedding

lemma avoid_card (vert : X ⊕ C ≃ V) (i : B.sticks) : (s.avoid vert i).card ≤ L*3 := by
  classical
  simpa only [avoid,card_map] using s.occ_le (s.bin i)

lemma in_avoid (vert : X ⊕ C ≃ V) (i j : B.sticks) (h : s.bin j = s.bin i)
    {v : V} (hv : vert.symm v ∈ j.1.verts) : v ∈ s.avoid vert i := by
  classical
  apply mem_map.mpr
  refine ⟨vert.symm v,?_,vert.apply_symm_apply v⟩
  rw [← h]
  exact mem_occupied s.bin (fun j ↦ j.1.verts) hv

end Schedule
end Erdos184.PortalPair.Pairing
