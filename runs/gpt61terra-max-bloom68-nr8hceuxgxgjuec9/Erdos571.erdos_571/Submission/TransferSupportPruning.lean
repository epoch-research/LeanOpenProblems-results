import Submission.EdgeConflict

/-!
# Finite pruning of overlapping witness interiors

A selected shadow edge may carry a finite set of *physical* internal
vertices.  This file gives a quantitative globally-disjoint subfamily from
uniform bounds on those vertex loads.  It assumes no colors, graph conflicts,
regularity, or extremal theorem.  The indexed form is useful for witnesses in
fixed positional roles; different roles need not be physically disjoint for
the bound to hold, since the individual position bounds are summed.
-/

open Finset
open scoped Classical

namespace E571TransferSupportPruning

/-- Bounded-size supports and bounded physical vertex loads admit a globally
pairwise-disjoint subfamily.  This is the finite pruning step for a fixed
shadow; the relation is equality of physical vertices, not a conflict model. -/
theorem exists_disjoint_support_subfamily {A V : Type*} [DecidableEq A] [DecidableEq V]
    (F : Finset A) (support : A → Finset V) (r P : ℕ)
    (hsize : ∀ a ∈ F, (support a).card ≤ r)
    (hload : ∀ z, (F.filter fun a => z ∈ support a).card ≤ P) :
    ∃ S : Finset A, S ⊆ F ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (support a) (support b)) ∧
      F.card ≤ S.card * (1 + r * P) := by
  classical
  let R : A → A → Prop := fun a b => ¬Disjoint (support a) (support b)
  have hs : Std.Symm R := by
    constructor
    intro a b h hdisj
    exact h hdisj.symm
  have hl : ∀ a ∈ F, (F.filter (R a)).card ≤ r * P := by
    intro a ha
    let fibers (z : V) := F.filter fun b => z ∈ support b
    have hsub : F.filter (R a) ⊆ (support a).biUnion fibers := by
      intro b hb
      obtain ⟨hbF, hab⟩ := Finset.mem_filter.mp hb
      obtain ⟨z, hza, hzb⟩ := Finset.not_disjoint_iff.mp hab
      exact Finset.mem_biUnion.mpr ⟨z, hza, Finset.mem_filter.mpr ⟨hbF, hzb⟩⟩
    calc
      (F.filter (R a)).card ≤ ((support a).biUnion fibers).card := Finset.card_le_card hsub
      _ ≤ (support a).card * P :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun z _ => hload z)
      _ ≤ r * P := Nat.mul_le_mul_right P (hsize a ha)
  obtain ⟨S, hsub, hgood, hcard⟩ :=
    E571EdgeConflict.exists_large_independent_subset F R (r*P) hs (by
      intro a ha
      convert hl a ha using 1
      congr 1
      ext b
      simp only [Finset.mem_filter])
  refine ⟨S, hsub, ?_, ?_⟩
  · intro a ha b hb hab
    exact Classical.not_not.mp (hgood a ha b hb hab)
  · simpa only [Nat.add_comm] using hcard

/-- A bounded-load family has an element whose support avoids a prescribed
finite forbidden set, provided its size exceeds `|C| * P`. -/
theorem exists_support_avoiding {A V : Type*} [DecidableEq A] [DecidableEq V]
    (F : Finset A) (support : A → Finset V) (C : Finset V) (P : ℕ)
    (hload : ∀ z, (F.filter fun a => z ∈ support a).card ≤ P)
    (hlarge : C.card * P < F.card) :
    ∃ a ∈ F, Disjoint (support a) C := by
  classical
  by_contra h
  have hsub : F ⊆ C.biUnion (fun z => F.filter fun a => z ∈ support a) := by
    intro a ha
    have hn : ¬Disjoint (support a) C := fun hd => h ⟨a, ha, hd⟩
    obtain ⟨z, hz, hzC⟩ := Finset.not_disjoint_iff.mp hn
    exact Finset.mem_biUnion.mpr ⟨z, hzC, Finset.mem_filter.mpr ⟨ha, hz⟩⟩
  have hb : F.card ≤ C.card * P :=
    (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le_card_mul _ _ _ (fun z _ => hload z))
  omega

/-- If each indexed position has load at most `B i`, the load of a physical
vertex across all positions is at most the sum of those bounds.  Repeated
positions and overlaps between roles are allowed. -/
theorem position_load_sum {A V I : Type*} [DecidableEq A] [DecidableEq V]
    [Fintype I] [DecidableEq I] (F : Finset A) (pos : A → I → V) (B : I → ℕ)
    (hpos : ∀ z i, (F.filter fun a => pos a i = z).card ≤ B i) (z : V) :
    (F.filter fun a => z ∈ Finset.univ.image (pos a)).card ≤ ∑ i, B i := by
  classical
  let fibers (i : I) := F.filter fun a => pos a i = z
  have hsub : (F.filter fun a => z ∈ Finset.univ.image (pos a)) ⊆
      Finset.univ.biUnion fibers := by
    intro a ha
    obtain ⟨haF, hm⟩ := Finset.mem_filter.mp ha
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨haF, hi⟩⟩
  calc
    _ ≤ (Finset.univ.biUnion fibers).card := Finset.card_le_card hsub
    _ ≤ ∑ i, (fibers i).card := Finset.card_biUnion_le
    _ ≤ ∑ i, B i := Finset.sum_le_sum (fun i _ => hpos z i)

/-- Fixed-role shadow pruning: retain a positive, explicit fraction of the
candidate edges with globally disjoint selected physical interior vertices.
The candidate type can be a type of shadow edges, with exactly one selected
witness per edge; the theorem does not assume that setup. -/
theorem exists_disjoint_indexed_subfamily {A V I : Type*} [DecidableEq A]
    [DecidableEq V] [Fintype I] [DecidableEq I] (F : Finset A)
    (pos : A → I → V) (B : I → ℕ)
    (hpos : ∀ z i, (F.filter fun a => pos a i = z).card ≤ B i) :
    ∃ S : Finset A, S ⊆ F ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        Disjoint (Finset.univ.image (pos a)) (Finset.univ.image (pos b))) ∧
      F.card ≤ S.card * (1 + Fintype.card I * ∑ i, B i) := by
  apply exists_disjoint_support_subfamily F (fun a => Finset.univ.image (pos a))
    (Fintype.card I) (∑ i, B i)
  · intro a _
    exact Finset.card_image_le.trans (by simp)
  · exact position_load_sum F pos B hpos

end E571TransferSupportPruning
