import Submission.World

/-!
# Calculus of relative dimensions

Throughout we keep the rank function explicit. Arguments can thus be reused
after conditioning on further parameters.
-/
namespace EP713
open Finset
open scoped Classical

/-- The rank function after conditioning on A. -/
noncomputable def relD {V : Type} (d : Finset V → ℝ) (A X : Finset V) : ℝ := d (X ∪ A) - d A

section
open Lean
/-- Expand finite unions and images and collect in canonical order. -/
macro "dnorm" : tactic => `(tactic| simp only [relD, Finset.image_insert,
    Finset.image_singleton, Finset.image_union, Finset.image_empty, ← Finset.singleton_union,
    Finset.union_assoc, Finset.union_comm, Finset.union_left_comm, Finset.union_idempotent,
    Finset.union_left_idem, Finset.empty_union, Finset.union_empty])

/-- Linear dimension arithmetic on specified facts, up to union AC and
idempotence. The original hypotheses are not changed. -/
macro "dcalc" "[" hs:term,* "]" : tactic => do
  let names : Array Ident ← hs.getElems.zipIdx.mapM fun (_,i) => do
    pure (mkIdent (← MonadQuotation.addMacroScope (.mkSimple s!"dh{i}")))
  let haves ← (hs.getElems.zip names).mapM fun (h,id) => `(tactic| have $id := $h)
  `(tactic| (
    $haves:tactic*
    try simp only [relD, Finset.image_insert, Finset.image_singleton, Finset.image_union,
      Finset.image_empty, ← Finset.singleton_union, Finset.union_assoc, Finset.union_comm,
      Finset.union_left_comm, Finset.union_idempotent, Finset.union_left_idem,
      Finset.empty_union, Finset.union_empty] at $names* ⊢
    all_goals linarith only [$names,*]))

/-- Finite set inclusions in dimension arguments. -/
macro "dsub" : tactic => `(tactic| (
  intro v hv
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter,
    Finset.notMem_empty] at hv ⊢
  tauto))
end

variable {V : Type} {d : Finset V → ℝ} {G : SimpleGraph V}

namespace IsDim
variable (D : IsDim d)
include D

lemma nn (A : Finset V) : 0 ≤ d A := D.empty ▸ D.mono (empty_subset A)

lemma up (A B : Finset V) : d A ≤ d (A ∪ B) := D.mono subset_union_left

lemma sub (A B : Finset V) : d (A ∪ B) ≤ d A + d B :=
  le_trans (le_add_of_nonneg_right (D.nn _)) (D.submod A B)

lemma sm (A B C : Finset V) : d (A ∪ B ∪ C) + d C ≤ d (A ∪ C) + d (B ∪ C) := by
  have h : C ⊆ (A ∪ C) ∩ (B ∪ C) := subset_inter subset_union_right subset_union_right
  have h' := (add_le_add le_rfl (D.mono h)).trans (D.submod _ _)
  dcalc [h']

lemma dr (C : Finset V) {A B : Finset V} (h : A ⊆ B) :
    d (C ∪ B) - d B ≤ d (C ∪ A) - d A := by
  have k := D.sm C B A
  rw [union_eq_left.mpr h, union_eq_left.mpr (h.trans subset_union_right)] at k
  linarith

lemma chain {A B : Finset V} (h : A ⊆ B) (C : Finset V) :
    d (B ∪ C) ≤ d B + (d (A ∪ C) - d A) := by dcalc [D.dr C h]

lemma dr1 (x : V) {A B : Finset V} (h : A ⊆ B) :
    d (insert x B) - d B ≤ d (insert x A) - d A := by dcalc [D.dr {x} h]

lemma add1 (x : V) (A : Finset V) : d (insert x A) ≤ d {x} + d A := by
  dcalc [D.sub {x} A]

lemma rel (A : Finset V) : IsDim (relD d A) where
  empty := by simp [relD]
  mono h := by
    unfold relD
    exact sub_le_sub (D.mono (union_subset_union_left h)) le_rfl
  submod U V := by
    have h := D.submod (A ∪ U) (A ∪ V)
    rw [← union_inter_distrib_left] at h
    dcalc [h]

lemma null_union {A : Finset V} (h : d A = 0) (B : Finset V) : d (B ∪ A) = d B :=
  le_antisymm (by linarith [D.sub B A]) (D.up ..)

lemma null_insert {x : V} (h : d {x} = 0) (B : Finset V) : d (insert x B) = d B := by
  dcalc [D.null_union h B]

lemma more {A B : Finset V} (h : A ⊆ B) (C : Finset V) :
    relD d B C ≤ relD d A C := D.dr _ h

lemma rel_bound (A C : Finset V) : relD d A C ≤ d C := by dcalc [D.sub C A]

set_option linter.unusedSectionVars false in
lemma rel_subset {A B : Finset V} (h : B ⊆ A) : relD d A B = 0 := by
  simp only [relD, union_eq_right.mpr h, sub_self]

lemma forced {A B C : Finset V} (h : d (C ∪ A) = d A) (h' : A ⊆ B) :
    d (C ∪ B) = d B := by dcalc [h, D.dr C h', D.up B C]

lemma forced1 {x : V} {A B : Finset V} (h : d (insert x A) = d A) (h' : A ⊆ B) :
    d (insert x B) = d B := by
  dcalc [D.forced (C:={x}) (by dcalc [h]) h']

lemma pos_not_mem {A : Finset V} {x : V} (h : 0 < relD d A {x}) : x ∉ A := by
  intro hx
  exact h.ne (D.rel_subset (singleton_subset_iff.mpr hx)).symm

lemma cond_le {X A : Finset V} {v : V} (hv : v ∈ X) :
    relD d A {v} ≤ relD d A X := (D.rel _).mono (singleton_subset_iff.mpr hv)

lemma indep_cut {A B : Finset V} (h : d (A ∪ B) = d A + d B)
    {X Y : Finset V} (hx : X ⊆ A) (hy : Y ⊆ B) : d (X ∪ Y) = d X + d Y := by
  dcalc [D.dr A hy, D.dr Y hx, D.sub X Y,h]

end IsDim

/-- Rank-space assumptions that are preserved by contracting any finite set. -/
structure Room (G : SimpleGraph V) (d : Finset V → ℝ) : Prop extends IsDim d where
  replicate : ∀ A B, ∃ f, CopyOver G d A B f
  locked : Locked G d

lemma World.room (W : World V) : Room W.G W.d := ⟨W.poly,W.replicate,W.locked⟩

end EP713
