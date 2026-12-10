import Submission.StarWindowCheeger

/-!
# Actual edge sets for trimming and splitting

All edges retain their original `Sym2 V` labels. The record at a trim is the
current induced star, not the ambient star of a helper. The three edge classes
at a split, and the two classes at a trim, are disjoint and exhaustive.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators
noncomputable section

namespace StarWindow

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Actual original edges internal to a label set. -/
def internalEdges (U : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ U

/-- Degree in the current induced planning piece, including its helpers. -/
def degreeWithin (U : Finset V) (v : V) : ℕ := (G.neighborFinset v ∩ U).card

/-- The exact star removed at a trim; no ambient helper degree is charged. -/
def trimEdges (U : Finset V) (v : V) : Finset (Sym2 V) :=
  (internalEdges G U).filter fun e => v ∈ e

/-- The actual cut edges, oriented from `S` only to count each unordered edge once. -/
def cutEdges (U S : Finset V) : Finset (Sym2 V) :=
  (G.interedges S (U \ S)).image fun e => s(e.1, e.2)

@[simp] lemma mem_internalEdges (U : Finset V) (v w : V) :
    s(v, w) ∈ internalEdges G U ↔ G.Adj v w ∧ v ∈ U ∧ w ∈ U := by
  simp [internalEdges, Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, and_assoc]

@[simp] lemma mem_trimEdges (U : Finset V) (x v w : V) :
    s(v, w) ∈ trimEdges G U x ↔ G.Adj v w ∧ v ∈ U ∧ w ∈ U ∧ (x = v ∨ x = w) := by
  simp [trimEdges, and_assoc]

@[simp] lemma mem_cutEdges (U S : Finset V) (v w : V) :
    s(v, w) ∈ cutEdges G U S ↔
      G.Adj v w ∧ ((v ∈ S ∧ w ∈ U \ S) ∨ (w ∈ S ∧ v ∈ U \ S)) := by
  classical
  simp only [cutEdges, Finset.mem_image, SimpleGraph.interedges, Rel.mem_interedges_iff,
    Prod.exists, Sym2.eq_iff]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, ha⟩, h | h⟩
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨ha, Or.inl ⟨hx, hy⟩⟩
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨ha.symm, Or.inr ⟨hx, hy⟩⟩
  · rintro ⟨ha, h | h⟩
    · exact ⟨v, w, ⟨h.1, h.2, ha⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨w, v, ⟨h.1, h.2, ha.symm⟩, Or.inr ⟨rfl, rfl⟩⟩

lemma internalEdges_mono {U W : Finset V} (h : U ⊆ W) :
    internalEdges G U ⊆ internalEdges G W := by
  intro e he
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,
    (Finset.mem_filter.mp he).2.trans h⟩

lemma internalEdges_subset (U : Finset V) : internalEdges G U ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

@[simp] lemma internalEdges_empty : internalEdges G ∅ = ∅ := by
  ext e
  induction e using Sym2.inductionOn with
  | _ v w => simp

lemma trimEdges_eq_image (U : Finset V) (v : V) (hv : v ∈ U) :
    trimEdges G U v = (G.neighborFinset v ∩ U).image (fun w => s(v, w)) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [mem_trimEdges, Finset.mem_image, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, Sym2.eq_iff]
    constructor
    · rintro ⟨ha, hx, hy, h | h⟩
      · subst x
        exact ⟨y, ⟨ha, hy⟩, Or.inl ⟨rfl, rfl⟩⟩
      · subst y
        exact ⟨x, ⟨ha.symm, hx⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨w, ⟨ha, hw⟩, h | h⟩
      · rcases h with ⟨rfl, rfl⟩
        exact ⟨ha, hv, hw, Or.inl rfl⟩
      · rcases h with ⟨rfl, rfl⟩
        exact ⟨ha.symm, hw, hv, Or.inr rfl⟩

lemma card_trimEdges (U : Finset V) (v : V) (hv : v ∈ U) :
    (trimEdges G U v).card = degreeWithin G U v := by
  rw [trimEdges_eq_image G U v hv, degreeWithin]
  apply Finset.card_image_of_injective
  intro x y h
  rcases Sym2.eq_iff.mp h with h | h
  · exact h.2
  · exact h.2.trans h.1

lemma card_cutEdges (U S : Finset V) :
    (cutEdges G U S).card = (G.interedges S (U \ S)).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy h
  have hx' := Rel.mem_interedges_iff.mp hx
  have hy' := Rel.mem_interedges_iff.mp hy
  rcases Sym2.eq_iff.mp h with h | h
  · exact Prod.ext h.1 h.2
  · exfalso
    exact (Finset.mem_sdiff.mp hy'.2.1).2 (h.1 ▸ hx'.1)

/-- The first-trim record and the untouched induced remainder partition a piece. -/
lemma internalEdges_trim (U : Finset V) (v : V) :
    internalEdges G U = trimEdges G U v ∪ internalEdges G (U.erase v) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [Finset.mem_union, mem_internalEdges, mem_trimEdges, Finset.mem_erase]
    tauto

lemma trimEdges_disjoint_remainder (U : Finset V) (v : V) :
    Disjoint (trimEdges G U v) (internalEdges G (U.erase v)) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [mem_trimEdges] at he
    simp only [mem_internalEdges, Finset.mem_erase] at hf
    rcases he.2.2.2 with h | h
    · exact hf.2.1.1 h.symm
    · exact hf.2.2.1 h.symm

/-- Splitting removes exactly the crossing edges, leaving the two induced pieces. -/
lemma internalEdges_split (U S : Finset V) (hSU : S ⊆ U) :
    internalEdges G U = cutEdges G U S ∪
      (internalEdges G S ∪ internalEdges G (U \ S)) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [Finset.mem_union, mem_internalEdges, mem_cutEdges, Finset.mem_sdiff]
    have hx := @hSU x
    have hy := @hSU y
    tauto

lemma internalEdges_disjoint {U W : Finset V} (h : Disjoint U W) :
    Disjoint (internalEdges G U) (internalEdges G W) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact (Finset.disjoint_left.mp h)
      (mem_internalEdges G U x y |>.mp he).2.1
      (mem_internalEdges G W x y |>.mp hf).2.1

lemma cutEdges_disjoint_pieces (U S : Finset V) :
    Disjoint (cutEdges G U S) (internalEdges G S ∪ internalEdges G (U \ S)) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [mem_cutEdges, Finset.mem_sdiff] at he
    simp only [Finset.mem_union, mem_internalEdges, Finset.mem_sdiff] at hf
    tauto

/-- A terminal nonempty induced piece. Expansion is a cut test, not an assumed gap. -/
structure IsCore (d a : ℝ) (U : Finset V) : Prop where
  nonempty : U.Nonempty
  min_degree : ∀ v ∈ U, d ≤ (degreeWithin G U v : ℝ)
  expansion : ∀ S ⊆ U, 2 * S.card ≤ U.card →
    a * (S.card : ℝ) ≤ (cutEdges G U S).card

end StarWindow
