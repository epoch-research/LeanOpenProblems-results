import Submission.Proof.CleanupAuxiliary

/-! Ordinary positive masks and enumeration-independent occurrences.
Only ones are required. Every row and column label is an actual available
vertex, including isolated labels. Disjointness of the two supports is kept
separate and explicit in `Eligible`.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset Fintype Cleanup
namespace MaskCleanup
universe u v w
noncomputable section
open scoped Classical

/-- An ordinary positive mask has at least one one, and every one has two
available endpoints. Zero entries impose no condition at all. -/
def Positive {k : ℕ} (M : LabeledMask k) : Prop :=
  M.2.2.Nonempty ∧ ∀ p ∈ M.2.2, p.1 ∈ M.1 ∧ p.2 ∈ M.2.1

/-- A positive occurrence on arbitrary row/column subsets. The two injections
are quantified, not frozen enumerations. Global distinctness across the two
shores follows when the supports are disjoint. -/
def Occurs {α : Type u} (J : SimpleGraph α) {k : ℕ} (M : LabeledMask k)
    (A B : Finset α) : Prop :=
  ∃ (row : M.1 ↪ A) (col : M.2.1 ↪ B),
    ∀ a b, (a.val,b.val) ∈ M.2.2 → J.Adj (row a).val (col b).val

/-- Ordinary, orientation-preserving containment between two labeled masks. -/
structure MaskEmbedding {k K : ℕ} (M : LabeledMask k) (T : LabeledMask K) where
  row : M.1 ↪ T.1
  col : M.2.1 ↪ T.2.1
  ones : ∀ a b, (a.val,b.val) ∈ M.2.2 → ((row a).val,(col b).val) ∈ T.2.2

lemma occurs_mono {α : Type u} {J G : SimpleGraph α} {k : ℕ}
    {M : LabeledMask k} {A B : Finset α} (hG : G ≤ J) (h : Occurs G M A B) :
    Occurs J M A B := by
  obtain ⟨r,c,h⟩ := h
  exact ⟨r,c,fun a b hab => hG (h a b hab)⟩

lemma occurs_has_edge {α : Type u} {J : SimpleGraph α} {k : ℕ}
    {M : LabeledMask k} {A B : Finset α} (hM : Positive M) (h : Occurs J M A B) :
    ∃ x ∈ A, ∃ y ∈ B, J.Adj x y := by
  obtain ⟨p,hp⟩ := hM.1
  obtain ⟨r,c,h⟩ := h
  let a : M.1 := ⟨p.1,(hM.2 p hp).1⟩
  let b : M.2.1 := ⟨p.2,(hM.2 p hp).2⟩
  exact ⟨(r a).val,(r a).property,(c b).val,(c b).property,h a b hp⟩

lemma no_occurs_of_empty_block {α : Type u} {J : SimpleGraph α} {k : ℕ}
    {M : LabeledMask k} {A B : Finset α} (hM : Positive M)
    (h : ∀ x ∈ A, ∀ y ∈ B, ¬ J.Adj x y) : ¬ Occurs J M A B := by
  intro ho
  obtain ⟨x,hx,y,hy,hxy⟩ := occurs_has_edge hM ho
  exact h x hx y hy hxy

/-- Eligibility is ordered: `i` is the mask-row support and `j` the
mask-column support. Both orientations may be tested; no transpose is implicit. -/
def Eligible {α : Type u} {ι : Type v} (S : ι → Finset α) (i j : ι) : Prop :=
  i ≠ j ∧ Disjoint (S i) (S j)

/-- All offending ordered pairs, not a preselected small list. -/
def badPairs {α : Type u} {ι : Type v} [Fintype ι]
    (J : SimpleGraph α) {k : ℕ} (M : LabeledMask k) (S : ι → Finset α) : Finset (ι × ι) :=
  univ.filter (fun p => Eligible S p.1 p.2 ∧ Occurs J M (S p.1) (S p.2))

@[simp] lemma mem_badPairs {α : Type u} {ι : Type v} [Fintype ι]
    (J : SimpleGraph α) {k : ℕ} (M : LabeledMask k) (S : ι → Finset α) (i j : ι) :
    (i,j) ∈ badPairs J M S ↔ Eligible S i j ∧ Occurs J M (S i) (S j) := by
  simp [badPairs]

/-- Every arbitrary occurrence is captured under EVERY consistently injective
support enumeration; this does not assume its labels were chosen in advance. -/
def occurrenceEmbedding {α : Type u} {ι : Type v} (J : SimpleGraph α)
    {S : ι → Finset α} {k K : ℕ} (L : SupportLabels S K) (M : LabeledMask k)
    (i j : ι) (h : Occurs J M (S i) (S j)) : MaskEmbedding M (actualMask J L i j) := by
  let r := Classical.choose h
  let c := Classical.choose (Classical.choose_spec h)
  have hedge := Classical.choose_spec (Classical.choose_spec h)
  exact {
    row := {
      toFun := fun a => ⟨L i (r a), mem_image.mpr ⟨r a, mem_univ _, rfl⟩⟩
      inj' := fun a b hab => r.injective ((L i).injective (congrArg Subtype.val hab)) }
    col := {
      toFun := fun b => ⟨L j (c b), mem_image.mpr ⟨c b, mem_univ _, rfl⟩⟩
      inj' := fun a b hab => c.injective ((L j).injective (congrArg Subtype.val hab)) }
    ones := fun a b hab => mem_filter.mpr ⟨mem_univ _, r a, c b, rfl, rfl, hedge a b hab⟩ }

/-- Relabel every product fiber by the same ordinary mask embedding. -/
def productVertexMap {β : Type u} (side : β → Bool) {k K : ℕ}
    {M : LabeledMask k} {T : LabeledMask K} (e : MaskEmbedding M T)
    (x : ProductVertex side M) : ProductVertex side T := by
  by_cases hs : side x.val.1 = true
  · exact ⟨(x.val.1,(e.row ⟨x.val.2, by simpa [hs] using x.property⟩).val), by
      simpa [hs] using (e.row ⟨x.val.2, by simpa [hs] using x.property⟩).property⟩
  · exact ⟨(x.val.1,(e.col ⟨x.val.2, by simpa [hs] using x.property⟩).val), by
      simpa [hs] using (e.col ⟨x.val.2, by simpa [hs] using x.property⟩).property⟩

@[simp] lemma productVertexMap_base {β : Type u} (side : β → Bool) {k K : ℕ}
    {M : LabeledMask k} {T : LabeledMask K} (e : MaskEmbedding M T)
    (x : ProductVertex side M) : (productVertexMap side e x).val.1 = x.val.1 := by
  simp only [productVertexMap]; split <;> rfl

lemma productVertexMap_injective {β : Type u} (side : β → Bool) {k K : ℕ}
    {M : LabeledMask k} {T : LabeledMask K} (e : MaskEmbedding M T) :
    Function.Injective (productVertexMap side e) := by
  rintro ⟨⟨b,a⟩,ha⟩ ⟨⟨c,d⟩,hd⟩ he
  have hbase := congrArg (fun x : ProductVertex side T => x.val.1) he
  simp only [productVertexMap_base] at hbase
  change b = c at hbase
  subst c
  apply Subtype.ext
  change (b,a) = (b,d)
  refine Prod.ext rfl ?_
  have hl := congrArg (fun x : ProductVertex side T => x.val.2) he
  by_cases hs : side b = true
  · simp only [productVertexMap, hs, ↓reduceDIte] at hl
    exact congrArg Subtype.val (e.row.injective (Subtype.ext hl))
  · simp only [productVertexMap, hs, ↓reduceDIte] at hl
    exact congrArg Subtype.val (e.col.injective (Subtype.ext hl))

/-- Ordinary GLOBAL product injection, including every available isolated label.
Only positive ones are mapped; absent entries are never completed. -/
def maskEmbeddingCopy {β : Type u} (Q : SimpleGraph β) (side : β → Bool)
    {k K : ℕ} {M : LabeledMask k} {T : LabeledMask K} (e : MaskEmbedding M T) :
    (maskProduct Q side M).Copy (maskProduct Q side T) where
  toHom := {
    toFun := productVertexMap side e
    map_rel' := by
      intro x y h
      refine ⟨by simpa only [productVertexMap_base] using h.1, ?_⟩
      rcases h.2 with h | h
      · refine Or.inl ⟨by simpa using h.1, by simpa using h.2.1, ?_⟩
        simpa only [productVertexMap, h.1, h.2.1, Bool.false_eq_true, ↓reduceDIte] using
          e.ones ⟨x.val.2, by simpa [h.1] using x.property⟩
            ⟨y.val.2, by simpa [h.2.1] using y.property⟩ h.2.2
      · refine Or.inr ⟨by simpa using h.1, by simpa using h.2.1, ?_⟩
        simpa only [productVertexMap, h.1, h.2.1, Bool.false_eq_true, ↓reduceDIte] using
          e.ones ⟨y.val.2, by simpa [h.2.1] using y.property⟩
            ⟨x.val.2, by simpa [h.1] using x.property⟩ h.2.2 }
  injective' := productVertexMap_injective side e

end
end MaskCleanup
