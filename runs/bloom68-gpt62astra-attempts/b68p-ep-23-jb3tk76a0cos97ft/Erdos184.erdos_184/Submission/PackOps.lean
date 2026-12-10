import Submission.Core

/-! Constructors and bookkeeping for edge-disjoint packings. -/
noncomputable section
open scoped Classical
open SimpleGraph
namespace EG
variable {V : Type*} {G : SimpleGraph V}

def Pack.empty (G : SimpleGraph V) : Pack G := ⟨∅, by simp, by simp⟩
@[simp] theorem Pack.parts_empty : (Pack.empty G).parts = ∅ := rfl
@[simp] theorem Pack.used_empty : (Pack.empty G).used = ∅ := rfl

theorem Pack.mem_used {P : Pack G} {e : Sym2 V} : e ∈ P.used ↔ ∃ s ∈ P.parts, e ∈ s :=
  Finset.mem_biUnion

theorem Pack.mem_edges {P : Pack G} {e : Sym2 V} (h : e ∈ P.used) : e ∈ G.edgeSet := by
  obtain ⟨s,hs,he⟩ := Pack.mem_used.mp h
  obtain ⟨z,c,hc,rfl⟩ | ⟨e',he',rfl⟩ := P.good s hs
  · exact c.edges_subset_edgeSet (List.mem_toFinset.mp he)
  · rwa [Finset.mem_singleton.mp he]

def Pack.single {s : ES V} (h : Good G s) : Pack G :=
  ⟨{s}, fun t ht => Finset.mem_singleton.mp ht ▸ h, by simp⟩
@[simp] theorem Pack.parts_single {s : ES V} (h : Good G s) : (Pack.single h).parts = {s} := rfl
@[simp] theorem Pack.used_single {s : ES V} (h : Good G s) : (Pack.single h).used = s := by simp [Pack.used, Pack.single]

def Pack.join (P Q : Pack G) (h : Disjoint P.used Q.used) : Pack G where
  parts := P.parts ∪ Q.parts
  good s hs := (Finset.mem_union.mp hs).elim (P.good s) (Q.good s)
  sep := by
    intro s hs t ht hst
    have cross {a b : ES V} (ha : a ∈ P.parts) (hb : b ∈ Q.parts) : Disjoint a b :=
      Finset.disjoint_left.mpr fun e hea heb => Finset.disjoint_left.mp h (Pack.mem_used.mpr ⟨_,ha,hea⟩) (Pack.mem_used.mpr ⟨_,hb,heb⟩)
    rcases Finset.mem_union.mp hs with h₁ | h₁ <;> rcases Finset.mem_union.mp ht with h₂ | h₂
    · exact P.sep h₁ h₂ hst
    · exact cross h₁ h₂
    · exact (cross h₂ h₁).symm
    · exact Q.sep h₁ h₂ hst

@[simp] theorem Pack.used_join (P Q : Pack G) (h) : (P.join Q h).used = P.used ∪ Q.used := by
  exact Finset.union_biUnion
theorem Pack.card_join (P Q : Pack G) (h) : (P.join Q h).parts.card ≤ P.parts.card + Q.parts.card :=
  Finset.card_union_le _ _

def Pack.singles (E : ES V) (h : ∀ e ∈ E, e ∈ G.edgeSet) : Pack G where
  parts := E.image (fun e => {e})
  good s hs := by obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs; exact .inr ⟨_,h _ he,rfl⟩
  sep := by
    intro s hs t ht hst
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
    change Disjoint ({e} : ES V) {f}
    simpa using (fun eq => hst (congrArg (fun a : Sym2 V => ({a} : ES V)) eq) : e ≠ f)
@[simp] theorem Pack.used_singles (E : ES V) (h : ∀ e ∈ E, e ∈ G.edgeSet) : (Pack.singles E h).used = E := by
  ext e
  simp [Pack.mem_used, Pack.singles]
theorem Pack.card_singles (E : ES V) (h : ∀ e ∈ E, e ∈ G.edgeSet) : (Pack.singles E h).parts.card ≤ E.card :=
  Finset.card_image_le
end EG
