import Submission.EG.Basic

/-! # The component forced by an unbalanced bag

If a proposed bag does not yield a balanced split, its complement has a connected
component containing strictly more than half of the original vertices. The proof
minimizes the size of a relatively closed set containing at least a quarter of the
vertices. No enumeration of components, or choice of a graph vertex type, is needed.
-/

namespace EG.Sparse
open Finset

/-- Edge adjacency on the ambient labels. -/
abbrev Adj (E : Ed) (x y : ℕ) : Prop := s(x,y) ∈ E

theorem adj_swap {E : Ed} {x y : ℕ} (h : Adj E x y) : Adj E y x := by
  rwa [Adj, Sym2.eq_swap (a := y)]

/-- The three sets partition *all* of `V`, including isolated vertices. Balance is
measured on the two exclusive sides, not counting the bag `Z` on either side. -/
structure Separation (V : Vs) (E : Ed) (A B Z : Vs) : Prop where
  disjointAB : Disjoint A B
  disjointAZ : Disjoint A Z
  disjointBZ : Disjoint B Z
  partition : A ∪ B ∪ Z = V
  noEdge : ∀ x ∈ A, ∀ y ∈ B, ¬ Adj E x y
  left_le : 4 * A.card ≤ 3 * V.card
  right_le : 4 * B.card ≤ 3 * V.card

/-- No edge exits `S` into `U \ S`. -/
def ClosedIn (E : Ed) (U S : Vs) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ U → Adj E a b → b ∈ S

/-- The only nonempty relatively closed subset of `C` is `C` itself. -/
def Linked (E : Ed) (C : Vs) : Prop :=
  ∀ S ⊆ C, S.Nonempty → ClosedIn E C S → C ⊆ S

/-- `C` is closed and connected relative to `U`. We use this for heavy components,
so their nonemptiness will follow from their size. -/
structure Region (E : Ed) (U C : Vs) : Prop where
  subset : C ⊆ U
  closed : ClosedIn E U C
  linked : Linked E C

private theorem separate_closed {V Z S : Vs} {E : Ed} (hz : Z ⊆ V) (hS : S ⊆ V \ Z)
    (hc : ClosedIn E (V \ Z) S) (hl : 4*S.card ≤ 3*V.card)
    (hr : 4*((V \ Z) \ S).card ≤ 3*V.card) : Separation V E S ((V \ Z) \ S) Z := by
  refine ⟨disjoint_left.mpr (fun _ hs hb => (mem_sdiff.mp hb).2 hs),
    disjoint_left.mpr (fun _ hs => (mem_sdiff.mp (hS hs)).2),
    disjoint_left.mpr (fun _ hb => (mem_sdiff.mp (mem_sdiff.mp hb).1).2), ?_, ?_, hl, hr⟩
  · ext x
    have h₁ : x ∈ S → x ∈ V ∧ x ∉ Z := fun h => mem_sdiff.mp (hS h)
    have h₂ : x ∈ Z → x ∈ V := fun h => hz h
    simp only [mem_union, mem_sdiff]; tauto
  · intro x hx y hy he
    exact (mem_sdiff.mp hy).2 (hc hx (mem_sdiff.mp hy).1 he)

/-- A failed bag has a component of size `> |V|/2` in its complement. -/
theorem heavy_of_no_separation {V Z : Vs} {E : Ed} (hz : Z ⊆ V)
    (hf : ¬ ∃ A B, Separation V E A B Z) :
    ∃ C, Region E (V \ Z) C ∧ V.card < 2*C.card := by
  classical
  let U := V \ Z
  have hUV : U.card ≤ V.card := card_le_card sdiff_subset
  have hU : 3*V.card < 4*U.card := by
    by_contra! h
    exact hf ⟨U, _, separate_closed hz Subset.rfl (fun _ _ _ hb _ => hb) h (by simp [U])⟩
  let F := U.powerset.filter fun C => ClosedIn E U C ∧ V.card ≤ 4*C.card
  have memF {C : Vs} : C ∈ F ↔ C ⊆ U ∧ ClosedIn E U C ∧ V.card ≤ 4*C.card := by
    simp [F]
  have hUF : U ∈ F := memF.mpr ⟨Subset.rfl, fun _ _ _ hb _ => hb, by omega⟩
  obtain ⟨C,hCF,hmin⟩ := F.exists_min_image card ⟨_,hUF⟩
  obtain ⟨hCU,hcl,hquarter⟩ := memF.mp hCF
  have hsum := card_sdiff_add_card_eq_card hCU
  have hbig : 3*V.card < 4*C.card := by
    by_contra! h
    exact hf ⟨C,_,separate_closed hz hCU hcl h (by change 4*(U \ C).card ≤ 3*V.card; omega)⟩
  have small (T : Vs) (ht : T ⊂ C) (hT : ClosedIn E U T) : 4*T.card < V.card := by
    by_contra! h
    have hm := hmin T (memF.mpr ⟨ht.subset.trans hCU,hT,h⟩)
    exact (Nat.not_le_of_lt (card_lt_card ht)) hm
  refine ⟨C,⟨hCU,hcl,?_⟩,by omega⟩
  intro S hSC hSn hclose
  by_contra hCS
  have hs := small S (Finset.ssubset_iff_subset_ne.mpr ⟨hSC, fun h => hCS h.symm.subset⟩)
    (fun _ ha _ hb he => hclose ha (hcl (hSC ha) hb he) he)
  have hd := small (C \ S) (sdiff_ssubset hSC hSn) (by
    intro a ha b hb he
    obtain ⟨hCa,hSa⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨hcl hCa hb he,fun hSb => hSa (hclose hSb hCa (adj_swap he))⟩)
  have hcards := card_sdiff_add_card_eq_card hSC
  omega

/-- Simple list paths to a specified endpoint fill any linked region. -/
theorem Linked.path {C : Vs} {E : Ed} (hc : Linked E C) {x y : ℕ} (hx : x ∈ C) (hy : y ∈ C) :
    ∃ l : List ℕ, (y :: l).getLast? = some x ∧ (y :: l).Nodup ∧
      (y :: l).IsChain (Adj E) ∧ ∀ a ∈ y :: l, a ∈ C := by
  classical
  let P := fun v => ∃ l : List ℕ, (v :: l).getLast? = some x ∧ (v :: l).Nodup ∧
    (v :: l).IsChain (Adj E) ∧ ∀ a ∈ v :: l, a ∈ C
  let S := C.filter P
  have hmem {v : ℕ} : v ∈ S ↔ v ∈ C ∧ P v := mem_filter
  have hstart : x ∈ S := hmem.mpr ⟨hx,[], by simp, by simp, .singleton _, by simpa using hx⟩
  suffices C ⊆ S from (hmem.mp (this hy)).2
  apply hc S (filter_subset _ _) ⟨x,hstart⟩
  intro a ha b hb he
  obtain ⟨l,hl,hd,hc',hv⟩ := (hmem.mp ha).2
  apply hmem.mpr ∘ And.intro hb
  by_cases hm : b ∈ a :: l
  · obtain ⟨u,w,hsplit⟩ := List.mem_iff_append.mp hm
    rw [hsplit] at hl hd hc' hv
    refine ⟨w,?_,hd.of_append_right,hc'.right_of_append,?_⟩
    · simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using hl
    · exact fun v h => hv v (List.mem_append_right _ h)
  · refine ⟨a :: l, ?_, List.nodup_cons.mpr ⟨hm,hd⟩, hc'.cons_cons (adj_swap he), ?_⟩
    · simpa only [List.getLast?_cons_cons] using hl
    · intro v h
      rcases List.mem_cons.mp h with rfl | h
      · exact hb
      · exact hv _ h

end EG.Sparse
