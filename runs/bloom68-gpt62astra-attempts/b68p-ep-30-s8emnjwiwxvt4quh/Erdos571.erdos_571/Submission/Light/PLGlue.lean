import Submission.Construction.PBase

/-! # Greedy simultaneous restoration and exact collisions when gluing pages -/
namespace PP.PL
open Finset
noncomputable section
open Classical

/-- Choose one restoration per lane. Only the interiors are counted against
successive forbidden sets; all fixed (possibly shared) anchor images may be put
in `reserved` from the outset. -/
theorem restore_lanes {I V : Type*} [Fintype I] {X : I → Type*}
    (reserved : Finset V) (r : ℕ) (used : (i : I) → X i → Finset V)
    (ok : (i : I) → X i → Prop)
    (h : ∀ i (F : Finset V), F.card ≤ reserved.card + Fintype.card I*r →
      ∃ x : X i, ok i x ∧ (used i x).card ≤ r ∧ Disjoint (used i x) F) :
    ∃ x : (i : I) → X i, (∀ i, ok i (x i) ∧ Disjoint (used i (x i)) reserved) ∧
      Pairwise (fun i j => Disjoint (used i (x i)) (used j (x j))) := by
  classical
  obtain ⟨seed,hseed⟩ := Classical.axiomOfChoice (fun i => h i ∅ (by simp))
  have stage (S : Finset I) : ∃ f : (i : I) → X i,
      (∀ i ∈ S, ok i (f i) ∧ (used i (f i)).card ≤ r ∧ Disjoint (used i (f i)) reserved) ∧
      (S : Set I).Pairwise (fun i j => Disjoint (used i (f i)) (used j (f j))) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨seed,by simp,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨f,hok,hpair⟩ := ih
      let taken := S.biUnion fun j => used j (f j)
      have hsize : taken.card ≤ Fintype.card I*r := calc
        _ ≤ ∑ j ∈ S, (used j (f j)).card := card_biUnion_le
        _ ≤ S.card*r := sum_le_card_nsmul _ _ _ (fun j hj => (hok j hj).2.1)
        _ ≤ _ := Nat.mul_le_mul_right r (card_le_univ _)
      obtain ⟨x,hx,hx',hfresh⟩ := h i (reserved ∪ taken) ((card_union_le ..).trans (Nat.add_le_add_left hsize _))
      have hf := disjoint_union_right.mp hfresh
      let g := Function.update f i x
      have hg (j) (hj : j ∈ S) : g j=f j := Function.update_of_ne (show j≠i from fun hh => hi (hh ▸ hj)) ..
      have hp (j) (hj : j ∈ S) : Disjoint (used i x) (used j (f j)) :=
        hf.2.mono_right (fun _ h => mem_biUnion.mpr ⟨j,hj,h⟩)
      refine ⟨g,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · simpa [g] using And.intro hx (And.intro hx' hf.1)
        · rw [hg j hj]; exact hok _ hj
      · intro a ha b hb hab
        by_cases ea : a=i
        · subst a
          have hbS := (mem_insert.mp hb).resolve_left hab.symm
          rw [hg b hbS]; simpa [g] using hp b hbS
        have haS := (mem_insert.mp ha).resolve_left ea
        by_cases eb : b=i
        · subst b; rw [hg a haS]; simpa [g] using (hp a haS).symm
        have hbS := (mem_insert.mp hb).resolve_left eb
        rw [hg a haS,hg b hbS]; exact hpair haS hbS hab
  obtain ⟨x,hok,hp⟩ := stage univ
  exact ⟨x,fun i => ⟨(hok i (mem_univ _)).1,(hok i (mem_univ _)).2.2⟩,fun _ _ h => hp (mem_univ _) (mem_univ _) h⟩

/-- All positions in `anchors` are already filled (old outside pieces and true
branch roots). Given one avoiding extension per request, assemble the whole
power, with the bidirectional collision specification of `Fits`, not just
pairwise edge-disjointness. -/
theorem assemble {T : Page} {V : Type} {t : ℕ} {G : SimpleGraph V} {col : V → Bool} {b : Bool}
    (anchors : Finset Pos) (val : Fin t → Pos → V)
    (rootCovered : ∀ x ∈ T.vertices, x.Root → x∈anchors)
    (fixed : ∀ i j, ∀ x ∈ anchors, ∀ y ∈ anchors, val i x = val j y ↔ x=y ∧ (i=j ∨ x.Root))
    (complete : ∀ (i : Fin t) (F : Finset V), F.card ≤ t*(anchors.card+T.vertices.card) →
      ∃ f : Pos → V, (∀ e ∈ T.edges, G.Adj (f e.1) (f e.2)) ∧
        col (f (.hub T.lo))=b ∧ Set.InjOn f T.vertices ∧
        (∀ x ∈ anchors, f x = val i x) ∧ (∀ x ∈ T.vertices, x∉anchors → f x ∉ F)) :
    Oriented T t G col b := by
  let reserved := univ.biUnion fun i => anchors.image (val i)
  have hrs : reserved.card ≤ t*anchors.card := calc
    _ ≤ ∑ i : Fin t, (anchors.image (val i)).card := card_biUnion_le
    _ ≤ _ := by simpa using sum_le_sum (s := (univ : Finset (Fin t))) (f := fun i => (anchors.image (val i)).card) (g := fun _ => anchors.card) (fun _ _ => card_image_le)
  have hv (i) (x) (hx : x∈anchors) : val i x ∈ reserved := mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hx⟩
  let used (_ : Fin t) (f : Pos → V) := (T.vertices\anchors).image f
  let ok (i : Fin t) (f : Pos → V) := (∀ e ∈ T.edges, G.Adj (f e.1) (f e.2)) ∧
      col (f (.hub T.lo))=b ∧ Set.InjOn f T.vertices ∧ (∀ x ∈ anchors, f x=val i x)
  obtain ⟨f,hok,hpair⟩ := restore_lanes reserved T.vertices.card used ok (by
    intro i F hF
    obtain ⟨f,ha,hb,hi,he,hh⟩ := complete i F (by simpa [Nat.mul_add] using hF.trans (Nat.add_le_add_right hrs _))
    refine ⟨f,⟨ha,hb,hi,he⟩,card_image_le.trans (card_le_card sdiff_subset),disjoint_left.mpr ?_⟩
    intro v h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact hh _ (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
  have eqv (i x) (hx : x∈anchors) : f i x=val i x := (hok i).1.2.2.2 x hx
  have hv' (i x) (hx : x∈anchors) : f i x ∈ reserved := eqv i x hx ▸ hv i x hx
  have hu (i x) (hx : x∈T.vertices) (hn : x∉anchors) : f i x ∈ used i (f i) := mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,hn⟩)
  refine ⟨f,⟨fun i => (hok i).1.1,?_⟩,fun i => (hok i).1.2.1⟩
  intro i j x hx y hy
  by_cases ex : x∈anchors <;> by_cases ey : y∈anchors
  · rw [eqv i x ex,eqv j y ey]; exact fixed i j x ex y ey
  · have hne : x≠y := fun h => ey (h ▸ ex)
    have hn : f i x ≠ f j y := fun h => disjoint_left.mp (hok j).2 (hu j y hy ey) (h ▸ hv' i x ex)
    simp [hne,hn]
  · have hne : x≠y := fun h => ex (h ▸ ey)
    have hn : f i x ≠ f j y := fun h => disjoint_left.mp (hok i).2 (hu i x hx ex) (h ▸ hv' j y ey)
    simp [hne,hn]
  · have hr : ¬x.Root := fun h => ex (rootCovered x hx h)
    by_cases hij : i=j
    · subst j; simpa [hr] using show f i x = f i y ↔ x=y from ⟨fun h => (hok i).1.2.2.1 hx hy h, congrArg _⟩
    · have hn : f i x ≠ f j y := fun h => disjoint_left.mp (hpair hij) (hu i x hx ex) (h ▸ hu j y hy ey)
      exact ⟨fun h => (hn h).elim,fun h => (h.2.elim hij hr).elim⟩

end
end PP.PL
