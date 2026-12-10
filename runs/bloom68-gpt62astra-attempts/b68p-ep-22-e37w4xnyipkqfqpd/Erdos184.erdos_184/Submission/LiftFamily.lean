import Submission.LiftCycle

/-! # Indexed parts and the two-end charge against original incident edges -/
namespace EG.Lift
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V]

/-- An indexed edge partition, keeping the identity of each input part through
all lifts. The indices are exactly of the kind accepted by `EG.Router`. -/
structure Pieces (I : Finset ℕ) (F : ℕ → Edges V) (A : Edges V) : Prop where
  good : ∀ i ∈ I, Good (F i)
  disj : (I : Set ℕ).PairwiseDisjoint F
  cover : I.biUnion F = A

theorem Pieces.sub {I : Finset ℕ} {F : ℕ → Edges V} {A : Edges V} (h : Pieces I F A) {i} (hi : i ∈ I) :
    F i ⊆ A := h.cover ▸ subset_biUnion_of_mem F hi

theorem good_nonempty {A : Edges V} (h : Good A) : A.Nonempty := by
  rcases h with h | ⟨p,t,_,_,rfl⟩
  · exact card_pos.mp (by omega)
  · obtain ⟨e,he,_⟩ := ring_incident (List.mem_cons_self (a := p) (l := t)); exact ⟨e,he⟩

/-- Distinct indexed pieces really are different finsets (none is empty). -/
theorem Pieces.injective {I : Finset ℕ} {F : ℕ → Edges V} {A : Edges V} (h : Pieces I F A) :
    Set.InjOn F I := by
  intro i hi j hj he
  obtain ⟨e,hm⟩ := good_nonempty (h.good i hi)
  exact h.disj.elim hi hj fun hd => disjoint_left.mp hd hm (he ▸ hm)

theorem Pieces.parts {I : Finset ℕ} {F : ℕ → Edges V} {A : Edges V} (h : Pieces I F A) :
    Parts A I.card := by
  classical
  refine ⟨I.image F,?_,?_,by simpa [image_biUnion] using h.cover,?_⟩
  · intro P hP; obtain ⟨i,hi,rfl⟩ := mem_image.mp hP; exact h.good i hi
  · intro P hP P' hP' hne; obtain ⟨i,hi,rfl⟩ := mem_image.mp hP
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hP'; exact h.disj hi hj (fun he => hne (congrArg F he))
  · rw [card_image_of_injOn h.injective]

/-- Enumerate *the given* partition, without replacing it by some other
partition of the same graph. -/
theorem enumerate_pieces {A : Edges V} (T : Finset (Edges V)) (hg : ∀ P ∈ T, Good P)
    (hd : (T : Set (Edges V)).PairwiseDisjoint id) (hu : T.biUnion id = A) :
    ∃ (I : Finset ℕ) (F : ℕ → Edges V), I.image F = T ∧ I.card = T.card ∧ Pieces I F A := by
  classical
  let F (i : ℕ) := if h : i < T.card then (T.equivFin.symm ⟨i,h⟩).val else ∅
  have Fval {i : ℕ} (hi : i ∈ range T.card) : F i = (T.equivFin.symm ⟨i,mem_range.mp hi⟩).val :=
    dif_pos (mem_range.mp hi)
  have mem {i} (hi : i ∈ range T.card) : F i ∈ T := Fval hi ▸ (T.equivFin.symm ⟨i,mem_range.mp hi⟩).property
  have inj : Set.InjOn F (range T.card) := by
    intro i hi j hj he; rw [Fval hi,Fval hj] at he
    exact congrArg Fin.val (T.equivFin.symm.injective (Subtype.ext he))
  have him : (range T.card).image F = T := by
    ext P; constructor
    · rintro hm; obtain ⟨_,hi,rfl⟩ := mem_image.mp hm; exact mem hi
    · intro hP
      let j := T.equivFin ⟨P,hP⟩
      have hj : j.val ∈ range T.card := mem_range.mpr j.isLt
      exact mem_image.mpr ⟨_,hj,(Fval hj).trans (congrArg Subtype.val (T.equivFin.symm_apply_apply _))⟩
  refine ⟨range T.card,F,him,card_range _,⟨fun _ hi => hg _ (mem hi),
    fun i hi j hj hne => hd (mem hi) (mem hj) (fun he => hne (inj hi hj he)),?_⟩⟩
  rwa [← him,image_biUnion] at hu

theorem pieces_of_parts {A : Edges V} {k : ℝ} (h : Parts A k) :
    ∃ (I : Finset ℕ) (F : ℕ → Edges V), Pieces I F A ∧ (I.card : ℝ) ≤ k := by
  obtain ⟨T,hg,hd,hu,hc⟩ := h
  obtain ⟨I,F,_,hI,H⟩ := enumerate_pieces T hg hd hu
  exact ⟨I,F,H,by simpa only [hI] using hc⟩

/-- The budget uses original *edges*, not quotient neighbors or distinct
terminal vertices. Equal terminals in one request count twice. -/
def incident (A : Edges V) (x : V) : Edges V := A.filter (fun e => x ∈ e)

/-- Charge both ends of every request to its two **different** retained
edges. Edges attached to different requests belong to disjoint input parts. -/
theorem attachment_load {J : Finset ℕ} {G : ℕ → Edges V} {A : Edges V}
    (hd : (J : Set ℕ).PairwiseDisjoint G) (hs : ∀ i ∈ J, G i ⊆ A)
    (a b : ℕ → V) (l r : ℕ → Sym2 V)
    (cargo : ∀ i ∈ J, l i ∈ G i ∧ r i ∈ G i ∧ l i ≠ r i ∧ a i ∈ l i ∧ b i ∈ r i) (x : V) :
    (J.filter fun i => a i = x).card + (J.filter fun i => b i = x).card ≤ (incident A x).card := by
  classical
  let L := J.filter fun i => a i = x
  let R := J.filter fun i => b i = x
  have eq_idx {i j} (hi : i ∈ J) (hj : j ∈ J) {e} (he : e ∈ G i) (he' : e ∈ G j) : i = j :=
    hd.elim hi hj fun d => disjoint_left.mp d he he'
  have il : Set.InjOn l L := fun i hi j hj he => eq_idx (mem_filter.mp hi).1 (mem_filter.mp hj).1
    (cargo _ (mem_filter.mp hi).1).1 (he ▸ (cargo _ (mem_filter.mp hj).1).1)
  have ir : Set.InjOn r R := fun i hi j hj he => eq_idx (mem_filter.mp hi).1 (mem_filter.mp hj).1
    (cargo _ (mem_filter.mp hi).1).2.1 (he ▸ (cargo _ (mem_filter.mp hj).1).2.1)
  have dis : Disjoint (L.image l) (R.image r) := by
    apply disjoint_left.mpr; intro e h₁ h₂
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁; obtain ⟨j,hj,he⟩ := mem_image.mp h₂
    have hi' := (mem_filter.mp hi).1; have hj' := (mem_filter.mp hj).1
    obtain rfl := eq_idx hi' hj' (cargo _ hi').1 (he ▸ (cargo _ hj').2.1)
    exact (cargo _ hi').2.2.1 he.symm
  change L.card + R.card ≤ _
  rw [← card_image_of_injOn il, ← card_image_of_injOn ir, ← card_union_of_disjoint dis]
  apply card_le_card (union_subset ?_ ?_)
  · intro e he; obtain ⟨i,hi,rfl⟩ := mem_image.mp he; obtain ⟨hj,ha⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hs _ hj (cargo _ hj).1, ha ▸ (cargo _ hj).2.2.2.1⟩
  · intro e he; obtain ⟨i,hi,rfl⟩ := mem_image.mp he; obtain ⟨hj,hb⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hs _ hj (cargo _ hj).2.1, hb ▸ (cargo _ hj).2.2.2.2⟩

/-- Per-index provenance of retained edges. -/
structure Tracks (I : Finset ℕ) (f : V → V) (A : Edges V) (old new : ℕ → Edges V) : Prop where
  kept : ∀ i ∈ I, ∀ e ∈ A, e ∈ new i ↔ Sym2.map f e ∈ old i
  singles : ∀ i ∈ I, (old i).card = 1 → (new i).card = 1

end
end EG.Lift
