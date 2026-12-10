import Submission.EG.Interface

/-! Assign the two reserved spokes at a vertex to individual occurrences of path
ends. Counting these same tagged occurrences at their destinations gives the
router's load bound, including both ends of a demand with coincident arrivals. -/

namespace EG.Peeling
open Finset Selector

/-- The two summands count the two ends separately, even at the same vertex. -/
private theorem load_tags (I : Finset ℕ) (z : ℕ ⊕ ℕ → ℕ) (v : ℕ) :
    Load I (fun i => z (.inl i)) (fun i => z (.inr i)) v =
      ((I.disjSum I).filter fun t => z t = v).card := by
  have he : ((I.disjSum I).filter fun t => z t = v) =
      (I.filter fun i => z (.inl i) = v).disjSum (I.filter fun i => z (.inr i) = v) := by
    ext (i | i) <;> simp
  rw [he, card_disjSum]; rfl

/-- Extend an injection between finite sets to a function on the ambient labels. -/
private theorem assign_fibre {α : Type*} (F : Finset α) (L : Vs) (h : F.card ≤ L.card) :
    ∃ f : α → ℕ, (∀ t ∈ F, f t ∈ L) ∧ Set.InjOn f F := by
  classical
  obtain ⟨e⟩ : Nonempty (F ↪ L) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  let f (t : α) := if ht : t ∈ F then (e ⟨t,ht⟩).val else 0
  refine ⟨f,fun t ht => ?_,fun t ht u hu he => ?_⟩
  · simpa only [f, dif_pos ht] using (e ⟨t,ht⟩).property
  · change t ∈ F at ht
    change u ∈ F at hu
    simp only [f, dif_pos ht, dif_pos hu] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))

/-- One different reserved unordered edge per tagged end. The reversed order
in `Load I b a` is the direction in which the closing paths will be read. -/
theorem assign_spokes {V H : Vs} {P L : ℕ → Vs} {r : ℕ}
    (h : IsSelection (V \ H) H P (fun _ => 2) r L)
    {I : Finset ℕ} {x y : ℕ → ℕ} (hxy : ∀ i ∈ I, x i ∈ V \ H ∧ y i ∈ V \ H)
    (hload : ∀ v, Load I x y v ≤ 2) :
    ∃ a b : ℕ → ℕ, (∀ i ∈ I, a i ∈ H ∧ b i ∈ H) ∧ (∀ v, Load I b a v ≤ r) ∧
      (∀ i ∈ I, ({s(x i,a i), s(y i,b i)} : Ed) ⊆ selectedEdges (V \ H) L) ∧
      (I : Set ℕ).PairwiseDisjoint (fun i => ({s(x i,a i), s(y i,b i)} : Ed)) := by
  classical
  let T := I.disjSum I
  let src := Sum.elim x y
  have hs {t : ℕ ⊕ ℕ} (ht : t ∈ T) : src t ∈ V \ H := by
    cases t with
    | inl i => exact (hxy i (inl_mem_disjSum.mp ht)).1
    | inr i => exact (hxy i (inr_mem_disjSum.mp ht)).2
  let F (v : ℕ) := T.filter fun t => src t = v
  have hsize (v : ℕ) : (F v).card ≤ (L v).card := by
    by_cases hv : v ∈ V \ H
    · rw [h.card_eq v hv]
      exact (load_tags I src v).ge.trans (hload v)
    · have hzero : F v = ∅ := filter_eq_empty_iff.mpr fun t ht he => hv (he ▸ hs ht)
      simp [hzero]
  choose f hmem hinj using fun v => assign_fibre (F v) (L v) (hsize v)
  let dst (t) := f (src t) t
  have arrives {t} (ht : t ∈ T) : dst t ∈ L (src t) := hmem _ _ (mem_filter.mpr ⟨ht,rfl⟩)
  have palette {t} (ht : t ∈ T) : dst t ∈ H := (mem_inter.mp (h.allowed _ (arrives ht))).2
  have unique {t u} (ht : t ∈ T) (hu : u ∈ T) (he : src t = src u) (hd : dst t = dst u) :
      t = u := by
    apply hinj (src t) (mem_filter.mpr ⟨ht,rfl⟩) (mem_filter.mpr ⟨hu,he.symm⟩)
    simpa only [dst, ← he] using hd
  let edge (t) := s(src t, dst t)
  have einj : Set.InjOn edge T := by
    intro t ht u hu he
    rcases Sym2.eq_iff.mp he with ⟨ho,hd⟩ | ⟨ho,_⟩
    · exact unique ht hu ho hd
    · exact ((mem_sdiff.mp (hs ht)).2 (ho ▸ palette hu)).elim
  have spoke {t} (ht : t ∈ T) : edge t ∈ selectedEdges (V \ H) L :=
    mk_mem_selectedEdges.mpr (.inl ⟨hs ht,arrives ht⟩)
  have left {i} (hi : i ∈ I) : Sum.inl i ∈ T := inl_mem_disjSum.mpr hi
  have right {i} (hi : i ∈ I) : Sum.inr i ∈ T := inr_mem_disjSum.mpr hi
  refine ⟨fun i => dst (.inl i),fun i => dst (.inr i),
    fun i hi => ⟨palette (left hi),palette (right hi)⟩,?_,?_,?_⟩
  · intro v
    have hc : (T.filter fun t => dst t = v).card ≤ incoming (V \ H) L v := by
      apply card_le_card_of_injOn src
      · intro t ht
        obtain ⟨ht,hd⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨hs ht,hd ▸ arrives ht⟩
      · intro t ht u hu he
        obtain ⟨ht,hd⟩ := mem_filter.mp ht
        obtain ⟨hu,hd'⟩ := mem_filter.mp hu
        exact unique ht hu he (hd.trans hd'.symm)
    have hh := (load_tags I dst v).le.trans (hc.trans (h.incoming_le v))
    simpa only [Load, Nat.add_comm] using hh
  · intro i hi
    exact insert_subset_iff.mpr ⟨spoke (left hi),singleton_subset_iff.mpr (spoke (right hi))⟩
  · intro i hi j hj hij
    have idx {t u} (ht : t ∈ T) (hu : u ∈ T) (he : edge t = edge u) :
        Sum.elim id id t = Sum.elim id id u := congrArg (Sum.elim id id) (einj ht hu he)
    apply disjoint_left.mpr
    intro e hei hej
    change e ∈ ({edge (.inl i),edge (.inr i)} : Ed) at hei
    change e ∈ ({edge (.inl j),edge (.inr j)} : Ed) at hej
    simp only [mem_insert, mem_singleton] at hei hej
    rcases hei with rfl | rfl <;> rcases hej with he | he
    · exact hij (idx (left hi) (left hj) he)
    · exact hij (idx (left hi) (right hj) he)
    · exact hij (idx (right hi) (left hj) he)
    · exact hij (idx (right hi) (right hj) he)

end EG.Peeling
