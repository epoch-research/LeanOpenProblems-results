import Submission.Bipartite
import Submission.Grouping

/-!
# Pilot scopes for the cube

It is enough to label the cube by small groups in such a way that few groups
are represented among the neighbours of any vertex. Extra pilot keys to pad
out the scopes are chosen from the vertices in the same star.
-/

noncomputable section
namespace Erdos181
open Finset Function Law
variable {n d B : ℕ}

@[simp] lemma star_twice (v : Vertex n) (i : Fin n) : star (star v i) i = v := by
  ext j
  by_cases h : j = i <;> simp [star_apply, h]

/-- Closed star of a cube vertex. -/
def around (v : Vertex n) := insert v (univ.map (star v))

lemma card_around (v : Vertex n) : #(around v) ≤ n+1 :=
  (card_insert_le _ _).trans_eq (by simp)

lemma around_symm {u v : Vertex n} (h : v ∈ around u) : u ∈ around v := by
  rcases mem_insert.mp h with rfl | h
  · exact mem_insert_self _ _
  obtain ⟨i, -, rfl⟩ := mem_map.mp h
  exact mem_insert_of_mem (mem_map.mpr ⟨i,mem_univ _,star_twice _ _⟩)

/-- Closed ball of radius two. -/
def touch (v : Vertex n) := (around v).biUnion around

lemma card_touch (v : Vertex n) : #(touch v) ≤ (n+1)^2 := by
  rw [sq]
  exact (card_biUnion_le_card_mul _ _ (n+1) (fun w _ ↦ card_around w)).trans
    (Nat.mul_le_mul_right _ (card_around v))

lemma touch_symm {u v : Vertex n} (h : v ∈ touch u) : u ∈ touch v := by
  obtain ⟨w,hw,hv⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨w,around_symm hv,around_symm hw⟩

/-- Group labels with both an occupancy and a star bound. -/
structure Labels (n d B : ℕ) where
  tag : Vertex n → Vertex n
  fibers : ∀ v, #{u | tag u = v} ≤ B
  width : ∀ v, #(univ.image (tag ∘ star v)) ≤ d

namespace Labels
variable (l : Labels n d B)

lemma scope_exists (hd : d ≤ n) (v : Vertex n) :
    ∃ e : Fin d ↪ Vertex n, (∀ i, ∃ j, e j = l.tag (star v i)) ∧
      ∀ j, ∃ w ∈ around v, e j = w ∨ e j = l.tag w := by
  let s := univ.image (l.tag ∘ star v)
  let t := s ∪ univ.map (star v)
  have ht : d ≤ #t := hd.trans <| by
    have hh : univ.map (star v) ⊆ t := subset_union_right
    simpa only [card_map, card_univ, Fintype.card_fin] using card_le_card hh
  obtain ⟨u, hs, hu, he⟩ := exists_subsuperset_card_eq (show s ⊆ t from subset_union_left)
    (l.width v) ht
  let f := (equivFinOfCardEq he).symm
  refine ⟨f.toEmbedding.trans (Function.Embedding.subtype _), ?_, ?_⟩
  · intro i
    have h : l.tag (star v i) ∈ u := hs (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    obtain ⟨j,hj⟩ := f.surjective ⟨_,h⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  · intro j
    rcases mem_union.mp (hu (f j).property) with h | h
    · obtain ⟨i, hi, heq⟩ := mem_image.mp h
      exact ⟨star v i, mem_insert_of_mem (mem_map.mpr ⟨i,hi,rfl⟩), .inr heq.symm⟩
    · obtain ⟨i,hi,heq⟩ := mem_map.mp h
      exact ⟨star v i, mem_insert_of_mem (mem_map.mpr ⟨i,hi,rfl⟩), .inl heq.symm⟩

def padded (hd : d ≤ n) : Grouping (Vertex n) (Vertex n) n d where
  key := l.tag
  nbr := star
  keys v := (scope_exists l hd v).choose
  touches := by
    intro v i
    simpa using (scope_exists l hd (star v i)).choose_spec.1 i

lemma footprint_near (hd : d ≤ n) {v i : Vertex n} (hi : i ∈ (l.padded hd).footprint v) :
    ∃ w ∈ touch v, i = w ∨ i = l.tag w := by
  obtain ⟨u,hu,hi⟩ := mem_biUnion.mp hi
  rcases mem_insert.mp hi with rfl|hi
  · exact ⟨u,mem_biUnion.mpr ⟨u,hu,mem_insert_self _ _⟩,.inr rfl⟩
  · obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    obtain ⟨w,hw,h⟩ := (scope_exists l hd u).choose_spec.2 j
    exact ⟨w,mem_biUnion.mpr ⟨u,hu,hw⟩,h⟩

lemma footprint_small (hd : d ≤ n) (v : Vertex n) :
    #((l.padded hd).footprint v) ≤ 2 * (n+1)^2 := by
  let s := touch v
  have hs : (l.padded hd).footprint v ⊆ s ∪ s.image l.tag := by
    intro i hi
    obtain ⟨w,hw,rfl|rfl⟩ := l.footprint_near hd hi
    · exact mem_union_left _ hw
    · exact mem_union_right _ (mem_image.mpr ⟨w,hw,rfl⟩)
  rw [two_mul]
  exact (card_le_card hs).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add (card_touch v) (card_image_le.trans (card_touch v))

/-- Bound the number of sites with overlapping data. -/
lemma overlap_bound (hd : d ≤ n) (v : Vertex n) :
    #((l.padded hd).overlap v) ≤ 2 * (n+1)^4 * (B+1) := by
  let s (i : Vertex n) : Finset (Vertex n) := insert i (univ.filter fun w ↦ l.tag w = i)
  let g := l.padded hd
  have hs (i : Vertex n) : #(s i) ≤ B+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (l.fibers i) _)
  have ht : g.overlap v ⊆ (g.footprint v).biUnion (fun i ↦ (s i).biUnion touch) := by
    intro u hu
    obtain ⟨i,hi,hi'⟩ := (mem_filter.mp hu).2
    obtain ⟨w,hw,he⟩ := l.footprint_near hd hi'
    have hm : w ∈ s i := by
      rcases he with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨w,hm,touch_symm hw⟩⟩
  have hq (i : Vertex n) : #((s i).biUnion touch) ≤ (B+1) * (n+1)^2 :=
    (card_biUnion_le_card_mul _ _ _ (fun u _ ↦ card_touch u)).trans
      (Nat.mul_le_mul_right _ (hs i))
  calc
    _ ≤ _ := card_le_card ht
    _ ≤ #(g.footprint v) * ((B+1) * (n+1)^2) :=
      card_biUnion_le_card_mul _ _ _ (fun i _ ↦ hq i)
    _ ≤ 2 * (n+1)^2 * ((B+1) * (n+1)^2) := Nat.mul_le_mul_right _ (l.footprint_small hd v)
    _ = _ := by ring

end Labels
end Erdos181
