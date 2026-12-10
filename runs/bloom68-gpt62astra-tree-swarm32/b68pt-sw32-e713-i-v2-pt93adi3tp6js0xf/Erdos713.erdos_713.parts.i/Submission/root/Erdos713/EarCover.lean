import FormalConjecturesUtil

/-! # Covering three-edge paths by the interiors of a maximal disjoint family -/
namespace Erdos713.BoolNet

open SimpleGraph Finset

/-- The interiors in order of a 3-path (simple when `x ≠ y`). -/
noncomputable def earFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V) : Finset (V × V) := by
  classical
  exact ((G.neighborFinset x) ×ˢ (G.neighborFinset y)).filter fun p =>
    p.1 ≠ y ∧ p.2 ≠ x ∧ G.Adj p.1 p.2

def EarsDisjoint {V : Type*} (p q : V × V) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠q.2

def HasManyEars {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V) (n : ℕ) : Prop :=
  ∃ F : Finset (V × V), F ⊆ earFinset G x y ∧ n ≤ F.card ∧
    (↑F : Set (V × V)).Pairwise EarsDisjoint

theorem exists_ear_cover_of_not_hasManyEars {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x y : V) (K : ℕ) (h : ¬ HasManyEars G x y (K+1)) :
    ∃ S : Finset V, S.card ≤ 2*K ∧ ∀ p ∈ earFinset G x y, p.1 ∈ S ∨ p.2 ∈ S := by
  classical
  let E := earFinset G x y
  let Fams : Finset (Finset (V × V)) := E.powerset.filter (fun F => (↑F : Set (V × V)).Pairwise EarsDisjoint)
  have hex : Fams.Nonempty := ⟨∅, by simp [Fams]⟩
  obtain ⟨F,hF,hmax⟩ := Finset.exists_max_image Fams Finset.card hex
  obtain ⟨hsub,hdis⟩ := mem_filter.mp hF
  have hsub' : F ⊆ E := mem_powerset.mp hsub
  have hcard : F.card ≤ K := by
    by_contra! hc
    exact h ⟨F, hsub', hc, hdis⟩
  let S := F.image Prod.fst ∪ F.image Prod.snd
  refine ⟨S, (card_union_le _ _).trans ?_, ?_⟩
  · exact (Nat.add_le_add card_image_le card_image_le).trans (by omega)
  · intro p hp
    by_contra! hbad
    have h₁ (q : V × V) (hq : q ∈ F) : q.1 ∈ S := mem_union_left _ (mem_image.mpr ⟨q,hq,rfl⟩)
    have h₂ (q : V × V) (hq : q ∈ F) : q.2 ∈ S := mem_union_right _ (mem_image.mpr ⟨q,hq,rfl⟩)
    have hnot : p ∉ F := fun hh => hbad.1 (h₁ p hh)
    have hfam : insert p F ∈ Fams := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hp hsub'), ?_⟩
      rw [coe_insert]
      apply hdis.insert
      intro q hq _
      have hq' : q ∈ F := hq
      constructor <;> dsimp [EarsDisjoint] <;> aesop
    have hh := hmax (insert p F) hfam
    rw [card_insert_of_notMem hnot] at hh
    omega

open scoped Classical in
theorem card_earFinset_le_of_cover {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x y : V) (S : Finset V) (hS : ∀ p ∈ earFinset G x y, p.1 ∈ S ∨ p.2 ∈ S) :
    (earFinset G x y).card ≤ S.card * (G.degree x + G.degree y) := by
  classical
  let X := G.neighborFinset x
  let Y := G.neighborFinset y
  have hsub : earFinset G x y ⊆ S ×ˢ Y ∪ X ×ˢ S := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    rcases hS p hp with h | h
    · exact mem_union_left _ (mem_product.mpr ⟨h,hy⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨hx,h⟩)
  calc
    _ ≤ (S ×ˢ Y ∪ X ×ˢ S).card := card_le_card hsub
    _ ≤ (S ×ˢ Y).card + (X ×ˢ S).card := card_union_le _ _
    _ = _ := by simp [X, Y, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

open scoped Classical in
theorem card_earFinset_le_of_not_hasManyEars {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x y : V) (K : ℕ) (h : ¬ HasManyEars G x y (K+1)) :
    (earFinset G x y).card ≤ (2*K)*(G.degree x + G.degree y) := by
  obtain ⟨S,hcard,hS⟩ := exists_ear_cover_of_not_hasManyEars G x y K h
  exact (card_earFinset_le_of_cover G x y S hS).trans (Nat.mul_le_mul_right _ hcard)

end Erdos713.BoolNet
