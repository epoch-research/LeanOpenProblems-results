import Submission.EG.Defs

/-! Relating counts of cuts to counts of retained unordered edges. -/
namespace EG.Sampling

/-- All unordered pairs with one endpoint in each of the two specified parts. -/
def crossPairs (A B : Finset ℕ) : Edges ℕ := (A ×ˢ B).image Sym2.mk.uncurry

/-- Across disjoint parts there is exactly one orientation of each crossing edge. -/
theorem card_inter_cross (E : Edges ℕ) {A B : Finset ℕ} (hd : Disjoint A B) :
    (E ∩ crossPairs A B).card = cut E A B := by
  classical
  let f : ℕ × ℕ → Sym2 ℕ := Sym2.mk.uncurry
  let T := (A ×ˢ B).filter fun xy => f xy ∈ E
  have him : E ∩ crossPairs A B = T.image f := by
    ext e
    simp only [crossPairs, T, f, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨he, xy, hxy, rfl⟩
      exact ⟨xy, ⟨hxy, he⟩, rfl⟩
    · rintro ⟨xy, ⟨hxy, he⟩, rfl⟩
      exact ⟨he, xy, hxy, rfl⟩
  have hinj : Set.InjOn f T := by
    intro xy hxy uv huv h
    rcases Sym2.mk_eq_mk_iff.mp h with he | he
    · exact he
    · have hx := (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1
      have hv := (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).2
      exact (Finset.disjoint_left.mp hd hx (by simpa only [he, Prod.fst_swap] using hv)).elim
  rw [him, Finset.card_image_of_injOn hinj]
  calc T.card = ∑ xy ∈ A ×ˢ B, if f xy ∈ E then (1 : ℕ) else 0 := by simp [T]
       _ = _ := by
         rw [Finset.sum_product]
         apply Finset.sum_congr rfl
         intro x _
         change (∑ y ∈ B, if s(x,y) ∈ E then (1 : ℕ) else 0) = (adjIn E x B).card
         simp [adjIn, Finset.sum_boole]

private theorem cut_swap (E : Edges ℕ) (A B : Finset ℕ) : cut E A B = cut E B A := by
  classical
  have rep (P Q : Finset ℕ) : cut E P Q =
      ∑ x ∈ P, ∑ y ∈ Q, if s(x,y) ∈ E then 1 else 0 := by
    simp [cut, adjIn, Finset.sum_boole]
  rw [rep, rep, Finset.sum_comm]
  simp_rw [Sym2.eq_swap (a := _) (b := _)]

/-- It suffices to count the cut events indexed by a nonempty *smaller* side. -/
theorem expands_of_small_side {E : Edges ℕ} {U : Finset ℕ} {g : ℝ}
    (h : ∀ A ⊆ U, A.Nonempty → A.card ≤ (U \ A).card → g * A.card ≤ (cut E A (U \ A) : ℝ)) :
    Expands E U g := by
  have h' (A : Finset ℕ) (hA : A ⊆ U) (hsmall : A.card ≤ (U \ A).card) :
      g * A.card ≤ (cut E A (U \ A) : ℝ) := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp [cut]
    · exact h A hA hne hsmall
  intro A hA
  rcases le_total A.card (U \ A).card with hs | hs
  · simpa only [min_eq_left hs] using h' A hA hs
  · have he : U \ (U \ A) = A := Finset.sdiff_sdiff_eq_self hA
    rw [min_eq_right hs, cut_swap]
    simpa only [he] using h' (U \ A) Finset.sdiff_subset (by rwa [he])

theorem card_induced_le_sq (E : Edges ℕ) (A : Finset ℕ) : (induced E A).card ≤ A.card ^ 2 :=
  calc (induced E A).card ≤ A.sym2.card := Finset.card_le_card Finset.inter_subset_right
       _ ≤ (A ×ˢ A).card := by rw [Finset.sym2_eq_image]; exact Finset.card_image_le
       _ = A.card ^ 2 := by simp [pow_two]

end EG.Sampling
