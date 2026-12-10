import Submission.CutDefs

/-!
# Test families for sampling ordered cuts

`EG.richTests` contains neighborhoods into every part and all strict superlevel
sets of the corresponding degrees on every part. The same family works for
every threshold, sample, and sampling factor. No disjointness or coverage
assumption on the family of parts is needed.
-/

namespace EG

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Ordered cuts are degree sums, including when the shores intersect. -/
theorem cut_eq_sum_degreeOn (C D : Finset V) :
    cut G C D = ∑ v ∈ C, degreeOn G D v := by
  simp only [cut, Rel.interedges, degreeOn, card_filter, sum_product]

/-- Neighborhood tests and superlevel tests. Using images automatically removes duplicates. -/
def richTests (S : Finset V) (P : Finset (Finset V)) : Finset (Finset V) :=
  ((S ×ˢ P).image fun p ↦ p.2.filter (G.Adj p.1)) ∪
    (((P ×ˢ P) ×ˢ range S.card).image fun p ↦ p.1.1.filter fun v ↦ p.2 < degreeOn G p.1.2 v)

variable {S B C D : Finset V} {P : Finset (Finset V)} {v : V} {h T K : ℕ}

theorem neighbor_mem_richTests (hv : v ∈ S) (hD : D ∈ P) :
    D.filter (G.Adj v) ∈ richTests G S P :=
  mem_union_left _ <| mem_image_of_mem _ (mk_mem_product hv hD)

theorem level_mem_richTests (hC : C ∈ P) (hD : D ∈ P) (hh : h ∈ range S.card) :
    (C.filter fun v ↦ h < degreeOn G D v) ∈ richTests G S P :=
  mem_union_right _ <| mem_image_of_mem _ (mk_mem_product (mk_mem_product hC hD) hh)

theorem richTests_subsets (hP : ∀ C ∈ P, C ⊆ S) : ∀ F ∈ richTests G S P, F ⊆ S := by
  intro F hF
  rcases mem_union.mp hF with hn | hl
  · obtain ⟨⟨v, D⟩, hp, rfl⟩ := mem_image.mp hn
    exact (filter_subset _ D).trans (hP D (mem_product.mp hp).2)
  · obtain ⟨⟨⟨C, D⟩, h⟩, hp, rfl⟩ := mem_image.mp hl
    exact (filter_subset _ C).trans (hP C (mem_product.mp (mem_product.mp hp).1).1)

/-- At most `n*p + p²*n` tests for `n` vertices and `p` parts. -/
theorem richTests_card_le (S : Finset V) (P : Finset (Finset V)) :
    (richTests G S P).card ≤ S.card * P.card + P.card ^ 2 * S.card := by
  unfold richTests
  refine (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans_eq ?_)
  simp only [card_product, card_range, sq]

theorem richTests_card_le_cubic (hP : P.card ≤ S.card) :
    (richTests G S P).card ≤ S.card ^ 2 * (S.card + 1) := by
  calc
    _ ≤ _ := richTests_card_le G S P
    _ ≤ S.card * S.card + S.card ^ 2 * S.card := by gcongr
    _ = _ := by ring

/-- Discrete layer cake, with levels `0, ..., N - 1`. -/
private lemma sum_eq_sum_layers {α : Type*} (s : Finset α) (f : α → ℕ) (N : ℕ)
    (hf : ∀ v ∈ s, f v ≤ N) :
    ∑ v ∈ s, f v = ∑ i ∈ range N, (s.filter fun v ↦ i < f v).card := by
  calc
    _ = ∑ v ∈ s, ((range N).filter fun i ↦ i < f v).card := by
      refine sum_congr rfl fun v hv ↦ ?_
      have hl : (range N).filter (fun i ↦ i < f v) = range (f v) := by
        ext i
        simp only [mem_filter, mem_range]
        exact ⟨And.right, fun hi ↦ ⟨hi.trans_le (hf v hv), hi⟩⟩
      rw [hl, card_range]
    _ = _ := by simp only [card_filter]; exact sum_comm

private lemma le_sample_add_threshold {F : Finset V}
    (hit : T ≤ F.card → F.card ≤ K * (F ∩ B).card) : F.card ≤ K * (F ∩ B).card + T := by
  by_cases ht : T ≤ F.card
  · exact (hit ht).trans (Nat.le_add_right ..)
  · omega

/-- A neighborhood test controls the second shore at each vertex. -/
theorem degreeOn_le_of_richTests
    (hit : ∀ F ∈ richTests G S P, T ≤ F.card → F.card ≤ K * (F ∩ B).card)
    (hv : v ∈ S) (hD : D ∈ P) : degreeOn G D v ≤ K * degreeOn G (D ∩ B) v + T := by
  simpa only [degreeOn, filter_inter] using
    le_sample_add_threshold (hit _ (neighbor_mem_richTests G hv hD))

/-- Summing the superlevel tests controls the first shore of an ordered cut. -/
theorem cut_left_le_of_richTests
    (hit : ∀ F ∈ richTests G S P, T ≤ F.card → F.card ≤ K * (F ∩ B).card)
    (hC : C ∈ P) (hD : D ∈ P) (hDS : D ⊆ S) :
    cut G C D ≤ K * cut G (C ∩ B) D + S.card * T := by
  have hdeg (v : V) : degreeOn G D v ≤ S.card :=
    (card_filter_le D _).trans (card_le_card hDS)
  simp only [cut_eq_sum_degreeOn]
  rw [sum_eq_sum_layers C _ S.card (fun v _ ↦ hdeg v),
    sum_eq_sum_layers (C ∩ B) _ S.card (fun v _ ↦ hdeg v)]
  calc
    _ ≤ ∑ i ∈ range S.card, (K * ((C ∩ B).filter fun v ↦ i < degreeOn G D v).card + T) := by
      refine sum_le_sum fun i hi ↦ ?_
      simpa only [filter_inter] using
        le_sample_add_threshold (hit _ (level_mem_richTests G hC hD hi))
    _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp

/-- Summing the neighborhood estimates works on any first shore contained in `S`. -/
theorem cut_right_le_of_richTests
    (hit : ∀ F ∈ richTests G S P, T ≤ F.card → F.card ≤ K * (F ∩ B).card)
    (hCS : C ⊆ S) (hD : D ∈ P) :
    cut G C D ≤ K * cut G C (D ∩ B) + C.card * T := by
  calc
    _ = ∑ v ∈ C, degreeOn G D v := cut_eq_sum_degreeOn G _ _
    _ ≤ ∑ v ∈ C, (K * degreeOn G (D ∩ B) v + T) :=
      sum_le_sum fun v hv ↦ degreeOn_le_of_richTests G hit (hCS hv) hD
    _ = _ := by rw [sum_add_distrib, ← mul_sum, cut_eq_sum_degreeOn]; simp

/-- Simultaneous two-shore bound for the given test family. The ordered cut may
have overlapping or even identical shores, and `K` can be any natural number. -/
theorem cut_le_of_richTests
    (hit : ∀ F ∈ richTests G S P, T ≤ F.card → F.card ≤ K * (F ∩ B).card)
    (hC : C ∈ P) (hD : D ∈ P) (hCS : C ⊆ S) (hDS : D ⊆ S) :
    cut G C D ≤ K ^ 2 * cut G (C ∩ B) (D ∩ B) + (K + 1) * S.card * T := by
  have hsub : C ∩ B ⊆ S := inter_subset_left.trans hCS
  have hr : cut G (C ∩ B) D ≤ K * cut G (C ∩ B) (D ∩ B) + S.card * T :=
    (cut_right_le_of_richTests G hit hsub hD).trans <|
      Nat.add_le_add_left (Nat.mul_le_mul_right T (card_le_card hsub)) _
  calc
    _ ≤ _ := cut_left_le_of_richTests G hit hC hD hDS
    _ ≤ K * (K * cut G (C ∩ B) (D ∩ B) + S.card * T) + S.card * T := by gcongr
    _ = _ := by ring

/-- A single polynomial-size family of subsets of `S` certifies all the ordered cuts
between parts. For `n = S.card` the size bound is `n²(n+1)`, and the same witness
`richTests G S P` works for all `T`. -/
theorem richSamples (S : Finset V) (P : Finset (Finset V))
    (hsub : ∀ C ∈ P, C ⊆ S) (hcard : P.card ≤ S.card) (T : ℕ) :
    ∃ ℱ : Finset (Finset V), ℱ.card ≤ S.card ^ 2 * (S.card + 1) ∧
      (∀ F ∈ ℱ, F ⊆ S) ∧ ∀ B ⊆ S, ∀ K : ℕ, 1 ≤ K →
        (∀ F ∈ ℱ, T ≤ F.card → F.card ≤ K * (F ∩ B).card) →
        ∀ C ∈ P, ∀ D ∈ P,
          cut G C D ≤ K ^ 2 * cut G (C ∩ B) (D ∩ B) + (K + 1) * S.card * T :=
  ⟨richTests G S P, richTests_card_le_cubic G hcard, richTests_subsets G hsub,
    fun _ _ _ _ hit C hC D hD ↦ cut_le_of_richTests G hit hC hD (hsub C hC) (hsub D hD)⟩

end EG
