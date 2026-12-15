import Submission.RankTwo.MixedComponents

/-!
# Odd maximum-degree lower examples

For `d=2t+1`, take `K_(2t+1)` and an odd near-regular graph on `2t+3`
vertices.  The latter is a complete graph with a covering family of `t+2`
edges removed: `t+1` disjoint pairs and one extra edge.  We explicitly
check the deletion count, the degree and matching constraints, and the
resulting lower bound; no sharp upper bound is assumed.
-/

namespace Erdos20RankTwoAll

open Finset Set Erdos20FiniteLemma

/-- An odd vertex set of size `2t+3`: `t+1` pairs and one extra point. -/
abbrev OddVertices (t : ℕ) := (Fin 2 × Fin (t + 1)) ⊕ Unit

def deletedPair (t : ℕ) (i : Fin (t + 1)) : Finset (OddVertices t) :=
  {Sum.inl (0, i), Sum.inl (1, i)}

def deletedExtra (t : ℕ) : Finset (OddVertices t) :=
  {Sum.inr (), Sum.inl (0, 0)}

def deletedEdges (t : ℕ) : Finset (Finset (OddVertices t)) :=
  insert (deletedExtra t) (Finset.univ.image (deletedPair t))

def nearClique (t : ℕ) : Finset (Finset (OddVertices t)) :=
  allPairs (OddVertices t) \ deletedEdges t

/-- The two components, of orders `2t+1` and `2t+3`. -/
def oddDegreeFamily (t : ℕ) : Finset (Finset (Fin (2 * t + 1) ⊕ OddVertices t)) :=
  mixedFamily (allPairs (Fin (2 * t + 1))) (nearClique t)

theorem deletedPair_card (t : ℕ) (i : Fin (t + 1)) : (deletedPair t i).card = 2 := by
  simp [deletedPair]

theorem deletedExtra_card (t : ℕ) : (deletedExtra t).card = 2 := by
  simp [deletedExtra]

theorem deletedPair_injective (t : ℕ) : Function.Injective (deletedPair t) := by
  intro i j h
  have hi : Sum.inl (0, i) ∈ deletedPair t i := by simp [deletedPair]
  rw [h] at hi
  simp [deletedPair] at hi
  exact hi

theorem deletedExtra_not_pair (t : ℕ) (i : Fin (t + 1)) :
    deletedExtra t ≠ deletedPair t i := by
  intro h
  have hi : Sum.inr () ∈ deletedExtra t := by simp [deletedExtra]
  rw [h] at hi
  simp [deletedPair] at hi

theorem deletedEdges_card (t : ℕ) : (deletedEdges t).card = t + 2 := by
  have hnot : deletedExtra t ∉ (Finset.univ.image (deletedPair t)) := by
    intro h
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
    exact deletedExtra_not_pair t i heq.symm
  rw [deletedEdges, Finset.card_insert_of_notMem hnot,
    Finset.card_image_iff.mpr (deletedPair_injective t).injOn]
  simp

theorem deletedEdges_uniform (t : ℕ) : ∀ A ∈ deletedEdges t, A.card = 2 := by
  intro A hA
  rcases Finset.mem_insert.mp hA with rfl | hA
  · exact deletedExtra_card t
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
    exact deletedPair_card t i

theorem deletedEdges_subset_allPairs (t : ℕ) : deletedEdges t ⊆ allPairs (OddVertices t) := by
  intro A hA
  apply Finset.mem_powersetCard.mpr
  exact ⟨Finset.subset_univ _, deletedEdges_uniform t A hA⟩

/-- Every vertex is incident to one of the explicitly deleted edges. -/
theorem deletedEdges_cover (t : ℕ) (x : OddVertices t) :
    ∃ A ∈ deletedEdges t, x ∈ A := by
  cases x with
  | inl z =>
    rcases z with ⟨b, i⟩
    refine ⟨deletedPair t i, Finset.mem_insert_of_mem ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · fin_cases b <;> simp [deletedPair]
  | inr z =>
    cases z
    exact ⟨deletedExtra t, Finset.mem_insert_self _ _, by simp [deletedExtra]⟩

theorem nearClique_uniform (t : ℕ) : ∀ A ∈ nearClique t, A.card = 2 := by
  intro A hA
  exact allPairs_uniform _ A (Finset.mem_sdiff.mp hA).1

theorem OddVertices_card (t : ℕ) : Fintype.card (OddVertices t) = 2 * t + 3 := by
  simp [OddVertices, Fintype.card_sum, Fintype.card_prod]
  omega

/-- The number of remaining edges plus the number deleted is the complete
    graph's edge count. -/
theorem nearClique_card_add (t : ℕ) :
    (nearClique t).card + (t + 2) = Nat.choose (2 * t + 3) 2 := by
  have h := Finset.card_sdiff_add_card_eq_card (deletedEdges_subset_allPairs t)
  rw [← show nearClique t = allPairs (OddVertices t) \ deletedEdges t from rfl,
    deletedEdges_card, allPairs_card, OddVertices_card] at h
  exact h

theorem oddDegreeFamily_uniform (t : ℕ) : ∀ A ∈ oddDegreeFamily t, A.card = 2 :=
  mixedFamily_uniform _ _ (allPairs_uniform _) (nearClique_uniform t)

theorem choose_odd_two (t : ℕ) : Nat.choose (2 * t + 1) 2 = t * (2 * t + 1) := by
  rw [Nat.choose_two_right]
  have hs : 2 * t + 1 - 1 = 2 * t := by omega
  rw [hs, show (2 * t + 1) * (2 * t) = (t * (2 * t + 1)) * 2 by ring,
    Nat.mul_div_cancel _ (by decide)]

/-- This graph has `d²+floor(d/2)` edges for odd `d=2t+1`. -/
theorem oddDegreeFamily_card (t : ℕ) :
    (oddDegreeFamily t).card = (2 * t + 1)^2 + t := by
  have h := mixedFamily_card (allPairs (Fin (2 * t + 1))) (nearClique t) (allPairs_uniform _)
  have hn := nearClique_card_add t
  rw [allPairs_card, Fintype.card_fin] at h
  have hc1 := choose_odd_two t
  have hc2 : Nat.choose (2 * t + 3) 2 = (t + 1) * (2 * t + 3) := by
    have he : 2 * t + 3 = 2 * (t + 1) + 1 := by omega
    rw [he, choose_odd_two]
  change (oddDegreeFamily t).card = _
  dsimp [oddDegreeFamily] at *
  rw [hc1] at h
  rw [hc2] at hn
  nlinarith


/-- If a further 2-edge through `x` could be added inside `U`, then the
    existing degree of `x` is at most `|U|-2`. -/
theorem finite_star_le_cover_minus_two {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (U : Finset α) (x : α)
    (hF : ∀ A ∈ F, A.card = 2) (hxU : x ∈ U)
    (hcover : ∀ A ∈ F, x ∈ A → A ⊆ U)
    (E : Finset α) (hEcard : E.card = 2) (hxE : x ∈ E)
    (hEU : E ⊆ U) (hEnot : E ∉ F) :
    (F.filter (fun A => x ∈ A)).card + 2 ≤ U.card := by
  classical
  let Fplus := insert E F
  have hplusF : ∀ A ∈ Fplus, A.card = 2 := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact hEcard
    · exact hF A hA
  have hplusCover : ∀ A ∈ Fplus, x ∈ A → A ⊆ U := by
    intro A hA hxA
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact hEU
    · exact hcover A hA hxA
  have hplus := finite_star_le_cover_pred Fplus U x hplusF hxU hplusCover
  have hsub : insert E (F.filter (fun A => x ∈ A)) ⊆ Fplus.filter (fun A => x ∈ A) := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hxE⟩
    · obtain ⟨hAF, hxA⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hAF, hxA⟩
  have hEnotStar : E ∉ F.filter (fun A => x ∈ A) := fun h => hEnot (Finset.mem_filter.mp h).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hEnotStar] at hc
  omega

/-- The disjoint union has maximum degree at most `2t+1`.  For the larger
    component, the explicitly deleted incident edge supplies the one-unit
    saving beyond the complete-graph degree bound. -/
theorem oddDegreeFamily_degree_le (t : ℕ) (x : Fin (2 * t + 1) ⊕ OddVertices t) :
    ((oddDegreeFamily t).filter (fun A => x ∈ A)).card ≤ 2 * t + 1 := by
  classical
  let L := allPairs (Fin (2 * t + 1))
  let R := nearClique t
  let F := mixedFamily L R
  have hF : ∀ A ∈ F, A.card = 2 := oddDegreeFamily_uniform t
  change (F.filter (fun A => x ∈ A)).card ≤ 2 * t + 1
  cases x with
  | inl x =>
    have hx : Sum.inl x ∈ leftVertices (Fin (2 * t + 1)) (OddVertices t) :=
      Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    have hcover : ∀ A ∈ F, Sum.inl x ∈ A →
        A ⊆ leftVertices (Fin (2 * t + 1)) (OddVertices t) := by
      intro A hA hxA
      exact mixed_through_left L R hA x hxA
    have h := finite_star_le_cover_pred F _ (Sum.inl x) hF hx hcover
    rw [leftVertices_card, Fintype.card_fin] at h
    omega
  | inr x =>
    obtain ⟨D, hDdel, hxD⟩ := deletedEdges_cover t x
    let E : Finset (Fin (2 * t + 1) ⊕ OddVertices t) := D.image Sum.inr
    have hEcard : E.card = 2 := by
      dsimp [E]
      rw [Finset.card_image_iff.mpr Sum.inr_injective.injOn]
      exact deletedEdges_uniform t D hDdel
    have hxE : Sum.inr x ∈ E := Finset.mem_image.mpr ⟨x, hxD, rfl⟩
    have hEU : E ⊆ rightVertices (Fin (2 * t + 1)) (OddVertices t) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
    have hEnot : E ∉ F := by
      intro hE
      rcases Finset.mem_union.mp hE with hl | hr
      · have hh := liftLeft_subset hl hxE
        obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hh
        exact Sum.inl_ne_inr heq
      · obtain ⟨D', hD', heq⟩ := Finset.mem_image.mp hr
        have hDD : D' = D := Finset.image_injective Sum.inr_injective heq
        have hn : D' ∉ deletedEdges t := (Finset.mem_sdiff.mp hD').2
        exact hn (hDD.symm ▸ hDdel)
    have hx : Sum.inr x ∈ rightVertices (Fin (2 * t + 1)) (OddVertices t) :=
      Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    have hcover : ∀ A ∈ F, Sum.inr x ∈ A →
        A ⊆ rightVertices (Fin (2 * t + 1)) (OddVertices t) := by
      intro A hA hxA
      exact mixed_through_right L R hA x hxA
    have h := finite_star_le_cover_minus_two F _ (Sum.inr x) hF hx hcover
      E hEcard hxE hEU hEnot
    rw [rightVertices_card, OddVertices_card] at h
    omega

/-- Odd component orders force a matching of at most `t+(t+1)=2t+1`
    edges, independently of the precise near-regular adjacencies. -/
theorem oddDegreeFamily_matching_le (t : ℕ)
    (P : Finset (Finset (Fin (2 * t + 1) ⊕ OddVertices t)))
    (hPF : P ⊆ oddDegreeFamily t) (hdisj : DisjointPacking P) : P.card ≤ 2 * t + 1 := by
  have h := mixedFamily_matching_le (allPairs (Fin (2 * t + 1))) (nearClique t)
    (allPairs_uniform _) (nearClique_uniform t) P hPF hdisj
  rw [Fintype.card_fin, OddVertices_card] at h
  omega

/-- The verified odd-degree construction is free of `(2t+2)`-sunflowers. -/
theorem oddDegreeFamily_sunflower_free (t : ℕ) :
    ¬ ∃ S ⊆ oddDegreeFamily t, S.card = 2 * t + 2 ∧ FinSunflower S := by
  apply finite_free_of_degree_and_matching (2 * t + 2) (by omega)
    (oddDegreeFamily t) (oddDegreeFamily_uniform t)
  · intro x
    have h := oddDegreeFamily_degree_le t x
    simpa using h
  · intro P hP hdisj
    have h := oddDegreeFamily_matching_le t P hP hdisj
    simpa using h

/-- For odd `d=2t+1`, the verified construction proves the lower bound
    `f 2 (d+1) ≥ d²+t+1`. -/
theorem f_two_even_ge_near_clique (t : ℕ) :
    (2 * t + 1)^2 + t + 1 ≤ Erdos20.f 2 (2 * t + 2) := by
  have h := finite_counterexample_gives_f_lower (2 * t + 2) (by omega)
    (oddDegreeFamily t) (oddDegreeFamily_uniform t) (oddDegreeFamily_sunflower_free t)
  simpa only [oddDegreeFamily_card] using h

/-- Arithmetic verification of the proposed Chvátal–Hanson expression in
    the odd-degree case, without asserting the corresponding graph theorem. -/
theorem chvatalHansonExpr_odd (t : ℕ) :
    chvatalHansonExpr (2 * t + 1) = (2 * t + 1)^2 + t := by
  have h1 : (2 * t + 1) / 2 = t := by omega
  have h2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  have h3 : (2 * t + 1) / (t + 1) = 1 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  simp only [chvatalHansonExpr, h1, h2, h3, Nat.mul_one]

/-- For odd degree, the near-regular example attains the proposed formula
    as an edge count; no universal extremal upper bound is used. -/
theorem f_two_even_ge_chvatal_expression (t : ℕ) :
    chvatalHansonExpr (2 * t + 1) + 1 ≤ Erdos20.f 2 (2 * t + 2) := by
  rw [chvatalHansonExpr_odd]
  exact f_two_even_ge_near_clique t

end Erdos20RankTwoAll
