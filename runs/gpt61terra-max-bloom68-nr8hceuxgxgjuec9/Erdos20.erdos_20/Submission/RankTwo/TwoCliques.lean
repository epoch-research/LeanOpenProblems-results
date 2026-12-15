import Submission.RankTwo.FiniteCounterexample

/-!
# Two odd cliques give sharp-looking lower examples

For even `d = 2t`, the disjoint union of two copies of `K_(2t+1)` has
`d(d+1)` edges, maximum degree `d`, and matching number `d`.  We verify
all these claims and hence obtain a lower bound for `f 2 (d+1)`.
We do not assume or use the sharp Chvátal–Hanson upper bound.
-/

namespace Erdos20RankTwoAll

open Finset Set Erdos20FiniteLemma
open scoped BigOperators

/-- The vertices on one side. -/
def cliqueSide (m : ℕ) (i : Fin 2) : Finset (Fin 2 × Fin m) :=
  Finset.univ.image (fun v : Fin m => (i, v))

/-- Put a set of vertices in the chosen component. -/
def cliqueLift {m : ℕ} (i : Fin 2) (A : Finset (Fin m)) : Finset (Fin 2 × Fin m) :=
  A.image (fun v => (i, v))

/-- All edges of one of the two disjoint complete graphs. -/
def cliqueEdges (m : ℕ) (i : Fin 2) : Finset (Finset (Fin 2 × Fin m)) :=
  ((Finset.univ : Finset (Fin m)).powersetCard 2).image (cliqueLift i)

/-- The union of two vertex-disjoint complete graphs. -/
def twoCliques (m : ℕ) : Finset (Finset (Fin 2 × Fin m)) :=
  cliqueEdges m 0 ∪ cliqueEdges m 1

theorem cliqueSide_card (m : ℕ) (i : Fin 2) : (cliqueSide m i).card = m := by
  have hinj : Function.Injective (fun v : Fin m => (i, v)) := by
    intro a b h
    exact (Prod.mk.inj h).2
  simp [cliqueSide, Finset.card_image_iff.mpr hinj.injOn]

theorem cliqueLift_injective {m : ℕ} (i : Fin 2) : Function.Injective (@cliqueLift m i) := by
  have hinj : Function.Injective (fun v : Fin m => (i, v)) := by
    intro a b h
    exact (Prod.mk.inj h).2
  exact Finset.image_injective hinj

theorem cliqueEdges_card (m : ℕ) (i : Fin 2) : (cliqueEdges m i).card = Nat.choose m 2 := by
  unfold cliqueEdges
  rw [Finset.card_image_iff.mpr (cliqueLift_injective i).injOn, Finset.card_powersetCard]
  simp

/-- Every edge in one component has two vertices, both in that component. -/
theorem cliqueEdges_properties {m : ℕ} {i : Fin 2}
    {A : Finset (Fin 2 × Fin m)} (hA : A ∈ cliqueEdges m i) :
    A.card = 2 ∧ ∀ z ∈ A, z.1 = i := by
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
  have hBc : B.card = 2 := (Finset.mem_powersetCard.mp hB).2
  have hinj : Function.Injective (fun v : Fin m => (i, v)) := by
    intro a b h
    exact (Prod.mk.inj h).2
  constructor
  · rw [cliqueLift, Finset.card_image_iff.mpr hinj.injOn, hBc]
  · intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    rfl

theorem cliqueEdges_disjoint (m : ℕ) : Disjoint (cliqueEdges m 0) (cliqueEdges m 1) := by
  apply Finset.disjoint_left.mpr
  intro A hA0 hA1
  have h0 := cliqueEdges_properties hA0
  have h1 := cliqueEdges_properties hA1
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have h : (0 : Fin 2) = 1 := (h0.2 z hz).symm.trans (h1.2 z hz)
  norm_num at h

theorem twoCliques_card (m : ℕ) : (twoCliques m).card = 2 * Nat.choose m 2 := by
  rw [twoCliques, Finset.card_union_of_disjoint (cliqueEdges_disjoint m),
    cliqueEdges_card, cliqueEdges_card]
  omega

theorem twoCliques_odd_card (t : ℕ) :
    (twoCliques (2 * t + 1)).card = (2 * t) * (2 * t + 1) := by
  rw [twoCliques_card, Nat.choose_two_right]
  have hs : 2 * t + 1 - 1 = 2 * t := by omega
  rw [hs, show (2 * t + 1) * (2 * t) = (t * (2 * t + 1)) * 2 by ring,
    Nat.mul_div_cancel _ (by decide)]
  ring

theorem twoCliques_uniform (m : ℕ) :
    ∀ A ∈ twoCliques m, A.card = 2 := by
  intro A hA
  rcases Finset.mem_union.mp hA with hA | hA
  · exact (cliqueEdges_properties hA).1
  · exact (cliqueEdges_properties hA).1

/-- Any edge containing a vertex lies entirely in that vertex's component. -/
theorem twoCliques_same_side {m : ℕ} {A : Finset (Fin 2 × Fin m)}
    (hA : A ∈ twoCliques m) {x : Fin 2 × Fin m} (hxA : x ∈ A) :
    ∀ z ∈ A, z.1 = x.1 := by
  rcases Finset.mem_union.mp hA with hA | hA
  · have h := (cliqueEdges_properties hA).2
    intro z hz
    exact (h z hz).trans (h x hxA).symm
  · have h := (cliqueEdges_properties hA).2
    intro z hz
    exact (h z hz).trans (h x hxA).symm

theorem cliqueSide_mem {m : ℕ} (i : Fin 2) (z : Fin 2 × Fin m) :
    z ∈ cliqueSide m i ↔ z.1 = i := by
  constructor
  · intro hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    rfl
  · intro hz
    refine Finset.mem_image.mpr ⟨z.2, Finset.mem_univ _, ?_⟩
    exact Prod.ext hz.symm rfl


/-- If all 2-edges through `x` are contained in `U`, their number is at
    most `|U|-1`, via the injective map deleting `x`. -/
theorem finite_star_le_cover_pred {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (U : Finset α) (x : α)
    (hF : ∀ A ∈ F, A.card = 2) (hxU : x ∈ U)
    (hcover : ∀ A ∈ F, x ∈ A → A ⊆ U) :
    (F.filter (fun A => x ∈ A)).card ≤ U.card - 1 := by
  classical
  let G := F.filter (fun A => x ∈ A)
  have hsub : (G.image (fun A => A.erase x)) ⊆
      (U.erase x).image (fun y => ({y} : Finset α)) := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
    have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
    have hcard : (A.erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hxA, hF A hAF]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
    have hyA : y ∈ A.erase x := by rw [hy]; simp
    have hyU : y ∈ U := hcover A hAF hxA (Finset.mem_of_mem_erase hyA)
    have hyx : y ≠ x := (Finset.mem_erase.mp hyA).1
    exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, hyU⟩, hy.symm⟩
  calc
    (F.filter (fun A => x ∈ A)).card = (G.image (fun A => A.erase x)).card :=
      (card_erase_family F x).symm
    _ ≤ ((U.erase x).image (fun y => ({y} : Finset α))).card := Finset.card_le_card hsub
    _ = U.card - 1 := by
      rw [Finset.card_image_iff.mpr Finset.singleton_injective.injOn,
        Finset.card_erase_of_mem hxU]

/-- Each vertex of a disjoint union of `K_m` has degree at most `m-1`. -/
theorem twoCliques_degree_le (m : ℕ) (x : Fin 2 × Fin m) :
    ((twoCliques m).filter (fun A => x ∈ A)).card ≤ m - 1 := by
  have hxU : x ∈ cliqueSide m x.1 := (cliqueSide_mem x.1 x).mpr rfl
  have hcover : ∀ A ∈ twoCliques m, x ∈ A → A ⊆ cliqueSide m x.1 := by
    intro A hA hx z hz
    exact (cliqueSide_mem x.1 z).mpr (twoCliques_same_side hA hx z hz)
  have h := finite_star_le_cover_pred (twoCliques m) (cliqueSide m x.1) x
    (twoCliques_uniform m) hxU hcover
  simpa [cliqueSide_card] using h

/-- Pairwise-disjoint 2-edges occupying vertices of `U` use exactly two
    distinct vertices apiece. -/
theorem disjoint_packing_double_card_le {α : Type} [DecidableEq α]
    (P : Finset (Finset α)) (U : Finset α) (hdisj : DisjointPacking P)
    (hcard : ∀ A ∈ P, A.card = 2) (hcover : ∀ A ∈ P, A ⊆ U) :
    2 * P.card ≤ U.card := by
  classical
  have hdisj' : (P : Set (Finset α)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    exact hdisj hA hB hAB
  have hUnionCard : (P.biUnion id).card = 2 * P.card := by
    rw [Finset.card_biUnion hdisj']
    change (∑ A ∈ P, A.card) = 2 * P.card
    rw [Finset.sum_const_nat hcard]
    omega
  have hsub : P.biUnion id ⊆ U := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
    exact hcover A hA hxA
  have h := Finset.card_le_card hsub
  rw [hUnionCard] at h
  exact h

/-- A matching in two disjoint cliques on `2t+1` vertices has at most `2t`
    edges, because each individual odd clique contributes at most `t`. -/
theorem twoCliques_odd_matching_le (t : ℕ) (P : Finset (Finset (Fin 2 × Fin (2 * t + 1))))
    (hPF : P ⊆ twoCliques (2 * t + 1)) (hdisj : DisjointPacking P) :
    P.card ≤ 2 * t := by
  classical
  let m := 2 * t + 1
  let P0 := P.filter (fun A => A ∈ cliqueEdges m 0)
  let P1 := P.filter (fun A => A ∈ cliqueEdges m 1)
  have hbound (i : Fin 2) :
      (P.filter (fun A => A ∈ cliqueEdges m i)).card ≤ t := by
    let Q := P.filter (fun A => A ∈ cliqueEdges m i)
    have hQsub : Q ⊆ P := Finset.filter_subset _ _
    have hQdisj : DisjointPacking Q := by
      intro A hA B hB hAB
      exact hdisj (hQsub hA) (hQsub hB) hAB
    have hQcard : ∀ A ∈ Q, A.card = 2 := by
      intro A hA
      exact (cliqueEdges_properties (Finset.mem_filter.mp hA).2).1
    have hQcover : ∀ A ∈ Q, A ⊆ cliqueSide m i := by
      intro A hA z hz
      have hside := (cliqueEdges_properties (Finset.mem_filter.mp hA).2).2 z hz
      exact (cliqueSide_mem i z).mpr hside
    have h := disjoint_packing_double_card_le Q (cliqueSide m i) hQdisj hQcard hQcover
    rw [cliqueSide_card] at h
    dsimp [Q, m] at h ⊢
    omega
  have hPcover : P ⊆ P0 ∪ P1 := by
    intro A hA
    have hAF := hPF hA
    rcases Finset.mem_union.mp hAF with hA0 | hA1
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hA, hA0⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hA, hA1⟩))
  have hsum : P.card ≤ P0.card + P1.card :=
    (Finset.card_le_card hPcover).trans (Finset.card_union_le _ _)
  have h0 : P0.card ≤ t := hbound 0
  have h1 : P1.card ≤ t := hbound 1
  omega


/-- The explicit two-clique family has no `(2t+1)`-sunflower. -/
theorem twoCliques_odd_sunflower_free (t : ℕ) (ht : 1 ≤ t) :
    ¬ ∃ S ⊆ twoCliques (2 * t + 1), S.card = 2 * t + 1 ∧ FinSunflower S := by
  apply finite_free_of_degree_and_matching (2 * t + 1) (by omega)
    (twoCliques (2 * t + 1)) (twoCliques_uniform _)
  · intro x
    have h := twoCliques_degree_le (2 * t + 1) x
    simpa using h
  · intro P hPF hdisj
    have h := twoCliques_odd_matching_le t P hPF hdisj
    simpa using h

/-- For every positive `t`, the two-clique family proves the lower bound
    `f 2 (2t+1) ≥ (2t)(2t+1)+1`. -/
theorem f_two_odd_ge_two_cliques (t : ℕ) (ht : 1 ≤ t) :
    (2 * t) * (2 * t + 1) + 1 ≤ Erdos20.f 2 (2 * t + 1) := by
  have h := finite_counterexample_gives_f_lower (2 * t + 1) (by omega)
    (twoCliques (2 * t + 1)) (twoCliques_uniform _) (twoCliques_odd_sunflower_free t ht)
  simpa only [twoCliques_odd_card] using h

/-- Combining the new independent lower example and the maximum-matching
    upper bound recovers the known three-petal value. -/
theorem f_two_three_eq_seven : Erdos20.f 2 3 = 7 := by
  apply Nat.le_antisymm f_two_three_le_seven
  have h := f_two_odd_ge_two_cliques 1 (by decide)
  norm_num at h
  exact h

/-- The proposed Chvátal–Hanson expression, stated only as arithmetic;
    no extremal graph theorem is asserted about this expression here. -/
def chvatalHansonExpr (d : ℕ) : ℕ :=
  d ^ 2 + (d / 2) * (d / ((d + 1) / 2))

/-- For even positive `d=2t`, the expression simplifies to `d(d+1)`;
    our two-clique construction attains this edge count. -/
theorem chvatalHansonExpr_even (t : ℕ) (ht : 1 ≤ t) :
    chvatalHansonExpr (2 * t) = (2 * t) * (2 * t + 1) := by
  have h1 : (2 * t) / 2 = t := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  have h3 : (2 * t) / t = 2 := Nat.mul_div_cancel 2 (by omega)
  simp only [chvatalHansonExpr, h1, h2, h3, pow_two]
  ring

/-- A machine-checked lower bound at the even-degree value of the
    Chvátal–Hanson arithmetic expression; this is not a proof of its
    universal sharp upper bound. -/
theorem f_two_odd_ge_chvatal_expression (t : ℕ) (ht : 1 ≤ t) :
    chvatalHansonExpr (2 * t) + 1 ≤ Erdos20.f 2 (2 * t + 1) := by
  rw [chvatalHansonExpr_even t ht]
  exact f_two_odd_ge_two_cliques t ht

end Erdos20RankTwoAll
