import FormalConjecturesUtil

/-!
# A dense bipartite graph has a four-path kernel

Averaging over one random right vertex produces a large left neighborhood containing few
ordered pairs of small codegree. Removing the vertices incident to too many of these pairs
leaves a large set in which every two vertices are joined by many alternating four-edge walks.
All counts are for ordered walks; repeated vertices are allowed.
-/

namespace Erdos773.BSG

open Finset

variable {α : Type*}

/-- The three internal vertices of an alternating four-edge walk from `a` to `b`, with
left vertices in `X` and right vertices in `Y` (the endpoints are specified separately). -/
def path4 [DecidableEq α] (X Y : Finset α) (E : α → α → Prop) [DecidableRel E]
    (a b : α) : Finset ((α × α) × α) :=
  ((Y ×ˢ X) ×ˢ Y).filter fun p =>
    E a p.1.1 ∧ E p.1.2 p.1.1 ∧ E p.1.2 p.2 ∧ E b p.2

/-- Number of common right neighbors. -/
private def codeg (Y : Finset α) (E : α → α → Prop) [DecidableRel E] (a b : α) : ℕ :=
  (Y.filter fun y => E a y ∧ E b y).card

/-- Choose one right vertex: its left neighborhood is large, but at most one eighth of
its ordered pairs have small codegree. -/
private lemma choose_neighbors (A : Finset α) (E : α → α → Prop) [DecidableRel E]
    (k : ℕ) (hk : 0 < k) (hA : A.Nonempty)
    (hdense : A.card ^ 2 ≤ k * ((A ×ˢ A).filter (fun p => E p.1 p.2)).card) :
    ∃ U ⊆ A, A.card ≤ 2 * k * U.card ∧
      8 * ((U ×ˢ U).filter fun p => 32 * k ^ 3 * codeg A E p.1 p.2 < A.card).card ≤ U.card ^ 2 := by
  classical
  let n := A.card
  let t := 32 * k ^ 3
  let U (y : α) := A.filter fun x => E x y
  let P := (A ×ˢ A).filter fun p => t * codeg A E p.1 p.2 < n
  let J (y : α) := (P.filter fun p => E p.1 y ∧ E p.2 y).card
  have hn : 0 < n := Finset.card_pos.mpr hA
  have hdeg : n ^ 2 ≤ k * ∑ y ∈ A, (U y).card := by
    simpa only [n, U, Finset.card_filter, Finset.sum_product_right] using hdense
  -- Each bad pair is counted once for each of its common right neighbors.
  have hswap : (∑ y ∈ A, J y) = ∑ p ∈ P, codeg A E p.1 p.2 := by
    simp only [J, codeg, Finset.card_filter]
    exact Finset.sum_comm
  have hbad : t * (∑ y ∈ A, J y) ≤ n ^ 3 := calc
    _ = ∑ p ∈ P, t * codeg A E p.1 p.2 := by rw [hswap, Finset.mul_sum]
    _ ≤ ∑ _p ∈ P, n := Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.le
    _ = P.card * n := by simp
    _ ≤ (A ×ˢ A).card * n := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    _ = n ^ 3 := by rw [Finset.card_product]; dsimp [n]; ring
  -- A single weighted inequality captures both the size and the bad-pair bound.
  have havg : (∑ y ∈ A, (n ^ 2 + t * J y)) ≤ ∑ y ∈ A, (2 * k * n) * (U y).card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    change n * n ^ 2 + t * (∑ y ∈ A, J y) ≤ (2 * k * n) * (∑ y ∈ A, (U y).card)
    calc
      _ ≤ n * n ^ 2 + n ^ 3 := Nat.add_le_add_left hbad _
      _ = (2 * n) * n ^ 2 := by ring
      _ ≤ (2 * n) * (k * ∑ y ∈ A, (U y).card) := Nat.mul_le_mul_left _ hdeg
      _ = _ := by ring
  obtain ⟨y, _, hy⟩ := Finset.exists_le_of_sum_le hA havg
  have hlarge : n ≤ 2 * k * (U y).card := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      n * n ≤ n ^ 2 + t * J y := by rw [pow_two]; omega
      _ ≤ (2 * k * n) * (U y).card := hy
      _ = n * (2 * k * (U y).card) := by ring
  have hj : 8 * J y ≤ (U y).card ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 * k ^ 2 by positivity)
    calc
      (4 * k ^ 2) * (8 * J y) = (32 * k ^ 2) * J y := by ring
      _ ≤ t * J y := Nat.mul_le_mul_right _ <| Nat.mul_le_mul_left 32 <|
        Nat.pow_le_pow_right hk (by decide : 2 ≤ 3)
      _ ≤ n ^ 2 + t * J y := Nat.le_add_left _ _
      _ ≤ (2 * k * n) * (U y).card := hy
      _ ≤ (2 * k * (2 * k * (U y).card)) * (U y).card := by gcongr
      _ = (4 * k ^ 2) * (U y).card ^ 2 := by ring
  have heq : ((U y ×ˢ U y).filter fun p => t * codeg A E p.1 p.2 < n).card = J y := by
    dsimp only [J]
    congr 1
    ext p
    simp only [U, P, Finset.mem_product, Finset.mem_filter]
    tauto
  exact ⟨U y, Finset.filter_subset _ _, hlarge, heq ▸ hj⟩

/-- Remove vertices of unusually high bad-pair degree. Every two retained vertices have
at least half of `U` as possible middle vertices making two nonbad pairs. -/
private lemma clean_pairs [DecidableEq α] (U : Finset α) (Bad : α → α → Prop)
    [DecidableRel Bad] (hU : 0 < U.card)
    (hbad : 8 * ((U ×ˢ U).filter fun p => Bad p.1 p.2).card ≤ U.card ^ 2) :
    ∃ B ⊆ U, U.card ≤ 2 * B.card ∧ ∀ a ∈ B, ∀ b ∈ B, ∃ M ⊆ U,
      U.card ≤ 2 * M.card ∧ ∀ x ∈ M, ¬ Bad a x ∧ ¬ Bad b x := by
  classical
  let D (a : α) := U.filter (Bad a)
  let B := U.filter fun a => 4 * (D a).card ≤ U.card
  let S := U \ B
  have hBU : B ⊆ U := Finset.filter_subset _ _
  have hsum : (∑ a ∈ U, (D a).card) = ((U ×ˢ U).filter fun p => Bad p.1 p.2).card := by
    simp only [D, Finset.card_filter, Finset.sum_product]
  have hS : S.card * U.card ≤ 4 * ∑ a ∈ U, (D a).card := calc
    _ = ∑ _a ∈ S, U.card := by simp
    _ ≤ ∑ a ∈ S, 4 * (D a).card := by
      apply Finset.sum_le_sum
      intro a ha
      have h := Finset.mem_sdiff.mp ha
      have hh : ¬ 4 * (D a).card ≤ U.card := fun hh => h.2 (Finset.mem_filter.mpr ⟨h.1, hh⟩)
      omega
    _ ≤ ∑ a ∈ U, 4 * (D a).card := Finset.sum_le_sum_of_subset Finset.sdiff_subset
    _ = _ := (Finset.mul_sum ..).symm
  have hScard : 2 * S.card ≤ U.card := by
    apply Nat.le_of_mul_le_mul_right _ hU
    calc
      (2 * S.card) * U.card = 2 * (S.card * U.card) := Nat.mul_assoc ..
      _ ≤ 2 * (4 * ∑ a ∈ U, (D a).card) := Nat.mul_le_mul_left _ hS
      _ = 8 * ((U ×ˢ U).filter fun p => Bad p.1 p.2).card := by rw [hsum]; ring
      _ ≤ U.card * U.card := by simpa only [pow_two] using hbad
  have hpart : S.card + B.card = U.card := Finset.card_sdiff_add_card_eq_card hBU
  refine ⟨B, hBU, by omega, ?_⟩
  intro a ha b hb
  have ha' : 4 * (D a).card ≤ U.card := (Finset.mem_filter.mp ha).2
  have hb' : 4 * (D b).card ≤ U.card := (Finset.mem_filter.mp hb).2
  have hsub : D a ∪ D b ⊆ U :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum' := Finset.card_sdiff_add_card_eq_card hsub
  have hle := Finset.card_union_le (D a) (D b)
  refine ⟨U \ (D a ∪ D b), Finset.sdiff_subset, by omega, ?_⟩
  intro x hx
  obtain ⟨hxU, hxD⟩ := Finset.mem_sdiff.mp hx
  simpa [D, hxU] using hxD

/-- For each middle vertex the two common-neighbor choices are independent. -/
private lemma card_path4 [DecidableEq α] (X Y : Finset α) (E : α → α → Prop)
    [DecidableRel E] (a b : α) :
    (path4 X Y E a b).card = ∑ x ∈ X, codeg Y E a x * codeg Y E b x := by
  simp only [path4, codeg, Finset.card_filter, Finset.sum_product, Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
  by_cases h : E a u ∧ E x u
  · simp [h.1, h.2, and_comm]
  · rw [if_neg h, zero_mul, if_neg]
    exact fun h' => h ⟨h'.1, h'.2.1⟩

/-- Restricting the middle vertex to `M` already gives this many four-edge walks. -/
private lemma count_good_middles [DecidableEq α] (X Y M : Finset α) (E : α → α → Prop)
    [DecidableRel E] (a b : α) (n t : ℕ) (hM : M ⊆ X)
    (h : ∀ x ∈ M, n ≤ t * codeg Y E a x ∧ n ≤ t * codeg Y E b x) :
    M.card * n ^ 2 ≤ t ^ 2 * (path4 X Y E a b).card := calc
  _ = ∑ _x ∈ M, n ^ 2 := by simp
  _ ≤ ∑ x ∈ M, t ^ 2 * (codeg Y E a x * codeg Y E b x) := by
    refine Finset.sum_le_sum fun x hx => ?_
    calc
      n ^ 2 = n * n := pow_two _
      _ ≤ (t * codeg Y E a x) * (t * codeg Y E b x) := Nat.mul_le_mul (h x hx).1 (h x hx).2
      _ = _ := by ring
  _ ≤ ∑ x ∈ X, t ^ 2 * (codeg Y E a x * codeg Y E b x) := Finset.sum_le_sum_of_subset hM
  _ = _ := by rw [← Finset.mul_sum, card_path4]

/-- A bipartite relation of edge density at least `1/k` on two copies of `A` has a large
left subset such that every ordered pair in the subset supports many four-edge walks. -/
lemma dense_path_kernel [DecidableEq α] (A : Finset α) (E : α → α → Prop) [DecidableRel E]
    (k : ℕ) (hk : 0 < k) (hA : A.Nonempty)
    (hdense : A.card ^ 2 ≤ k * ((A ×ˢ A).filter (fun p => E p.1 p.2)).card) :
    ∃ B ⊆ A, A.card ≤ (8 * k) * B.card ∧ ∀ a ∈ B, ∀ b ∈ B,
      A.card ^ 3 ≤ (2 ^ 24 * k ^ 12) * (path4 A A E a b).card := by
  classical
  let t := 32 * k ^ 3
  let Bad (a x : α) := t * codeg A E a x < A.card
  obtain ⟨U, hUA, hlarge, hfew⟩ := choose_neighbors A E k hk hA hdense
  have hUpos : 0 < U.card := by
    by_contra! h
    have hzero : U.card = 0 := by omega
    simp [hzero, hA.ne_empty] at hlarge
  obtain ⟨B, hBU, hB, hmiddles⟩ := clean_pairs U Bad hUpos hfew
  have hsize (m : ℕ) (hm : U.card ≤ 2 * m) : A.card ≤ 4 * k * m := calc
    _ ≤ 2 * k * U.card := hlarge
    _ ≤ 2 * k * (2 * m) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring
  refine ⟨B, hBU.trans hUA, (hsize _ hB).trans (Nat.mul_le_mul_right _ (by omega)), ?_⟩
  intro a ha b hb
  obtain ⟨M, hMU, hM, hgood⟩ := hmiddles a ha b hb
  have hp : M.card * A.card ^ 2 ≤ t ^ 2 * (path4 A A E a b).card := by
    apply count_good_middles A A M E a b A.card t (hMU.trans hUA)
    exact fun x hx => ⟨le_of_not_gt (hgood x hx).1, le_of_not_gt (hgood x hx).2⟩
  calc
    A.card ^ 3 = A.card * A.card ^ 2 := by ring
    _ ≤ (4 * k * M.card) * A.card ^ 2 := Nat.mul_le_mul_right _ (hsize _ hM)
    _ = (4 * k) * (M.card * A.card ^ 2) := Nat.mul_assoc ..
    _ ≤ (4 * k) * (t ^ 2 * (path4 A A E a b).card) := Nat.mul_le_mul_left _ hp
    _ = (2 ^ 12 * k ^ 7) * (path4 A A E a b).card := by dsimp [t]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ <| Nat.mul_le_mul (by decide : 2 ^ 12 ≤ 2 ^ 24)
      (Nat.pow_le_pow_right hk (by decide : 7 ≤ 12))

end Erdos773.BSG
