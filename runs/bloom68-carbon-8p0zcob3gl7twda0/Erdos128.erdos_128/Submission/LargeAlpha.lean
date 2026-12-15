import Submission.ContinuousHalf

/-!
# Mantel's Theorem and Razborov's Large Independence Number Bound (Theorem 3.6)

This module proves Mantel's theorem on arbitrary `Finset` vertex subsets of triangle-free graphs
and Razborov's Theorem 3.6 (`exists_isHalf_of_five_mul_indepNum_ge_two`), establishing that any
finite triangle-free graph `G` with `5 * indepNum G ≥ 2 * Fintype.card V` admits a fractional half
`μ` satisfying `50 * halfWeight G μ ≤ (Fintype.card V : ℝ) ^ 2`.
-/

open scoped BigOperators

namespace Erdos128

/- ## 1. Independence Number and Mantel's Theorem -/

/-- A `Finset` of vertices is independent in `G` if no two vertices in it are adjacent. -/
def IsIndepFinset {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I → ¬ G.Adj u v

theorem isIndepFinset_iff {V : Type*} (G : SimpleGraph V) (I : Finset V) :
    IsIndepFinset G I ↔ ∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I → u ≠ v → ¬ G.Adj u v := by
  constructor
  · intro hI u hu v hv _
    exact hI hu hv
  · intro hI u hu v hv hadj
    exact hI hu hv (G.ne_of_adj hadj) hadj

theorem isIndepFinset_empty {V : Type*} (G : SimpleGraph V) :
    IsIndepFinset G ∅ := by
  intro u hu
  exact False.elim (Finset.notMem_empty u hu)

theorem isIndepFinset_subset {V : Type*} {G : SimpleGraph V} {I J : Finset V}
    (hI : IsIndepFinset G I) (hJI : J ⊆ I) :
    IsIndepFinset G J :=
  fun _ hu _ hv => hI (hJI hu) (hJI hv)

open Classical in
/-- Maximum cardinality of an independent `Finset` of vertices in `G`. -/
noncomputable def indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ.powerset.filter (IsIndepFinset G)).sup Finset.card

theorem card_le_indepNum_of_isIndepFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} {I : Finset V} (hI : IsIndepFinset G I) :
    I.card ≤ indepNum G := by
  classical
  unfold indepNum
  refine Finset.le_sup (f := Finset.card) ?_
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨Finset.subset_univ I, hI⟩

theorem exists_isIndepFinset_card_eq_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ I : Finset V, IsIndepFinset G I ∧ I.card = indepNum G := by
  classical
  let S := Finset.univ.powerset.filter (IsIndepFinset G)
  have hne : S.Nonempty := ⟨∅, by simp [S, isIndepFinset_empty]⟩
  rcases Finset.exists_mem_eq_sup S hne Finset.card with ⟨I, hI_mem, hI_eq⟩
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hI_mem
  exact ⟨I, hI_mem.2, hI_eq.symm⟩

theorem indepNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    indepNum G ≤ Fintype.card V := by
  rcases exists_isIndepFinset_card_eq_indepNum G with ⟨I, _, hcard⟩
  rw [← hcard]
  exact I.card_le_univ

/-- Uniform `b`-blowup scales the independence number by `b`. -/
theorem indepNum_blowup {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℕ) :
    indepNum (blowup G b) = b * indepNum G := by
  classical
  apply le_antisymm
  · unfold indepNum
    refine Finset.sup_le fun J hJ => ?_
    simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
    let I : Finset V := J.image Prod.fst
    have hI : IsIndepFinset G I := by
      intro u hu v hv hadj
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
      exact hJ.2 hp hq hadj
    have hsub : J ⊆ I ×ˢ (Finset.univ : Finset (Fin b)) := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ p.2⟩
    calc
      J.card ≤ (I ×ˢ (Finset.univ : Finset (Fin b))).card := Finset.card_le_card hsub
      _ = I.card * b := by simp [Finset.card_product]
      _ = b * I.card := Nat.mul_comm _ _
      _ ≤ b * indepNum G := Nat.mul_le_mul_left b (card_le_indepNum_of_isIndepFinset hI)
  · rcases exists_isIndepFinset_card_eq_indepNum G with ⟨I, hI, hI_card⟩
    let J : Finset (V × Fin b) := I ×ˢ (Finset.univ : Finset (Fin b))
    have hJ : IsIndepFinset (blowup G b) J := by
      intro p hp q hq hadj
      exact hI (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hq).1 hadj
    have hJ_card : J.card = b * indepNum G := by
      simp [J, Finset.card_product, hI_card, Nat.mul_comm]
    rw [← hJ_card]
    exact card_le_indepNum_of_isIndepFinset hJ

/-- Three mutually adjacent vertices cannot exist in a `CliqueFree 3` graph. -/
theorem not_adj_triple_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) : False := by
  classical
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have huw_ne : u ≠ w := G.ne_of_adj huw
  have hvw_ne : v ≠ w := G.ne_of_adj hvw
  let s : Finset V := {u, v, w}
  refine hG s ?_
  rw [SimpleGraph.isNClique_iff]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [s, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact huv | exact huv.symm | exact huw | exact huw.symm | exact hvw | exact hvw.symm
  · simp [s, huv_ne, huw_ne, hvw_ne]

/-- In a triangle-free graph, any subset of the neighborhood of a vertex is independent. -/
theorem isIndepFinset_of_adj {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 3)
    (v₀ : V) (S : Finset V) (hS : ∀ w ∈ S, G.Adj v₀ w) :
    IsIndepFinset G S := by
  intro u hu w hw huw
  exact not_adj_triple_of_cliqueFree_three hG (hS u hu) (hS w hw) huw

/-- Elementary Cauchy-Schwarz inequality `(∑ x ∈ s, f x)^2 ≤ |s| * ∑ x ∈ s, (f x)^2`. -/
theorem sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · set c : ℝ := (s.card : ℝ)
    set M : ℝ := ∑ x ∈ s, f x
    have hc_pos : 0 < c := Nat.cast_pos.mpr hne.card_pos
    have hnonneg : 0 ≤ ∑ x ∈ s, (c * f x - M) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : (∑ x ∈ s, (c * f x - M) ^ 2) =
        c * (c * (∑ x ∈ s, (f x) ^ 2) - M ^ 2) := by
      have hpt : ∀ x, (c * f x - M) ^ 2 = c ^ 2 * (f x) ^ 2 - 2 * c * M * f x + M ^ 2 := by
        intro x; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [Finset.sum_const, nsmul_eq_mul]
      change c ^ 2 * (∑ x ∈ s, f x ^ 2) - 2 * c * M * M + c * M ^ 2 = _
      ring
    rw [hexpand] at hnonneg
    nlinarith

open Classical in
/-- Mantel's Theorem on an arbitrary `Finset` of vertices: in a triangle-free graph `G`,
the ordered-pair adjacency count inside `F` satisfies `2 * ∑_{u ∈ F} ∑_{v ∈ F} 1_{u~v} ≤ |F|^2`
(equivalently `4 * e(G[F]) ≤ |F|^2`). -/
theorem mantel_finset {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 3) (F : Finset V) :
    2 * (∑ u ∈ F, ∑ v ∈ F, if G.Adj u v then (1 : ℝ) else 0) ≤ (F.card : ℝ) ^ 2 := by
  let deg : V → ℝ := fun u => ∑ v ∈ F, if G.Adj u v then (1 : ℝ) else 0
  have hdeg_card : ∀ u : V, deg u = ((F.filter (G.Adj u)).card : ℝ) := by
    intro u
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  have hdeg_nonneg : ∀ u : V, 0 ≤ deg u := by
    intro u
    rw [hdeg_card]
    positivity
  have hadj_le : ∀ u ∈ F, ∀ v ∈ F, G.Adj u v → deg u + deg v ≤ (F.card : ℝ) := by
    intro u _ v _ huv
    have hdisj : Disjoint (F.filter (G.Adj u)) (F.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      simp only [Finset.mem_filter] at hwu hwv
      exact not_adj_triple_of_cliqueFree_three hG huv hwu.2 hwv.2
    have hsub : (F.filter (G.Adj u)) ∪ (F.filter (G.Adj v)) ⊆ F :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard_nat : (F.filter (G.Adj u)).card + (F.filter (G.Adj v)).card ≤ F.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    rw [hdeg_card u, hdeg_card v]
    exact_mod_cast hcard_nat
  have hsum_edge :
      (∑ u ∈ F, ∑ v ∈ F, if G.Adj u v then deg u + deg v else 0) ≤
        ∑ u ∈ F, ∑ v ∈ F, if G.Adj u v then (F.card : ℝ) else 0 := by
    refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
    split_ifs with huv
    · exact hadj_le u hu v hv huv
    · exact le_rfl
  have hlhs :
      (∑ u ∈ F, ∑ v ∈ F, if G.Adj u v then deg u + deg v else 0) =
        2 * ∑ u ∈ F, (deg u) ^ 2 := by
    have hsplit : ∀ u v, (if G.Adj u v then deg u + deg v else (0 : ℝ)) =
        (if G.Adj u v then deg u else 0) + (if G.Adj u v then deg v else 0) := by
      intro u v; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ u ∈ F, ∑ v ∈ F, if G.Adj u v then deg u else 0) = ∑ u ∈ F, (deg u) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have : (∑ v ∈ F, if G.Adj u v then deg u else 0) =
          deg u * (∑ v ∈ F, if G.Adj u v then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      rw [this]
      change deg u * deg u = (deg u) ^ 2
      ring
    have h2 : (∑ u ∈ F, ∑ v ∈ F, if G.Adj u v then deg v else 0) = ∑ v ∈ F, (deg v) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have : (∑ u ∈ F, if G.Adj u v then deg v else 0) =
          deg v * (∑ u ∈ F, if G.Adj v u then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [G.adj_comm]
        split_ifs <;> ring
      rw [this]
      change deg v * deg v = (deg v) ^ 2
      ring
    rw [h1, h2]
    ring
  have hrhs :
      (∑ u ∈ F, ∑ v ∈ F, if G.Adj u v then (F.card : ℝ) else 0) =
        (F.card : ℝ) * ∑ u ∈ F, deg u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have : (∑ v ∈ F, if G.Adj u v then (F.card : ℝ) else 0) =
        (F.card : ℝ) * ∑ v ∈ F, if G.Adj u v then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    exact this
  rw [hlhs, hrhs] at hsum_edge
  set S₁ : ℝ := ∑ u ∈ F, deg u
  set S₂ : ℝ := ∑ u ∈ F, (deg u) ^ 2
  have hcs : S₁ ^ 2 ≤ (F.card : ℝ) * S₂ := sq_sum_le_card_mul_sum_sq F deg
  have hS₁_nonneg : 0 ≤ S₁ := Finset.sum_nonneg fun u _ => hdeg_nonneg u
  have hF_nonneg : 0 ≤ (F.card : ℝ) := Nat.cast_nonneg F.card
  have hsq : 2 * S₁ ^ 2 ≤ (F.card : ℝ) ^ 2 * S₁ := by
    calc
      2 * S₁ ^ 2 ≤ 2 * ((F.card : ℝ) * S₂) := by linarith
      _ = (F.card : ℝ) * (2 * S₂) := by ring
      _ ≤ (F.card : ℝ) * ((F.card : ℝ) * S₁) :=
          mul_le_mul_of_nonneg_left hsum_edge hF_nonneg
      _ = (F.card : ℝ) ^ 2 * S₁ := by ring
  rcases eq_or_lt_of_le hS₁_nonneg with h0 | hpos
  · change 2 * S₁ ≤ (F.card : ℝ) ^ 2
    rw [← h0, mul_zero]
    exact sq_nonneg _
  · change 2 * S₁ ≤ (F.card : ℝ) ^ 2
    nlinarith

/- ## 2. Combinatorial and Fractional-Half Helpers for Razborov's Theorem 3.6 -/

section LargeAlphaHelpers

open Classical in
/-- Number of ordered adjacent pairs `(u, v) ∈ S ×ˢ T` in `H`. -/
private noncomputable def ordPairs {W : Type*} (H : SimpleGraph W) (S T : Finset W) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ T, if H.Adj u v then 1 else 0

open Classical in
private lemma ordPairs_cast {W : Type*} (H : SimpleGraph W) (S T : Finset W) :
    (ordPairs H S T : ℝ) = ∑ u ∈ S, ∑ v ∈ T, if H.Adj u v then (1 : ℝ) else 0 := by
  unfold ordPairs
  push_cast [Nat.cast_ite]
  rfl

private lemma ordPairs_symm {W : Type*} (H : SimpleGraph W) (S T : Finset W) :
    ordPairs H S T = ordPairs H T S := by
  classical
  unfold ordPairs
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [H.adj_comm]

open Classical in
private lemma ordPairs_eq_sum_deg_left {W : Type*} (H : SimpleGraph W) (S T : Finset W) :
    ordPairs H S T = ∑ u ∈ S, (T.filter (H.Adj u)).card := by
  unfold ordPairs
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_filter]

open Classical in
private lemma ordPairs_eq_sum_deg_right {W : Type*} (H : SimpleGraph W) (S T : Finset W) :
    ordPairs H S T = ∑ v ∈ T, (S.filter (H.Adj v)).card := by
  rw [ordPairs_symm, ordPairs_eq_sum_deg_left]

private lemma ordPairs_indep_eq_zero {W : Type*} {H : SimpleGraph W} {S : Finset W}
    (hS : IsIndepFinset H S) : ordPairs H S S = 0 := by
  classical
  unfold ordPairs
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
  simp [hS hu hv]

private lemma ordPairs_le_mul_card {W : Type*} (H : SimpleGraph W) (S T : Finset W) :
    ordPairs H S T ≤ S.card * T.card := by
  classical
  unfold ordPairs
  calc
    (∑ u ∈ S, ∑ v ∈ T, if H.Adj u v then 1 else 0)
      ≤ ∑ _u ∈ S, ∑ _v ∈ T, 1 := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          split_ifs <;> omega
    _ = S.card * T.card := by simp

open Classical in
private lemma ordPairs_union_left {W : Type*} (H : SimpleGraph W) {S T : Finset W} (U : Finset W)
    (hST : Disjoint S T) :
    ordPairs H (S ∪ T) U = ordPairs H S U + ordPairs H T U := by
  unfold ordPairs
  exact Finset.sum_union hST

open Classical in
private lemma ordPairs_union_right {W : Type*} (H : SimpleGraph W) (U : Finset W) {S T : Finset W}
    (hST : Disjoint S T) :
    ordPairs H U (S ∪ T) = ordPairs H U S + ordPairs H U T := by
  rw [ordPairs_symm, ordPairs_union_left H U hST, ordPairs_symm H S U, ordPairs_symm H T U]

open Classical in
private lemma ordPairs_union_self {W : Type*} (H : SimpleGraph W) {S T : Finset W}
    (hST : Disjoint S T) :
    ordPairs H (S ∪ T) (S ∪ T) = ordPairs H S S + 2 * ordPairs H S T + ordPairs H T T := by
  rw [ordPairs_union_left H (S ∪ T) hST, ordPairs_union_right H S hST,
    ordPairs_union_right H T hST, ordPairs_symm H T S]
  omega

open Classical in
private lemma ordPairs_insert_self {W : Type*} (H : SimpleGraph W) (B : Finset W) {v : W}
    (hv : v ∉ B) :
    ordPairs H (insert v B) (insert v B) = ordPairs H B B + 2 * (B.filter (H.Adj v)).card := by
  have hdisj : Disjoint ({v} : Finset W) B := Finset.disjoint_singleton_left.mpr hv
  have hins : insert v B = ({v} : Finset W) ∪ B := (Finset.singleton_union v B).symm
  rw [hins, ordPairs_union_self H hdisj]
  have hvv : ordPairs H ({v} : Finset W) ({v} : Finset W) = 0 := by
    unfold ordPairs
    simp
  have hvB : ordPairs H ({v} : Finset W) B = (B.filter (H.Adj v)).card := by
    rw [ordPairs_eq_sum_deg_left, Finset.sum_singleton]
  omega

open Classical in
/-- Full vertex-pair adjacency sum against product of two `Finset` indicators equals `ordPairs`. -/
private lemma sum_adj_indicator {W : Type*} [Fintype W] (H : SimpleGraph W) (S T : Finset W) :
    (∑ u : W, ∑ v : W,
        if H.Adj u v then (if u ∈ S then (1 : ℝ) else 0) * (if v ∈ T then (1 : ℝ) else 0)
        else 0) = (ordPairs H S T : ℝ) := by
  have houter :
      (∑ u : W, ∑ v : W,
          if H.Adj u v then (if u ∈ S then (1 : ℝ) else 0) * (if v ∈ T then (1 : ℝ) else 0)
          else 0) =
        ∑ u : W, if u ∈ S then (∑ v ∈ T, if H.Adj u v then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with hu
    · have hinner :
          (∑ v : W, if H.Adj u v then (1 : ℝ) * (if v ∈ T then (1 : ℝ) else 0) else 0) =
            ∑ v : W, if v ∈ T then (if H.Adj u v then (1 : ℝ) else 0) else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      rw [hinner, ← Finset.sum_filter]
      congr 1
      ext v
      simp
    · refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs <;> ring
  rw [houter, ← Finset.sum_filter, ordPairs_cast]
  congr 1
  ext u
  simp

open Classical in
/-- Two-level weight function (`1` on `U`, `p` on `F` disjoint from `U`, `0` elsewhere): gives
`IsHalf` and an exact formula for `2 * halfWeight H μ` in terms of `ordPairs`. -/
private lemma isHalf_and_two_mul_halfWeight_two_level {W : Type*} [Fintype W] (H : SimpleGraph W)
    (U F : Finset W) (hUF : Disjoint U F) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmass : (U.card : ℝ) + p * (F.card : ℝ) = (Fintype.card W : ℝ) / 2) :
    let μ : W → ℝ := fun w => if w ∈ U then 1 else if w ∈ F then p else 0
    IsHalf μ ∧
      2 * halfWeight H μ =
        (ordPairs H U U : ℝ) + 2 * p * (ordPairs H U F : ℝ) + p ^ 2 * (ordPairs H F F : ℝ) := by
  dsimp only
  let μ : W → ℝ := fun w => if w ∈ U then 1 else if w ∈ F then p else 0
  have hdecomp : ∀ w : W,
      μ w = (if w ∈ U then (1 : ℝ) else 0) + p * (if w ∈ F then (1 : ℝ) else 0) := by
    intro w
    dsimp only [μ]
    by_cases hwU : w ∈ U
    · have hwF : w ∉ F := Finset.disjoint_left.mp hUF hwU
      simp [hwU, hwF]
    · by_cases hwF : w ∈ F <;> simp [hwU, hwF]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro w
    dsimp only [μ]
    split_ifs
    · constructor <;> norm_num
    · exact ⟨hp0, hp1⟩
    · constructor <;> norm_num
  · calc
      (∑ w : W, μ w)
        = ∑ w : W, ((if w ∈ U then (1 : ℝ) else 0) + p * (if w ∈ F then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl fun w _ => hdecomp w
      _ = (∑ w : W, if w ∈ U then (1 : ℝ) else 0) +
            p * (∑ w : W, if w ∈ F then (1 : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (U.card : ℝ) + p * (F.card : ℝ) := by simp
      _ = (Fintype.card W : ℝ) / 2 := hmass
  · unfold halfWeight
    have h2 : 2 * ((1 / 2 : ℝ) * ∑ u : W, ∑ v : W, if H.Adj u v then μ u * μ v else 0) =
        ∑ u : W, ∑ v : W, if H.Adj u v then μ u * μ v else 0 := by ring
    rw [h2]
    have hpt : ∀ u v : W,
        (if H.Adj u v then μ u * μ v else 0) =
          (if H.Adj u v then (if u ∈ U then (1 : ℝ) else 0) * (if v ∈ U then (1 : ℝ) else 0) else 0) +
          p * (if H.Adj u v then (if u ∈ U then (1 : ℝ) else 0) * (if v ∈ F then (1 : ℝ) else 0) else 0) +
          p * (if H.Adj u v then (if u ∈ F then (1 : ℝ) else 0) * (if v ∈ U then (1 : ℝ) else 0) else 0) +
          p ^ 2 * (if H.Adj u v then (if u ∈ F then (1 : ℝ) else 0) * (if v ∈ F then (1 : ℝ) else 0) else 0) := by
      intro u v
      rw [hdecomp u, hdecomp v]
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_adj_indicator H U U, sum_adj_indicator H U F, sum_adj_indicator H F U,
      sum_adj_indicator H F F, ordPairs_symm H F U]
    ring

open Classical in
/-- Greedy vertex addition starting from an independent set `A`: iteratively adds vertices of
`B`-degree at most `t` until either `B.card = n` or `B.card < n` and every outside vertex has
`B`-degree `> t`. -/
private lemma exists_greedy_superset {W : Type*} [Fintype W] (H : SimpleGraph W)
    (A : Finset W) (hA : IsIndepFinset H A) (n t : ℕ) (hAn : A.card ≤ n) :
    ∃ B : Finset W, A ⊆ B ∧ B.card ≤ n ∧
      ordPairs H B B ≤ 2 * t * (B.card - A.card) ∧
      (B.card = n ∨ (B.card < n ∧ ∀ v, v ∉ B → t < (B.filter (H.Adj v)).card)) := by
  suffices hstep : ∀ k : ℕ, ∀ B₀ : Finset W,
      n - B₀.card = k → A ⊆ B₀ → B₀.card ≤ n →
      ordPairs H B₀ B₀ ≤ 2 * t * (B₀.card - A.card) →
      ∃ B : Finset W, A ⊆ B ∧ B.card ≤ n ∧
        ordPairs H B B ≤ 2 * t * (B.card - A.card) ∧
        (B.card = n ∨ (B.card < n ∧ ∀ v, v ∉ B → t < (B.filter (H.Adj v)).card)) by
    refine hstep (n - A.card) A rfl (Finset.Subset.refl A) hAn ?_
    rw [ordPairs_indep_eq_zero hA]
    exact Nat.zero_le _
  intro k
  induction k with
  | zero =>
    intro B₀ hk hAB₀ hB₀n hB₀_pairs
    have hcard_eq : B₀.card = n := by omega
    exact ⟨B₀, hAB₀, hB₀n, hB₀_pairs, Or.inl hcard_eq⟩
  | succ k ih =>
    intro B₀ hk hAB₀ hB₀n hB₀_pairs
    have hB₀_lt : B₀.card < n := by omega
    by_cases hex : ∃ v, v ∉ B₀ ∧ (B₀.filter (H.Adj v)).card ≤ t
    · rcases hex with ⟨v, hv_not_mem, hv_deg⟩
      let B₁ : Finset W := insert v B₀
      have hB₁_card : B₁.card = B₀.card + 1 := Finset.card_insert_of_notMem hv_not_mem
      have hAB₁ : A ⊆ B₁ := hAB₀.trans (Finset.subset_insert v B₀)
      have hB₁n : B₁.card ≤ n := by omega
      have hAB₀_card : A.card ≤ B₀.card := Finset.card_le_card hAB₀
      have hB₁_pairs : ordPairs H B₁ B₁ ≤ 2 * t * (B₁.card - A.card) := by
        rw [ordPairs_insert_self H B₀ hv_not_mem, hB₁_card]
        have hsub : B₀.card + 1 - A.card = (B₀.card - A.card) + 1 := by omega
        rw [hsub, Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add hB₀_pairs (Nat.mul_le_mul_left 2 hv_deg)
      exact ih B₁ (by omega) hAB₁ hB₁n hB₁_pairs
    · refine ⟨B₀, hAB₀, hB₀n, hB₀_pairs, Or.inr ⟨hB₀_lt, fun v hv => ?_⟩⟩
      by_contra hnot_lt
      exact hex ⟨v, hv, Nat.le_of_not_lt hnot_lt⟩

open Classical in
/-- Subcase B, Case 1 on an even-order graph `H` (`|W| = 2 * n`): if some `v₀ ∈ B` has at least
`n - |B|` neighbors in `D`, then `S = B ∪ E` (with `E ⊆ N_D(v₀)` of size `n - |B|`) gives an
exact half-sized vertex set achieving the polynomial bound `2 * halfWeight H μ_S ≤ a * (n - a)`. -/
private lemma even_case_subcase_B_case1 {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hH : H.CliqueFree 3) (n A_card : ℕ) (hW : Fintype.card W = 2 * n)
    (hα_lo : 4 * A_card ≥ 3 * n) (hA_lt : A_card < n)
    (B D : Finset W) (hBD : Disjoint B D)
    (hAB_card : A_card ≤ B.card) (hB_lt : B.card < n)
    (hB_pairs : ordPairs H B B ≤ 2 * (n - A_card) * (B.card - A_card))
    (hD_hi : ∀ w ∈ D, 2 * (B.filter (H.Adj w)).card ≤ B.card)
    (v₀ : W) (hv₀_deg : n - B.card ≤ (D.filter (H.Adj v₀)).card) :
    ∃ μ' : W → ℝ, IsHalf μ' ∧
      2 * halfWeight H μ' ≤ (A_card : ℝ) * ((n : ℝ) - (A_card : ℝ)) := by
  rcases Finset.exists_subset_card_eq hv₀_deg with ⟨E, hED_adj, hE_card⟩
  have hED : E ⊆ D := hED_adj.trans (Finset.filter_subset _ _)
  have hBE : Disjoint B E := Finset.disjoint_of_subset_right hED hBD
  have hE_indep : IsIndepFinset H E :=
    isIndepFinset_of_adj hH v₀ E fun w hw => (Finset.mem_filter.mp (hED_adj hw)).2
  let S : Finset W := B ∪ E
  have hS_card : 2 * S.card = Fintype.card W := by
    rw [Finset.card_union_of_disjoint hBE, hE_card, hW]
    omega
  rcases isHalf_of_finset_even H S hS_card with ⟨hHalf, hWeight⟩
  rw [← ordPairs_cast H S S] at hWeight
  have h2BE : 2 * ordPairs H B E ≤ E.card * B.card := by
    rw [ordPairs_eq_sum_deg_right, Finset.mul_sum]
    calc
      (∑ w ∈ E, 2 * (B.filter (H.Adj w)).card)
        ≤ ∑ _w ∈ E, B.card := Finset.sum_le_sum fun w hw => hD_hi w (hED hw)
      _ = E.card * B.card := by simp
  have hS_pairs_nat :
      ordPairs H S S ≤ 2 * (n - A_card) * (B.card - A_card) + (n - B.card) * B.card := by
    rw [ordPairs_union_self H hBE, ordPairs_indep_eq_zero hE_indep, Nat.add_zero]
    have h2BE' : 2 * ordPairs H B E ≤ (n - B.card) * B.card := hE_card ▸ h2BE
    exact Nat.add_le_add hB_pairs h2BE'
  set nR : ℝ := (n : ℝ)
  set aR : ℝ := (A_card : ℝ)
  set bR : ℝ := (B.card : ℝ)
  have hS_pairs_real :
      (ordPairs H S S : ℝ) ≤ 2 * (nR - aR) * (bR - aR) + (nR - bR) * bR := by
    have hcast : (ordPairs H S S : ℝ) ≤
        ((2 * (n - A_card) * (B.card - A_card) + (n - B.card) * B.card : ℕ) : ℝ) := by
      exact_mod_cast hS_pairs_nat
    push_cast [Nat.cast_sub hA_lt.le, Nat.cast_sub hAB_card, Nat.cast_sub hB_lt.le] at hcast
    exact hcast
  have hba : 0 ≤ bR - aR := by
    have : (A_card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hAB_card
    linarith
  have h3a : 0 ≤ 3 * aR + bR - 3 * nR := by
    have h4a : 3 * (n : ℝ) ≤ 4 * (A_card : ℝ) := by exact_mod_cast hα_lo
    linarith
  have hident : aR * (nR - aR) - (2 * (nR - aR) * (bR - aR) + (nR - bR) * bR) =
      (bR - aR) * (3 * aR + bR - 3 * nR) := by ring
  have hprod : 0 ≤ (bR - aR) * (3 * aR + bR - 3 * nR) := mul_nonneg hba h3a
  refine ⟨fun w => if w ∈ S then (1 : ℝ) else 0, hHalf, ?_⟩
  linarith

open Classical in
/-- Subcase B, Case 2 on an even-order graph `H` (`|W| = 2 * n`): if every `v₀ ∈ B` has fewer than
`n - |B|` neighbors in `D`, then minimizing Razborov's two-level fractional half `μ_{v₀}` over
`v₀ ∈ B` achieves `2 * halfWeight H μ_{v_min} ≤ a * (n - a)`. -/
private lemma even_case_subcase_B_case2 {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hH : H.CliqueFree 3) (n A_card : ℕ) (hW : Fintype.card W = 2 * n)
    (hα_lo : 4 * A_card ≥ 3 * n) (hA_lt : A_card < n)
    (B D : Finset W) (hBD : Disjoint B D)
    (hAB_card : A_card ≤ B.card) (hB_lt : B.card < n) (hB_pos : 0 < B.card)
    (hD_card : D.card = 2 * n - B.card - A_card)
    (hB_pairs : ordPairs H B B ≤ 2 * (n - A_card) * (B.card - A_card))
    (hD_lo : ∀ w ∈ D, n - A_card ≤ (B.filter (H.Adj w)).card)
    (hD_hi : ∀ w ∈ D, 2 * (B.filter (H.Adj w)).card ≤ B.card)
    (h_all_lt : ∀ v₀ ∈ B, (D.filter (H.Adj v₀)).card < n - B.card) :
    ∃ μ' : W → ℝ, IsHalf μ' ∧
      2 * halfWeight H μ' ≤ (A_card : ℝ) * ((n : ℝ) - (A_card : ℝ)) := by
  let nR : ℝ := (n : ℝ)
  let aR : ℝ := (A_card : ℝ)
  let bR : ℝ := (B.card : ℝ)
  let E : W → Finset W := fun v₀ => D.filter (H.Adj v₀)
  let F : W → Finset W := fun v₀ => D \ E v₀
  let eR : W → ℝ := fun v₀ => ((E v₀).card : ℝ)
  let fR : W → ℝ := fun v₀ => ((F v₀).card : ℝ)
  let p : W → ℝ := fun v₀ => (nR - bR - eR v₀) / fR v₀
  let μ_cand : W → W → ℝ := fun v₀ w =>
    if w ∈ B ∪ E v₀ then 1 else if w ∈ F v₀ then p v₀ else 0
  have hD_sum_nat : D.card + B.card + A_card = 2 * n := by omega
  have hD_real : (D.card : ℝ) = 2 * nR - bR - aR := by
    have hcast : (D.card : ℝ) + bR + aR = 2 * nR := by
      dsimp only [nR, aR, bR]
      exact_mod_cast hD_sum_nat
    linarith
  have hB_pairs_real : (ordPairs H B B : ℝ) ≤ 2 * (nR - aR) * (bR - aR) := by
    have hcast : (ordPairs H B B : ℝ) ≤
        ((2 * (n - A_card) * (B.card - A_card) : ℕ) : ℝ) := by
      exact_mod_cast hB_pairs
    push_cast [Nat.cast_sub hA_lt.le, Nat.cast_sub hAB_card] at hcast
    exact hcast
  -- Pointwise properties of μ_cand v₀ for each v₀ ∈ B
  have hcand : ∀ v₀ ∈ B, IsHalf (μ_cand v₀) ∧
      4 * halfWeight H (μ_cand v₀) ≤
        4 * (nR - aR) * (bR - aR) +
        (nR - bR - eR v₀) * (nR + bR + 3 * eR v₀) +
        4 * (ordPairs H B (E v₀) : ℝ) := by
    intro v₀ hv₀
    have hED : E v₀ ⊆ D := Finset.filter_subset _ _
    have hFD : F v₀ ⊆ D := Finset.sdiff_subset
    have hEF_disj : Disjoint (E v₀) (F v₀) := Finset.disjoint_sdiff
    have hEF_union : E v₀ ∪ F v₀ = D := Finset.union_sdiff_of_subset hED
    have hEF_card_nat : (E v₀).card + (F v₀).card = D.card := by
      rw [← Finset.card_union_of_disjoint hEF_disj, hEF_union]
    have hBE_disj : Disjoint B (E v₀) := Finset.disjoint_of_subset_right hED hBD
    have hBF_disj : Disjoint B (F v₀) := Finset.disjoint_of_subset_right hFD hBD
    have hBUF_disj : Disjoint (B ∪ E v₀) (F v₀) := Finset.disjoint_union_left.mpr ⟨hBF_disj, hEF_disj⟩
    have hE_lt : (E v₀).card < n - B.card := h_all_lt v₀ hv₀
    have hF_pos_nat : 0 < (F v₀).card := by omega
    have hfR_pos : 0 < fR v₀ := Nat.cast_pos.mpr hF_pos_nat
    have hnum_pos : 0 < nR - bR - eR v₀ := by
      have : B.card + (E v₀).card < n := by omega
      have hcast : bR + eR v₀ < nR := by
        dsimp only [nR, bR, eR]
        exact_mod_cast this
      linarith
    have hnum_le_den : nR - bR - eR v₀ ≤ fR v₀ := by
      have hfR_eq : eR v₀ + fR v₀ = 2 * nR - bR - aR := by
        have hcast : eR v₀ + fR v₀ = (D.card : ℝ) := by
          dsimp only [eR, fR]
          exact_mod_cast hEF_card_nat
        linarith [hD_real]
      have ha_lt_n : aR < nR := by
        dsimp only [aR, nR]
        exact_mod_cast hA_lt
      linarith
    have hp0 : 0 ≤ p v₀ := div_nonneg hnum_pos.le hfR_pos.le
    have hp1 : p v₀ ≤ 1 := (div_le_one hfR_pos).mpr hnum_le_den
    have hpf : p v₀ * fR v₀ = nR - bR - eR v₀ := div_mul_cancel₀ _ hfR_pos.ne'
    have hU_card : ((B ∪ E v₀).card : ℝ) = bR + eR v₀ := by
      rw [Finset.card_union_of_disjoint hBE_disj, Nat.cast_add]
    have hW_real : (Fintype.card W : ℝ) = 2 * nR := by
      dsimp only [nR]
      exact_mod_cast hW
    have hmass : ((B ∪ E v₀).card : ℝ) + p v₀ * fR v₀ = (Fintype.card W : ℝ) / 2 := by
      rw [hU_card, hpf, hW_real]
      ring
    rcases isHalf_and_two_mul_halfWeight_two_level H (B ∪ E v₀) (F v₀) hBUF_disj
        (p v₀) hp0 hp1 hmass with ⟨hHalf_v₀, hWt_v₀⟩
    refine ⟨hHalf_v₀, ?_⟩
    -- Bound the three ordPairs blocks in hWt_v₀
    have hE_indep : IsIndepFinset H (E v₀) :=
      isIndepFinset_of_adj hH v₀ (E v₀) fun w hw => (Finset.mem_filter.mp hw).2
    have hUU : (ordPairs H (B ∪ E v₀) (B ∪ E v₀) : ℝ) ≤
        2 * (nR - aR) * (bR - aR) + 2 * (ordPairs H B (E v₀) : ℝ) := by
      rw [ordPairs_union_self H hBE_disj, ordPairs_indep_eq_zero hE_indep, Nat.add_zero]
      push_cast
      linarith [hB_pairs_real]
    have h2BF_nat : 2 * ordPairs H B (F v₀) ≤ (F v₀).card * B.card := by
      rw [ordPairs_eq_sum_deg_right, Finset.mul_sum]
      calc
        (∑ w ∈ F v₀, 2 * (B.filter (H.Adj w)).card)
          ≤ ∑ _w ∈ F v₀, B.card := Finset.sum_le_sum fun w hw => hD_hi w (hFD hw)
        _ = (F v₀).card * B.card := by simp
    have h2BF : 2 * (ordPairs H B (F v₀) : ℝ) ≤ fR v₀ * bR := by
      dsimp only [fR, bR]
      exact_mod_cast h2BF_nat
    have hEF_le : (ordPairs H (E v₀) (F v₀) : ℝ) ≤ eR v₀ * fR v₀ := by
      dsimp only [eR, fR]
      exact_mod_cast ordPairs_le_mul_card H (E v₀) (F v₀)
    have hUF_bound : 2 * p v₀ * (ordPairs H (B ∪ E v₀) (F v₀) : ℝ) ≤
        (nR - bR - eR v₀) * (bR + 2 * eR v₀) := by
      rw [ordPairs_union_left H (F v₀) hBE_disj, Nat.cast_add]
      have h2UF : 2 * ((ordPairs H B (F v₀) : ℝ) + (ordPairs H (E v₀) (F v₀) : ℝ)) ≤
          fR v₀ * (bR + 2 * eR v₀) := by linarith
      calc
        2 * p v₀ * ((ordPairs H B (F v₀) : ℝ) + (ordPairs H (E v₀) (F v₀) : ℝ))
          = p v₀ * (2 * ((ordPairs H B (F v₀) : ℝ) + (ordPairs H (E v₀) (F v₀) : ℝ))) := by ring
        _ ≤ p v₀ * (fR v₀ * (bR + 2 * eR v₀)) := mul_le_mul_of_nonneg_left h2UF hp0
        _ = (p v₀ * fR v₀) * (bR + 2 * eR v₀) := by ring
        _ = (nR - bR - eR v₀) * (bR + 2 * eR v₀) := by rw [hpf]
    have hFF_mantel : 2 * (ordPairs H (F v₀) (F v₀) : ℝ) ≤ (fR v₀) ^ 2 := by
      rw [ordPairs_cast]
      exact mantel_finset H hH (F v₀)
    have hFF_bound : 2 * ((p v₀) ^ 2 * (ordPairs H (F v₀) (F v₀) : ℝ)) ≤
        (nR - bR - eR v₀) ^ 2 := by
      calc
        2 * ((p v₀) ^ 2 * (ordPairs H (F v₀) (F v₀) : ℝ))
          = (p v₀) ^ 2 * (2 * (ordPairs H (F v₀) (F v₀) : ℝ)) := by ring
        _ ≤ (p v₀) ^ 2 * (fR v₀) ^ 2 := mul_le_mul_of_nonneg_left hFF_mantel (sq_nonneg _)
        _ = (p v₀ * fR v₀) ^ 2 := by ring
        _ = (nR - bR - eR v₀) ^ 2 := by rw [hpf]
    have hF_comb :
        2 * ((nR - bR - eR v₀) * (bR + 2 * eR v₀)) + (nR - bR - eR v₀) ^ 2 =
          (nR - bR - eR v₀) * (nR + bR + 3 * eR v₀) := by ring
    linarith
  -- Choose v_min ∈ B minimizing halfWeight H (μ_cand v₀)
  have hB_ne : B.Nonempty := Finset.card_pos.mp hB_pos
  rcases Finset.exists_min_image B (fun v₀ => halfWeight H (μ_cand v₀)) hB_ne with
    ⟨v_min, hv_min_mem, hv_min_le⟩
  have hmin_sum : 4 * bR * halfWeight H (μ_cand v_min) ≤
      ∑ v₀ ∈ B, (4 * (nR - aR) * (bR - aR) +
        (nR - bR - eR v₀) * (nR + bR + 3 * eR v₀) +
        4 * (ordPairs H B (E v₀) : ℝ)) := by
    calc
      4 * bR * halfWeight H (μ_cand v_min)
        = ∑ _v₀ ∈ B, 4 * halfWeight H (μ_cand v_min) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
      _ ≤ ∑ v₀ ∈ B, 4 * halfWeight H (μ_cand v₀) :=
            Finset.sum_le_sum fun v₀ hv₀ => by linarith [hv_min_le v₀ hv₀]
      _ ≤ ∑ v₀ ∈ B, (4 * (nR - aR) * (bR - aR) +
            (nR - bR - eR v₀) * (nR + bR + 3 * eR v₀) +
            4 * (ordPairs H B (E v₀) : ℝ)) :=
            Finset.sum_le_sum fun v₀ hv₀ => (hcand v₀ hv₀).2
  -- Evaluate and bound the three sums over v₀ ∈ B
  let M_nat : ℕ := ordPairs H B D
  let M : ℝ := (M_nat : ℝ)
  have hsum_eR : (∑ v₀ ∈ B, eR v₀) = M := by
    have hnat : (∑ v₀ ∈ B, (E v₀).card) = M_nat :=
      (ordPairs_eq_sum_deg_left H B D).symm
    dsimp only [eR, M]
    exact_mod_cast hnat
  have hsum_degD : (∑ w ∈ D, ((B.filter (H.Adj w)).card : ℝ)) = M := by
    have hnat : (∑ w ∈ D, (B.filter (H.Adj w)).card) = M_nat :=
      (ordPairs_eq_sum_deg_right H B D).symm
    dsimp only [M]
    exact_mod_cast hnat
  have h2M_le_nat : 2 * M_nat ≤ D.card * B.card := by
    change 2 * ordPairs H B D ≤ D.card * B.card
    rw [ordPairs_eq_sum_deg_right, Finset.mul_sum]
    calc
      (∑ w ∈ D, 2 * (B.filter (H.Adj w)).card)
        ≤ ∑ _w ∈ D, B.card := Finset.sum_le_sum fun w hw => hD_hi w hw
      _ = D.card * B.card := by simp
  have hu_nonneg : 0 ≤ bR * (2 * nR - bR - aR) - 2 * M := by
    have hcast : 2 * M ≤ (D.card : ℝ) * bR := by
      dsimp only [M, bR]
      exact_mod_cast h2M_le_nat
    rw [hD_real] at hcast
    linarith
  -- Concave quadratic sum over B via Cauchy-Schwarz
  have hbR_pos : 0 < bR := Nat.cast_pos.mpr hB_pos
  have hquad_sum :
      bR * (∑ v₀ ∈ B, (nR - bR - eR v₀) * (nR + bR + 3 * eR v₀)) ≤
        (bR * (nR - bR) - M) * (bR * (nR + bR) + 3 * M) := by
    have hpt : ∀ v₀, (nR - bR - eR v₀) * (nR + bR + 3 * eR v₀) =
        (nR ^ 2 - bR ^ 2) + (2 * nR - 4 * bR) * eR v₀ - 3 * (eR v₀) ^ 2 := by
      intro v₀; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_const, nsmul_eq_mul, hsum_eR]
    have hcs : M ^ 2 ≤ bR * ∑ v₀ ∈ B, (eR v₀) ^ 2 := by
      rw [← hsum_eR]
      exact sq_sum_le_card_mul_sum_sq B eR
    have hexp : (bR * (nR - bR) - M) * (bR * (nR + bR) + 3 * M) =
        bR * (bR * (nR ^ 2 - bR ^ 2) + (2 * nR - 4 * bR) * M) - 3 * M ^ 2 := by ring
    linarith
  -- Double counting ∑_{v₀ ∈ B} ordPairs H B (E v₀) = ∑_{w ∈ D} deg_B(w)^2
  have hdouble_nat :
      (∑ v₀ ∈ B, ordPairs H B (E v₀)) = ∑ w ∈ D, (B.filter (H.Adj w)).card ^ 2 := by
    have h1 : ∀ v₀ : W, ordPairs H B (E v₀) =
        ∑ w ∈ D, if H.Adj v₀ w then (B.filter (H.Adj w)).card else 0 := by
      intro v₀
      rw [ordPairs_eq_sum_deg_right, Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h2 : (∑ v₀ ∈ B, if H.Adj v₀ w then (B.filter (H.Adj w)).card else 0) =
        (∑ v₀ ∈ B, if H.Adj w v₀ then 1 else 0) * (B.filter (H.Adj w)).card := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v₀ _ => ?_
      rw [H.adj_comm]
      split_ifs <;> simp
    rw [h2, ← Finset.card_filter, sq]
  have hdeg_sq_sum :
      2 * (∑ w ∈ D, (((B.filter (H.Adj w)).card : ℝ) ^ 2)) ≤
        (2 * nR - 2 * aR + bR) * M - (2 * nR - bR - aR) * bR * (nR - aR) := by
    have hpt : ∀ w ∈ D,
        2 * (((B.filter (H.Adj w)).card : ℝ) ^ 2) ≤
          (2 * nR - 2 * aR + bR) * ((B.filter (H.Adj w)).card : ℝ) - bR * (nR - aR) := by
      intro w hw
      let dw : ℝ := ((B.filter (H.Adj w)).card : ℝ)
      have hlo : nR - aR ≤ dw := by
        have hcast : (((n - A_card : ℕ) : ℝ)) ≤ dw := by
          dsimp only [dw]
          exact_mod_cast hD_lo w hw
        rw [Nat.cast_sub hA_lt.le] at hcast
        exact hcast
      have hhi : 2 * dw ≤ bR := by
        dsimp only [dw, bR]
        exact_mod_cast hD_hi w hw
      have hprod : 0 ≤ (dw - (nR - aR)) * (bR - 2 * dw) :=
        mul_nonneg (by linarith) (by linarith)
      linarith [show (dw - (nR - aR)) * (bR - 2 * dw) =
        (2 * nR - 2 * aR + bR) * dw - bR * (nR - aR) - 2 * dw ^ 2 by ring]
    calc
      2 * (∑ w ∈ D, (((B.filter (H.Adj w)).card : ℝ) ^ 2))
        = ∑ w ∈ D, 2 * (((B.filter (H.Adj w)).card : ℝ) ^ 2) := Finset.mul_sum _ _ _
      _ ≤ ∑ w ∈ D, ((2 * nR - 2 * aR + bR) * ((B.filter (H.Adj w)).card : ℝ) - bR * (nR - aR)) :=
            Finset.sum_le_sum hpt
      _ = (2 * nR - 2 * aR + bR) * (∑ w ∈ D, ((B.filter (H.Adj w)).card : ℝ)) -
            (D.card : ℝ) * (bR * (nR - aR)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ = (2 * nR - 2 * aR + bR) * M - (2 * nR - bR - aR) * bR * (nR - aR) := by
            rw [hsum_degD, hD_real]
            ring
  have hdouble_real :
      4 * (∑ v₀ ∈ B, (ordPairs H B (E v₀) : ℝ)) ≤
        2 * ((2 * nR - 2 * aR + bR) * M - (2 * nR - bR - aR) * bR * (nR - aR)) := by
    have hcast : (∑ v₀ ∈ B, (ordPairs H B (E v₀) : ℝ)) =
        ∑ w ∈ D, (((B.filter (H.Adj w)).card : ℝ) ^ 2) := by
      exact_mod_cast hdouble_nat
    linarith
  -- Combine into 4 * bR^2 * halfWeight H (μ_cand v_min) ≤ 2 * bR^2 * aR * (nR - aR)
  have hsum_split :
      (∑ v₀ ∈ B, (4 * (nR - aR) * (bR - aR) +
          (nR - bR - eR v₀) * (nR + bR + 3 * eR v₀) +
          4 * (ordPairs H B (E v₀) : ℝ))) =
        bR * (4 * (nR - aR) * (bR - aR)) +
        (∑ v₀ ∈ B, (nR - bR - eR v₀) * (nR + bR + 3 * eR v₀)) +
        4 * (∑ v₀ ∈ B, (ordPairs H B (E v₀) : ℝ)) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_const, nsmul_eq_mul]
    dsimp only [bR]
    ring
  have h4b2 :
      4 * bR ^ 2 * halfWeight H (μ_cand v_min) ≤
        4 * bR ^ 2 * (nR - aR) * (bR - aR) +
        (bR * (nR - bR) - M) * (bR * (nR + bR) + 3 * M) +
        2 * bR * ((2 * nR - 2 * aR + bR) * M - (2 * nR - bR - aR) * bR * (nR - aR)) := by
    have hmul := mul_le_mul_of_nonneg_left hmin_sum hbR_pos.le
    rw [hsum_split] at hmul
    have h4deg_bR := mul_le_mul_of_nonneg_left hdouble_real hbR_pos.le
    linarith [show bR * (4 * bR * halfWeight H (μ_cand v_min)) =
        4 * bR ^ 2 * halfWeight H (μ_cand v_min) by ring,
      show bR * (bR * (4 * (nR - aR) * (bR - aR))) =
        4 * bR ^ 2 * (nR - aR) * (bR - aR) by ring]
  -- Master division-free polynomial identity
  set u : ℝ := bR * (2 * nR - bR - aR) - 2 * M
  have hba : 0 ≤ bR - aR := by
    have : (A_card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hAB_card
    linarith
  have h21 : 0 ≤ 21 * aR + 3 * bR - 16 * nR := by
    have h4a : 3 * (n : ℝ) ≤ 4 * (A_card : ℝ) := by exact_mod_cast hα_lo
    linarith
  have hmaster_ident :
      4 * (2 * bR ^ 2 * aR * (nR - aR) -
        (4 * bR ^ 2 * (nR - aR) * (bR - aR) +
          (bR * (nR - bR) - M) * (bR * (nR + bR) + 3 * M) +
          2 * bR * ((2 * nR - 2 * aR + bR) * M - (2 * nR - bR - aR) * bR * (nR - aR)))) =
      u * (3 * u + 2 * bR * (bR - aR)) + bR ^ 2 * (bR - aR) * (21 * aR + 3 * bR - 16 * nR) := by
    change 4 * _ =
      (bR * (2 * nR - bR - aR) - 2 * M) *
        (3 * (bR * (2 * nR - bR - aR) - 2 * M) + 2 * bR * (bR - aR)) + _
    ring
  have hmaster_nonneg :
      0 ≤ u * (3 * u + 2 * bR * (bR - aR)) +
        bR ^ 2 * (bR - aR) * (21 * aR + 3 * bR - 16 * nR) := by
    have ht1 : 0 ≤ 3 * u + 2 * bR * (bR - aR) := by
      have : 0 ≤ 2 * bR * (bR - aR) := mul_nonneg (by positivity) hba
      linarith
    have hp1_nonneg : 0 ≤ u * (3 * u + 2 * bR * (bR - aR)) := mul_nonneg hu_nonneg ht1
    have hp2_nonneg : 0 ≤ bR ^ 2 * (bR - aR) * (21 * aR + 3 * bR - 16 * nR) :=
      mul_nonneg (mul_nonneg (sq_nonneg bR) hba) h21
    linarith
  have h4b2_le : 4 * bR ^ 2 * halfWeight H (μ_cand v_min) ≤ 2 * bR ^ 2 * aR * (nR - aR) := by
    linarith
  have hbR2_pos : 0 < bR ^ 2 := sq_pos_of_pos hbR_pos
  refine ⟨μ_cand v_min, (hcand v_min hv_min_mem).1, ?_⟩
  nlinarith

open Classical in
/-- Core even-order Razborov Theorem 3.6 bound: on `H` of even order `2 * n` with
`A_card = indepNum H < n` and `4 * A_card ≥ 3 * n`, there exists `IsHalf μ'` with
`2 * halfWeight H μ' ≤ A_card * (n - A_card)`. -/
private lemma exists_isHalf_even_of_large_indepNum {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hH : H.CliqueFree 3) (n : ℕ) (hW : Fintype.card W = 2 * n)
    (hα_lo : 4 * indepNum H ≥ 3 * n) (hA_lt : indepNum H < n) :
    ∃ μ' : W → ℝ, IsHalf μ' ∧
      2 * halfWeight H μ' ≤ (indepNum H : ℝ) * ((n : ℝ) - (indepNum H : ℝ)) := by
  set A_card : ℕ := indepNum H
  rcases exists_isIndepFinset_card_eq_indepNum H with ⟨A, hA_indep, hA_card⟩
  have hA_card' : A.card = A_card := hA_card
  rcases exists_greedy_superset H A hA_indep n (n - A_card) (hA_card' ▸ hA_lt.le) with
    ⟨B, hAB, hBn, hB_pairs, hB_stop⟩
  rw [hA_card'] at hB_pairs
  have hAB_card : A_card ≤ B.card := hA_card' ▸ Finset.card_le_card hAB
  rcases hB_stop with hB_eq_n | hB_deg_gt
  · -- Subcase A: B.card = n
    have h2B : 2 * B.card = Fintype.card W := by omega
    rcases isHalf_of_finset_even H B h2B with ⟨hHalf, hWeight⟩
    rw [← ordPairs_cast H B B] at hWeight
    have hB_pairs' : ordPairs H B B ≤ 2 * (n - A_card) * (n - A_card) := by
      simpa [hB_eq_n] using hB_pairs
    set nR : ℝ := (n : ℝ)
    set aR : ℝ := (A_card : ℝ)
    have hcast : (ordPairs H B B : ℝ) ≤ 2 * (nR - aR) * (nR - aR) := by
      have h1 : (ordPairs H B B : ℝ) ≤ ((2 * (n - A_card) * (n - A_card) : ℕ) : ℝ) := by
        exact_mod_cast hB_pairs'
      push_cast [Nat.cast_sub hA_lt.le] at h1
      exact h1
    have hna : 0 ≤ nR - aR := by
      have : (A_card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hA_lt.le
      linarith
    have h3a : 0 ≤ 3 * aR - 2 * nR := by
      have h4a : 3 * (n : ℝ) ≤ 4 * (A_card : ℝ) := by exact_mod_cast hα_lo
      linarith
    have hprod : 0 ≤ (nR - aR) * (3 * aR - 2 * nR) := mul_nonneg hna h3a
    have hident : aR * (nR - aR) - 2 * (nR - aR) * (nR - aR) =
        (nR - aR) * (3 * aR - 2 * nR) := by ring
    refine ⟨fun w => if w ∈ B then (1 : ℝ) else 0, hHalf, ?_⟩
    linarith
  · -- Subcase B: B.card < n and ∀ v ∉ B, n - A_card < deg_B(v)
    rcases hB_deg_gt with ⟨hB_lt, hB_deg_gt⟩
    let C : Finset W := (Finset.univ \ B).filter (fun v => B.card < 2 * (B.filter (H.Adj v)).card)
    have hC_indep : IsIndepFinset H C := by
      intro u hu v hv huv
      simp only [C, Finset.mem_filter] at hu hv
      have hdisj : Disjoint (B.filter (H.Adj u)) (B.filter (H.Adj v)) := by
        rw [Finset.disjoint_left]
        intro w hwu hwv
        simp only [Finset.mem_filter] at hwu hwv
        exact not_adj_triple_of_cliqueFree_three hH huv hwu.2 hwv.2
      have hsub : (B.filter (H.Adj u)) ∪ (B.filter (H.Adj v)) ⊆ B :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsum_le : (B.filter (H.Adj u)).card + (B.filter (H.Adj v)).card ≤ B.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub
      omega
    have hC_card : C.card ≤ A_card := card_le_indepNum_of_isIndepFinset hC_indep
    let R : Finset W := (Finset.univ \ B) \ C
    have hcompl_card : (Finset.univ \ B).card = 2 * n - B.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B), Finset.card_univ, hW]
    have hR_card : R.card = 2 * n - B.card - C.card := by
      have hC_sub : C ⊆ Finset.univ \ B := Finset.filter_subset _ _
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC_sub, hcompl_card]
    have hD_target_le : 2 * n - B.card - A_card ≤ R.card := by omega
    rcases Finset.exists_subset_card_eq hD_target_le with ⟨D, hDR, hD_card⟩
    have hD_compl : D ⊆ Finset.univ \ B := hDR.trans Finset.sdiff_subset
    have hBD : Disjoint B D := by
      rw [Finset.disjoint_left]
      intro w hwB hwD
      exact (Finset.mem_sdiff.mp (hD_compl hwD)).2 hwB
    have hD_lo : ∀ w ∈ D, n - A_card ≤ (B.filter (H.Adj w)).card := by
      intro w hwD
      have hw_notB : w ∉ B := (Finset.mem_sdiff.mp (hD_compl hwD)).2
      exact (hB_deg_gt w hw_notB).le
    have hD_hi : ∀ w ∈ D, 2 * (B.filter (H.Adj w)).card ≤ B.card := by
      intro w hwD
      have hwR := Finset.mem_sdiff.mp (hDR hwD)
      have hw_notC : w ∉ C := hwR.2
      have hw_in_sdiff : w ∈ Finset.univ \ B := hwR.1
      by_contra hgt
      exact hw_notC (Finset.mem_filter.mpr ⟨hw_in_sdiff, Nat.lt_of_not_ge hgt⟩)
    by_cases hcase1 : ∃ v₀ ∈ B, n - B.card ≤ (D.filter (H.Adj v₀)).card
    · rcases hcase1 with ⟨v₀, _, hv₀_deg⟩
      exact even_case_subcase_B_case1 H hH n A_card hW hα_lo hA_lt
        B D hBD hAB_card hB_lt hB_pairs hD_hi v₀ hv₀_deg
    · have h_all_lt : ∀ v₀ ∈ B, (D.filter (H.Adj v₀)).card < n - B.card := by
        intro v₀ hv₀
        by_contra hge
        exact hcase1 ⟨v₀, hv₀, Nat.le_of_not_lt hge⟩
      have hB_pos : 0 < B.card := by omega
      exact even_case_subcase_B_case2 H hH n A_card hW hα_lo hA_lt
        B D hBD hAB_card hB_lt hB_pos hD_card hB_pairs hD_lo hD_hi h_all_lt

open Classical in
/-- Easy regime `2 * indepNum G ≥ |V|` (`α ≥ 1/2`): passing to `blowup G 2` yields an exact
zero-weight fractional half on `G`. -/
private lemma exists_isHalf_zero_of_two_mul_indepNum_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hα : 2 * indepNum G ≥ Fintype.card V) :
    ∃ μ : V → ℝ, IsHalf μ ∧ halfWeight G μ = 0 := by
  let n : ℕ := Fintype.card V
  let H : SimpleGraph (V × Fin 2) := blowup G 2
  have hW : Fintype.card (V × Fin 2) = 2 * n := by
    simp [n, Fintype.card_prod, Nat.mul_comm]
  have hindepH : n ≤ indepNum H := by
    rw [indepNum_blowup G 2]
    exact hα
  rcases exists_isIndepFinset_card_eq_indepNum H with ⟨I, hI_indep, hI_card⟩
  rcases Finset.exists_subset_card_eq (hI_card ▸ hindepH) with ⟨S, hSI, hS_card⟩
  have hS_indep : IsIndepFinset H S := isIndepFinset_subset hI_indep hSI
  have h2S : 2 * S.card = Fintype.card (V × Fin 2) := by omega
  rcases isHalf_of_finset_even H S h2S with ⟨hHalf', hWeight'⟩
  rw [← ordPairs_cast H S S, ordPairs_indep_eq_zero hS_indep] at hWeight'
  refine ⟨avgHalf 2 _, isHalf_avgHalf 2 (by decide) _ hHalf', ?_⟩
  rw [halfWeight_avgHalf G 2 _]
  change halfWeight H _ / ((2 : ℝ) ^ 2) = 0
  rw [hWeight']
  norm_num

end LargeAlphaHelpers

/- ## 3. Razborov's Theorem 3.6 (Large Independence Number Regime) -/

/-- Razborov's Theorem 3.6 (polynomial form): for any finite triangle-free graph `G` with
`8 * indepNum G ≥ 3 * Fintype.card V` and `2 * indepNum G ≤ Fintype.card V` (`3/8 ≤ α ≤ 1/2`),
there exists a fractional half `μ` satisfying
`4 * halfWeight G μ ≤ indepNum G * (Fintype.card V - 2 * indepNum G)`. -/
theorem isHalf_le_of_large_indepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (hα_lo : 8 * indepNum G ≥ 3 * Fintype.card V)
    (hα_hi : 2 * indepNum G ≤ Fintype.card V) :
    ∃ μ : V → ℝ, IsHalf μ ∧
      4 * halfWeight G μ ≤
        (indepNum G : ℝ) * ((Fintype.card V : ℝ) - 2 * (indepNum G : ℝ)) := by
  let n : ℕ := Fintype.card V
  rcases eq_or_lt_of_le hα_hi with heq | hlt
  · rcases exists_isHalf_zero_of_two_mul_indepNum_ge G heq.ge with ⟨μ, hμ, hwt0⟩
    refine ⟨μ, hμ, ?_⟩
    have heqR : 2 * (indepNum G : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast heq
    rw [hwt0, ← heqR]
    linarith
  · let H : SimpleGraph (V × Fin 2) := blowup G 2
    have hH : H.CliqueFree 3 := blowup_cliqueFree G 2 hG
    have hW : Fintype.card (V × Fin 2) = 2 * n := by
      simp [n, Fintype.card_prod, Nat.mul_comm]
    have hindepH : indepNum H = 2 * indepNum G := indepNum_blowup G 2
    have h4H : 4 * indepNum H ≥ 3 * n := by omega
    have hltH : indepNum H < n := by omega
    rcases exists_isHalf_even_of_large_indepNum H hH n hW h4H hltH with ⟨μ', hμ', hwt'⟩
    refine ⟨avgHalf 2 μ', isHalf_avgHalf 2 (by decide) μ' hμ', ?_⟩
    rw [halfWeight_avgHalf G 2 μ']
    change 4 * (halfWeight H μ' / ((2 : ℝ) ^ 2)) ≤ _
    rw [hindepH, Nat.cast_mul, Nat.cast_ofNat] at hwt'
    linarith

/-- Razborov's Theorem 3.6 specialized to `α ≥ 2/5` (`5 * indepNum G ≥ 2 * Fintype.card V`):
every finite triangle-free graph with independence number at least `(2/5) * |V|` admits a
fractional half `μ` satisfying `50 * halfWeight G μ ≤ |V|^2`. -/
theorem exists_isHalf_of_five_mul_indepNum_ge_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (hα : 5 * indepNum G ≥ 2 * Fintype.card V) :
    ∃ μ : V → ℝ, IsHalf μ ∧ 50 * halfWeight G μ ≤ (Fintype.card V : ℝ) ^ 2 := by
  let n : ℕ := Fintype.card V
  by_cases hhalf : 2 * indepNum G ≥ n
  · rcases exists_isHalf_zero_of_two_mul_indepNum_ge G hhalf with ⟨μ, hμ, hwt0⟩
    refine ⟨μ, hμ, ?_⟩
    rw [hwt0, mul_zero]
    exact sq_nonneg _
  · have hα_hi : 2 * indepNum G ≤ n := by omega
    have hα_lo : 8 * indepNum G ≥ 3 * n := by omega
    rcases isHalf_le_of_large_indepNum G hG hα_lo hα_hi with ⟨μ, hμ, hwt⟩
    refine ⟨μ, hμ, ?_⟩
    let k : ℝ := (indepNum G : ℝ)
    let nR : ℝ := (Fintype.card V : ℝ)
    have h5k : 2 * nR ≤ 5 * k := by
      dsimp only [k, nR]
      exact_mod_cast hα
    have hn_nonneg : 0 ≤ nR := Nat.cast_nonneg _
    have h10k : 0 ≤ 10 * k - nR := by linarith
    have hprod : 0 ≤ 2 * (5 * k - 2 * nR) * (10 * k - nR) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h10k
    have hident : 4 * nR ^ 2 - 50 * (k * (nR - 2 * k)) =
        2 * (5 * k - 2 * nR) * (10 * k - nR) := by ring
    linarith

/-- Discrete induced-subgraph corollary of `exists_isHalf_of_five_mul_indepNum_ge_two` via
concavity rounding (`exists_induced_set_le_halfWeight`). -/
theorem exists_induced_set_of_five_mul_indepNum_ge_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (hα : 5 * indepNum G ≥ 2 * Fintype.card V) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  rcases exists_isHalf_of_five_mul_indepNum_ge_two G hG hα with ⟨μ, hμ, hwt⟩
  rcases exists_induced_set_le_halfWeight G μ hμ with ⟨V', hcard, hedge⟩
  have h50R : (50 : ℝ) * ((G.induce V').edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    linarith
  exact ⟨V', hcard, by exact_mod_cast h50R⟩

end Erdos128
