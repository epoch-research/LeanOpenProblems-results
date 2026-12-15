import Submission.Basic

/-!
# Erdős Problem 128 — Razborov Theorem 4.3 (`α(G) ≥ 2n/5`)
-/

set_option linter.style.openClassical false

open scoped BigOperators Classical

namespace Erdos128

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-
## Part 1: Reusable `natCrossEdges`, Mantel, and Multi-Part `twoQuadWeight` Lemmas
-/

omit [Fintype V] [DecidableEq V] in
/-- The number of ordered adjacent pairs `(x, y) ∈ X × Y`. -/
def natCrossEdges (X Y : Finset V) : ℕ :=
  ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem natCrossEdges_comm (X Y : Finset V) :
    natCrossEdges G X Y = natCrossEdges G Y X := by
  rw [natCrossEdges, natCrossEdges, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : G.Adj x y
  · simp [h, h.symm]
  · have h' : ¬ G.Adj y x := fun hyx => h hyx.symm
    simp [h, h']

omit [Fintype V] [DecidableEq V] in
theorem natCrossEdges_self (X : Finset V) :
    natCrossEdges G X X = natTwoEdges G X := rfl

theorem natCrossEdges_eq_sum_card_neighborFinset (X Y : Finset V) :
    natCrossEdges G X Y = ∑ x ∈ X, (G.neighborFinset x ∩ Y).card := by
  rw [natCrossEdges]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext y
  simp [SimpleGraph.mem_neighborFinset, and_comm]

theorem natTwoEdges_eq_sum_card_neighborFinset (X : Finset V) :
    natTwoEdges G X = ∑ x ∈ X, (G.neighborFinset x ∩ X).card := by
  rw [← natCrossEdges_self, natCrossEdges_eq_sum_card_neighborFinset]

theorem natCrossEdges_le_card_mul_card (X Y : Finset V) :
    natCrossEdges G X Y ≤ X.card * Y.card := by
  rw [natCrossEdges_eq_sum_card_neighborFinset]
  calc
    (∑ x ∈ X, (G.neighborFinset x ∩ Y).card)
      ≤ ∑ _x ∈ X, Y.card :=
        Finset.sum_le_sum fun x _ => Finset.card_le_card Finset.inter_subset_right
    _ = X.card * Y.card := by simp

omit [Fintype V] [DecidableEq V] in
theorem natCrossEdges_eq_zero_of_isIndepFinset {I X Y : Finset V}
    (hI : IsIndepFinset G I) (hX : X ⊆ I) (hY : Y ⊆ I) :
    natCrossEdges G X Y = 0 := by
  rw [natCrossEdges]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  have h := hI x (hX hx) y (hY hy)
  simp [h]

omit [Fintype V] in
theorem natCrossEdges_union_left {X₁ X₂ Y : Finset V} (hX : Disjoint X₁ X₂) :
    natCrossEdges G (X₁ ∪ X₂) Y = natCrossEdges G X₁ Y + natCrossEdges G X₂ Y := by
  simp only [natCrossEdges, Finset.sum_union hX]

omit [Fintype V] in
theorem natCrossEdges_union_right {X Y₁ Y₂ : Finset V} (hY : Disjoint Y₁ Y₂) :
    natCrossEdges G X (Y₁ ∪ Y₂) = natCrossEdges G X Y₁ + natCrossEdges G X Y₂ := by
  rw [natCrossEdges_comm G X (Y₁ ∪ Y₂), natCrossEdges_union_left G hY,
    natCrossEdges_comm G Y₁ X, natCrossEdges_comm G Y₂ X]

omit [Fintype V] in
theorem natTwoEdges_union {X Y : Finset V} (hXY : Disjoint X Y) :
    natTwoEdges G (X ∪ Y) =
      natTwoEdges G X + natTwoEdges G Y + 2 * natCrossEdges G X Y := by
  rw [← natCrossEdges_self, natCrossEdges_union_left G hXY,
    natCrossEdges_union_right G hXY, natCrossEdges_union_right G hXY,
    natCrossEdges_self, natCrossEdges_self, natCrossEdges_comm G Y X]
  omega

/-- Mantel's theorem on any finset `S : Finset V`: in a triangle-free graph,
`2 * natTwoEdges G S ≤ S.card ^ 2` (i.e. `4 * |E(G[S])| ≤ |S|^2`). -/
theorem two_mul_natTwoEdges_le_card_sq (hG : G.CliqueFree 3) (S : Finset V) :
    2 * natTwoEdges G S ≤ S.card ^ 2 := by
  obtain ⟨I, hIS, hI_indep, hI_max⟩ := exists_max_indep_subset G S
  let J := S \ I
  have hdisj : Disjoint I J := Finset.disjoint_sdiff
  have hunion : I ∪ J = S := Finset.union_sdiff_of_subset hIS
  have hcard : S.card = I.card + J.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h_sum_split :
      natTwoEdges G S =
        (∑ u ∈ I, (G.neighborFinset u ∩ S).card) +
        (∑ u ∈ J, (G.neighborFinset u ∩ S).card) := by
    rw [natTwoEdges_eq_sum_card_neighborFinset, ← hunion, Finset.sum_union hdisj]
  have h_sum_I : (∑ u ∈ I, (G.neighborFinset u ∩ S).card) ≤ I.card * J.card := by
    calc
      (∑ u ∈ I, (G.neighborFinset u ∩ S).card)
        ≤ ∑ _u ∈ I, J.card := by
          refine Finset.sum_le_sum fun u hu => Finset.card_le_card ?_
          intro v hv
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
          simp only [J, Finset.mem_sdiff]
          exact ⟨hv.2, fun hvI => hI_indep u hu v hvI hv.1⟩
      _ = I.card * J.card := by simp
  have h_sum_J : (∑ u ∈ J, (G.neighborFinset u ∩ S).card) ≤ J.card * I.card := by
    calc
      (∑ u ∈ J, (G.neighborFinset u ∩ S).card)
        ≤ ∑ _u ∈ J, I.card :=
          Finset.sum_le_sum fun u _ => card_neighborFinset_inter_le_of_max_indep G hG hI_max u
      _ = J.card * I.card := by simp
  have h_edges : natTwoEdges G S ≤ 2 * I.card * J.card := by
    linarith [h_sum_split, h_sum_I, h_sum_J]
  have h_amgm : 4 * I.card * J.card ≤ (I.card + J.card) ^ 2 := by
    have h_int : (0 : ℤ) ≤ ((I.card : ℤ) - (J.card : ℤ)) ^ 2 := sq_nonneg _
    have h_int2 : 4 * (I.card : ℤ) * (J.card : ℤ) ≤ ((I.card : ℤ) + (J.card : ℤ)) ^ 2 := by
      linarith
    exact_mod_cast h_int2
  rw [hcard]
  linarith

/-- Bilinear evaluation of indicator weights against adjacency. -/
theorem sum_adj_ite_mul_ite (X Y : Finset V) (wX wY : ℝ) :
    (∑ u : V, ∑ v : V,
      if G.Adj u v then (if u ∈ X then wX else 0) * (if v ∈ Y then wY else 0) else 0) =
    wX * wY * (natCrossEdges G X Y : ℝ) := by
  have h1 : ∀ u : V,
      (∑ v : V,
        if G.Adj u v then (if u ∈ X then wX else 0) * (if v ∈ Y then wY else 0) else 0) =
      if u ∈ X then ∑ v ∈ Y, if G.Adj u v then wX * wY else 0 else 0 := by
    intro u
    by_cases hu : u ∈ X
    · simp only [hu, ↓reduceIte]
      have hinner : ∀ v : V,
          (if G.Adj u v then wX * (if v ∈ Y then wY else 0) else 0) =
          if v ∈ Y then (if G.Adj u v then wX * wY else 0) else 0 := by
        intro v; split_ifs <;> ring
      simp_rw [hinner]
      rw [← Finset.sum_filter, Finset.filter_univ_mem]
    · simp [hu]
  rw [Finset.sum_congr rfl fun u _ => h1 u, ← Finset.sum_filter, Finset.filter_univ_mem]
  have h2 :
      (∑ u ∈ X, ∑ v ∈ Y, if G.Adj u v then wX * wY else 0) =
      ∑ u ∈ X, ∑ v ∈ Y, (wX * wY) * (if G.Adj u v then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [h2]
  simp_rw [← Finset.mul_sum]
  rw [natCrossEdges]
  push_cast
  rfl

omit [Fintype V] in
/-- 2-part weight function taking value `wX` on `X`, `wY` on `Y`, and `0` elsewhere. -/
def twoPartWeight (X Y : Finset V) (wX wY : ℝ) (v : V) : ℝ :=
  if v ∈ X then wX else if v ∈ Y then wY else 0

omit [Fintype V] in
theorem twoPartWeight_eq_add {X Y : Finset V} (hXY : Disjoint X Y) (wX wY : ℝ) (v : V) :
    twoPartWeight X Y wX wY v =
      (if v ∈ X then wX else 0) + (if v ∈ Y then wY else 0) := by
  dsimp [twoPartWeight]
  by_cases hvX : v ∈ X
  · have hvY : v ∉ Y := Finset.disjoint_left.mp hXY hvX
    simp [hvX, hvY]
  · simp [hvX]

omit [Fintype V] in
theorem twoPartWeight_nonneg {X Y : Finset V} {wX wY : ℝ}
    (hwX : 0 ≤ wX) (hwY : 0 ≤ wY) (v : V) :
    0 ≤ twoPartWeight X Y wX wY v := by
  dsimp [twoPartWeight]
  split_ifs <;> linarith

omit [Fintype V] in
theorem twoPartWeight_le_one {X Y : Finset V} {wX wY : ℝ}
    (hwX : wX ≤ 1) (hwY : wY ≤ 1) (v : V) :
    twoPartWeight X Y wX wY v ≤ 1 := by
  dsimp [twoPartWeight]
  split_ifs <;> linarith

theorem sum_twoPartWeight {X Y : Finset V} (hXY : Disjoint X Y) (wX wY : ℝ) :
    (∑ v : V, twoPartWeight X Y wX wY v) = wX * (X.card : ℝ) + wY * (Y.card : ℝ) := by
  simp_rw [twoPartWeight_eq_add hXY]
  rw [Finset.sum_add_distrib]
  simp [mul_comm]

theorem twoQuadWeight_twoPartWeight {X Y : Finset V} (hXY : Disjoint X Y) (wX wY : ℝ) :
    twoQuadWeight G (twoPartWeight X Y wX wY) =
      wX ^ 2 * (natTwoEdges G X : ℝ) + wY ^ 2 * (natTwoEdges G Y : ℝ) +
      2 * wX * wY * (natCrossEdges G X Y : ℝ) := by
  rw [twoQuadWeight]
  simp_rw [twoPartWeight_eq_add hXY]
  have hpt : ∀ u v : V,
      (if G.Adj u v then
        ((if u ∈ X then wX else 0) + (if u ∈ Y then wY else 0)) *
        ((if v ∈ X then wX else 0) + (if v ∈ Y then wY else 0)) else 0) =
      (if G.Adj u v then (if u ∈ X then wX else 0) * (if v ∈ X then wX else 0) else 0) +
      (if G.Adj u v then (if u ∈ Y then wY else 0) * (if v ∈ Y then wY else 0) else 0) +
      (if G.Adj u v then (if u ∈ X then wX else 0) * (if v ∈ Y then wY else 0) else 0) +
      (if G.Adj u v then (if u ∈ Y then wY else 0) * (if v ∈ X then wX else 0) else 0) := by
    intro u v; split_ifs <;> ring
  simp_rw [hpt, Finset.sum_add_distrib, sum_adj_ite_mul_ite]
  rw [natCrossEdges_self, natCrossEdges_self, natCrossEdges_comm G Y X]
  ring

omit [Fintype V] in
/-- 3-part weight function taking value `wX` on `X`, `wY` on `Y`, `wZ` on `Z`, and `0` elsewhere. -/
def threePartWeight (X Y Z : Finset V) (wX wY wZ : ℝ) (v : V) : ℝ :=
  if v ∈ X then wX else if v ∈ Y then wY else if v ∈ Z then wZ else 0

omit [Fintype V] in
theorem threePartWeight_eq_add {X Y Z : Finset V}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (wX wY wZ : ℝ) (v : V) :
    threePartWeight X Y Z wX wY wZ v =
      (if v ∈ X then wX else 0) + (if v ∈ Y then wY else 0) + (if v ∈ Z then wZ else 0) := by
  dsimp [threePartWeight]
  by_cases hvX : v ∈ X
  · have hvY : v ∉ Y := Finset.disjoint_left.mp hXY hvX
    have hvZ : v ∉ Z := Finset.disjoint_left.mp hXZ hvX
    simp [hvX, hvY, hvZ]
  · by_cases hvY : v ∈ Y
    · have hvZ : v ∉ Z := Finset.disjoint_left.mp hYZ hvY
      simp [hvX, hvY, hvZ]
    · simp [hvX, hvY]

omit [Fintype V] in
theorem threePartWeight_nonneg {X Y Z : Finset V} {wX wY wZ : ℝ}
    (hwX : 0 ≤ wX) (hwY : 0 ≤ wY) (hwZ : 0 ≤ wZ) (v : V) :
    0 ≤ threePartWeight X Y Z wX wY wZ v := by
  dsimp [threePartWeight]
  split_ifs <;> linarith

omit [Fintype V] in
theorem threePartWeight_le_one {X Y Z : Finset V} {wX wY wZ : ℝ}
    (hwX : wX ≤ 1) (hwY : wY ≤ 1) (hwZ : wZ ≤ 1) (v : V) :
    threePartWeight X Y Z wX wY wZ v ≤ 1 := by
  dsimp [threePartWeight]
  split_ifs <;> linarith

theorem sum_threePartWeight {X Y Z : Finset V}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (wX wY wZ : ℝ) :
    (∑ v : V, threePartWeight X Y Z wX wY wZ v) =
      wX * (X.card : ℝ) + wY * (Y.card : ℝ) + wZ * (Z.card : ℝ) := by
  simp_rw [threePartWeight_eq_add hXY hXZ hYZ]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp [mul_comm]

theorem twoQuadWeight_threePartWeight {X Y Z : Finset V}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (wX wY wZ : ℝ) :
    twoQuadWeight G (threePartWeight X Y Z wX wY wZ) =
      wX ^ 2 * (natTwoEdges G X : ℝ) +
      wY ^ 2 * (natTwoEdges G Y : ℝ) +
      wZ ^ 2 * (natTwoEdges G Z : ℝ) +
      2 * wX * wY * (natCrossEdges G X Y : ℝ) +
      2 * wX * wZ * (natCrossEdges G X Z : ℝ) +
      2 * wY * wZ * (natCrossEdges G Y Z : ℝ) := by
  rw [twoQuadWeight]
  simp_rw [threePartWeight_eq_add hXY hXZ hYZ]
  have hpt : ∀ u v : V,
      (if G.Adj u v then
        ((if u ∈ X then wX else 0) + (if u ∈ Y then wY else 0) + (if u ∈ Z then wZ else 0)) *
        ((if v ∈ X then wX else 0) + (if v ∈ Y then wY else 0) + (if v ∈ Z then wZ else 0))
      else 0) =
      (if G.Adj u v then (if u ∈ X then wX else 0) * (if v ∈ X then wX else 0) else 0) +
      (if G.Adj u v then (if u ∈ Y then wY else 0) * (if v ∈ Y then wY else 0) else 0) +
      (if G.Adj u v then (if u ∈ Z then wZ else 0) * (if v ∈ Z then wZ else 0) else 0) +
      (if G.Adj u v then (if u ∈ X then wX else 0) * (if v ∈ Y then wY else 0) else 0) +
      (if G.Adj u v then (if u ∈ Y then wY else 0) * (if v ∈ X then wX else 0) else 0) +
      (if G.Adj u v then (if u ∈ X then wX else 0) * (if v ∈ Z then wZ else 0) else 0) +
      (if G.Adj u v then (if u ∈ Z then wZ else 0) * (if v ∈ X then wX else 0) else 0) +
      (if G.Adj u v then (if u ∈ Y then wY else 0) * (if v ∈ Z then wZ else 0) else 0) +
      (if G.Adj u v then (if u ∈ Z then wZ else 0) * (if v ∈ Y then wY else 0) else 0) := by
    intro u v; split_ifs <;> ring
  simp_rw [hpt, Finset.sum_add_distrib, sum_adj_ite_mul_ite]
  rw [natCrossEdges_self, natCrossEdges_self, natCrossEdges_self,
    natCrossEdges_comm G Y X, natCrossEdges_comm G Z X, natCrossEdges_comm G Z Y]
  ring

/-
## Part 2: Razborov Theorem 4.3 (`α(G) ≥ 2n/5`)
-/

/-- If every vertex in `X` has `2 * |N(u) ∩ B| ≤ |B|`, then `2 * natCrossEdges G B X ≤ |B| * |X|`. -/
theorem two_mul_natCrossEdges_le_of_deg_le (B X : Finset V)
    (hX : ∀ u ∈ X, 2 * (G.neighborFinset u ∩ B).card ≤ B.card) :
    2 * natCrossEdges G B X ≤ B.card * X.card := by
  rw [natCrossEdges_comm G B X, natCrossEdges_eq_sum_card_neighborFinset, Finset.mul_sum]
  calc
    (∑ u ∈ X, 2 * (G.neighborFinset u ∩ B).card)
      ≤ ∑ _u ∈ X, B.card := Finset.sum_le_sum hX
    _ = X.card * B.card := by simp
    _ = B.card * X.card := Nat.mul_comm _ _

/-- Greedy growth from `A`: starting from `B : Finset V` with `a ≤ B.card`, `2 * B.card ≤ n`,
and `natTwoEdges G B ≤ (B.card - a) * (n - 2 * a)`, we can iteratively add low-degree vertices
to obtain `B' : Finset V` with `a ≤ B'.card`, `2 * B'.card ≤ n`, and
`natTwoEdges G B' ≤ (B'.card - a) * (n - 2 * a)` such that either `n ≤ 2 * B'.card + 1` or
`2 * B'.card + 1 < n` and every `v ∉ B'` has `n - 2 * a < 2 * |N(v) ∩ B'|`. -/
theorem exists_greedy_subset_or_min_deg (a : ℕ) (B₀ : Finset V)
    (ha : a ≤ B₀.card) (hB₀_half : 2 * B₀.card ≤ Fintype.card V)
    (hB₀_edges : natTwoEdges G B₀ ≤ (B₀.card - a) * (Fintype.card V - 2 * a)) :
    ∃ B : Finset V,
      a ≤ B.card ∧
      2 * B.card ≤ Fintype.card V ∧
      natTwoEdges G B ≤ (B.card - a) * (Fintype.card V - 2 * a) ∧
      (Fintype.card V ≤ 2 * B.card + 1 ∨
        (2 * B.card + 1 < Fintype.card V ∧
          ∀ v ∉ B, Fintype.card V - 2 * a < 2 * (G.neighborFinset v ∩ B).card)) := by
  suffices h_ind : ∀ k : ℕ, ∀ B : Finset V,
      Fintype.card V - B.card = k →
      a ≤ B.card →
      2 * B.card ≤ Fintype.card V →
      natTwoEdges G B ≤ (B.card - a) * (Fintype.card V - 2 * a) →
      ∃ B' : Finset V,
        a ≤ B'.card ∧
        2 * B'.card ≤ Fintype.card V ∧
        natTwoEdges G B' ≤ (B'.card - a) * (Fintype.card V - 2 * a) ∧
        (Fintype.card V ≤ 2 * B'.card + 1 ∨
          (2 * B'.card + 1 < Fintype.card V ∧
            ∀ v ∉ B', Fintype.card V - 2 * a < 2 * (G.neighborFinset v ∩ B').card)) by
    exact h_ind (Fintype.card V - B₀.card) B₀ rfl ha hB₀_half hB₀_edges
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro B hk haB hB_half hB_edges
    by_cases h_stop : Fintype.card V ≤ 2 * B.card + 1
    · exact ⟨B, haB, hB_half, hB_edges, Or.inl h_stop⟩
    · have h_lt : 2 * B.card + 1 < Fintype.card V := not_le.mp h_stop
      by_cases h_all : ∀ v ∉ B, Fintype.card V - 2 * a < 2 * (G.neighborFinset v ∩ B).card
      · exact ⟨B, haB, hB_half, hB_edges, Or.inr ⟨h_lt, h_all⟩⟩
      · push Not at h_all
        obtain ⟨v, hv_not_B, hv_deg⟩ := h_all
        have hB_lt_n : B.card < Fintype.card V := by omega
        have hk_lt : Fintype.card V - (insert v B).card < k := by
          rw [Finset.card_insert_of_notMem hv_not_B]
          omega
        refine ih (Fintype.card V - (insert v B).card) hk_lt (insert v B) rfl ?_ ?_ ?_
        · rw [Finset.card_insert_of_notMem hv_not_B]; omega
        · rw [Finset.card_insert_of_notMem hv_not_B]; omega
        · rw [natTwoEdges_insert G B hv_not_B, Finset.card_insert_of_notMem hv_not_B]
          have h_sub : B.card + 1 - a = (B.card - a) + 1 := by omega
          rw [h_sub]
          nlinarith

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Cauchy-Schwarz inequality on a finset `B`: `(∑ x ∈ B, f x)^2 ≤ B.card * ∑ x ∈ B, (f x)^2`. -/
theorem sq_sum_le_card_mul_sum_sq (B : Finset V) (f : V → ℝ) :
    (∑ x ∈ B, f x) ^ 2 ≤ (B.card : ℝ) * (∑ x ∈ B, f x ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) f
  simpa using h

/-- Double counting `∑ v₀ ∈ B, natCrossEdges G B (N(v₀) ∩ D) = ∑ u ∈ D, |N(u) ∩ B|^2`. -/
theorem sum_natCrossEdges_neighborFinset_inter_eq_sum_sq (B D : Finset V) :
    (∑ v₀ ∈ B, natCrossEdges G B (G.neighborFinset v₀ ∩ D)) =
      ∑ u ∈ D, (G.neighborFinset u ∩ B).card ^ 2 := by
  have h1 : ∀ v₀ ∈ B,
      natCrossEdges G B (G.neighborFinset v₀ ∩ D) =
        ∑ u ∈ D, if G.Adj v₀ u then (G.neighborFinset u ∩ B).card else 0 := by
    intro v₀ _
    rw [natCrossEdges_comm G B (G.neighborFinset v₀ ∩ D),
      natCrossEdges_eq_sum_card_neighborFinset]
    have h_eq : G.neighborFinset v₀ ∩ D = D.filter (G.Adj v₀) := by
      ext u
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [h_eq, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h2 :
      (∑ v₀ ∈ B, if G.Adj v₀ u then (G.neighborFinset u ∩ B).card else 0) =
      (∑ v₀ ∈ B, if G.Adj u v₀ then 1 else 0) * (G.neighborFinset u ∩ B).card := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v₀ _ => ?_
    by_cases h : G.Adj v₀ u
    · simp [h, h.symm]
    · have h' : ¬ G.Adj u v₀ := fun huv => h huv.symm
      simp [h, h']
  have h3 : (∑ v₀ ∈ B, if G.Adj u v₀ then 1 else 0) = (G.neighborFinset u ∩ B).card := by
    rw [← Finset.card_filter]
    congr 1
    ext v₀
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  rw [h2, h3, sq]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Exact polynomial inequality for Case 2 of Razborov Theorem 4.3. -/
theorem case2_polynomial_ineq (n a b S : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (h5a : 2 * n ≤ 5 * a)
    (hS : 2 * S ≤ b * (n - a - b)) :
    8 * b ^ 2 * (b - a) * (n - 2 * a) +
      16 * b * ((n / 2 - a + b / 2) * S - (n - a - b) * (n / 2 - a) * (b / 2)) +
      4 * b ^ 2 * (n / 2 - b) * (n / 2 + b) +
      4 * b * (n - 4 * b) * S -
      12 * S ^ 2 ≤
    8 * b ^ 2 * a * (n / 2 - a) := by
  let u : ℝ := b - a
  let v : ℝ := b * (n - a - b) - 2 * S
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hb : 0 ≤ b := by linarith
  have hc1 : 0 ≤ 30 * a - 8 * n := by linarith
  have hc2 : 0 ≤ 51 * a - 16 * n := by linarith
  have hc3 : 0 ≤ 3 * a - n := by linarith
  have h_id :
      8 * b ^ 2 * a * (n / 2 - a) -
        (8 * b ^ 2 * (b - a) * (n - 2 * a) +
          16 * b * ((n / 2 - a + b / 2) * S - (n - a - b) * (n / 2 - a) * (b / 2)) +
          4 * b ^ 2 * (n / 2 - b) * (n / 2 + b) +
          4 * b * (n - 4 * b) * S -
          12 * S ^ 2) =
      3 * u ^ 4 + u ^ 3 * (30 * a - 8 * n) + u ^ 2 * a * (51 * a - 16 * n) +
        8 * u * a ^ 2 * (3 * a - n) + 2 * b * u * v + 3 * v ^ 2 := by
    dsimp [u, v]
    ring
  have h_nonneg :
      0 ≤ 3 * u ^ 4 + u ^ 3 * (30 * a - 8 * n) + u ^ 2 * a * (51 * a - 16 * n) +
        8 * u * a ^ 2 * (3 * a - n) + 2 * b * u * v + 3 * v ^ 2 := by
    positivity
  linarith

/-- Case 1 of Razborov Theorem 4.3: if there exists `v₀ ∈ B` with `|N(v₀) ∩ D| ≥ n / 2 - |B|`,
the 2-part weight on `(B, N(v₀) ∩ D)` yields the desired sparse half-sized induced subgraph. -/
theorem regime_two_fifths_case1 (hG : G.CliqueFree 3)
    {a : ℕ} (ha5 : 2 * Fintype.card V ≤ 5 * a) (ha_lt : 2 * a < Fintype.card V)
    {B D : Finset V} (hBD : Disjoint B D)
    (hab : a ≤ B.card) (hB_lt : 2 * B.card < Fintype.card V)
    (hB_edges : natTwoEdges G B ≤ (B.card - a) * (Fintype.card V - 2 * a))
    (hD_deg_le : ∀ u ∈ D, 2 * (G.neighborFinset u ∩ B).card ≤ B.card)
    {v₀ : V}
    (hE_ge : (Fintype.card V : ℝ) / 2 - (B.card : ℝ) ≤
      ((G.neighborFinset v₀ ∩ D).card : ℝ)) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  let E := G.neighborFinset v₀ ∩ D
  let n : ℝ := (Fintype.card V : ℝ)
  let ar : ℝ := (a : ℝ)
  let b : ℝ := (B.card : ℝ)
  let e : ℝ := (E.card : ℝ)
  have h2b_lt : 2 * b < n := by dsimp [b, n]; exact_mod_cast hB_lt
  have h_diff_pos : 0 < n / 2 - b := by linarith
  have he_ge : n / 2 - b ≤ e := hE_ge
  have he_pos : 0 < e := lt_of_lt_of_le h_diff_pos he_ge
  let wY : ℝ := (n / 2 - b) / e
  have hwY0 : 0 ≤ wY := div_nonneg (le_of_lt h_diff_pos) (le_of_lt he_pos)
  have hwY1 : wY ≤ 1 := div_le_one_of_le₀ he_ge (le_of_lt he_pos)
  have hwYe : wY * e = n / 2 - b := div_mul_cancel₀ (n / 2 - b) (ne_of_gt he_pos)
  have hBE : Disjoint B E := hBD.mono_right Finset.inter_subset_right
  let μ : V → ℝ := twoPartWeight B E 1 wY
  have h0 : ∀ v, 0 ≤ μ v := twoPartWeight_nonneg (by norm_num) hwY0
  have h1 : ∀ v, μ v ≤ 1 := twoPartWeight_le_one (by norm_num) hwY1
  have hsum : n ≤ 2 * (∑ v : V, μ v) := by
    rw [sum_twoPartWeight hBE 1 wY]
    change n ≤ 2 * (1 * b + wY * e)
    linarith [hwYe]
  have hE_indep : IsIndepFinset G E :=
    (isIndepFinset_neighborFinset G hG v₀).mono G Finset.inter_subset_left
  have hE_edges : natTwoEdges G E = 0 := natTwoEdges_eq_zero_of_isIndepFinset G hE_indep
  have hB_edges_real : (natTwoEdges G B : ℝ) ≤ (b - ar) * (n - 2 * ar) := by
    have h_cast : (natTwoEdges G B : ℝ) ≤
        (((B.card - a : ℕ) * (Fintype.card V - 2 * a : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast hB_edges
    have h2a_le : 2 * a ≤ Fintype.card V := by omega
    rw [Nat.cast_mul, Nat.cast_sub hab, Nat.cast_sub h2a_le, Nat.cast_mul, Nat.cast_ofNat] at h_cast
    exact h_cast
  have hBE_cross : 2 * (natCrossEdges G B E : ℝ) ≤ b * e := by
    have h_nat : 2 * natCrossEdges G B E ≤ B.card * E.card :=
      two_mul_natCrossEdges_le_of_deg_le G B E (fun u hu =>
        hD_deg_le u (Finset.inter_subset_right hu))
    dsimp [b, e]
    exact_mod_cast h_nat
  have hQ_bound : twoQuadWeight G μ ≤ (b - ar) * (n - 2 * ar) + b * (n / 2 - b) := by
    rw [twoQuadWeight_twoPartWeight G hBE 1 wY, hE_edges]
    simp only [Nat.cast_zero, mul_zero, add_zero, one_pow, one_mul]
    have h_cross_wY : 2 * wY * (natCrossEdges G B E : ℝ) ≤ b * (n / 2 - b) := by
      calc
        2 * wY * (natCrossEdges G B E : ℝ)
          = wY * (2 * (natCrossEdges G B E : ℝ)) := by ring
        _ ≤ wY * (b * e) := mul_le_mul_of_nonneg_left hBE_cross hwY0
        _ = b * (wY * e) := by ring
        _ = b * (n / 2 - b) := by rw [hwYe]
    linarith
  have hab_real : ar ≤ b := by dsimp [ar, b]; exact_mod_cast hab
  have ha5_real : 2 * n ≤ 5 * ar := by dsimp [n, ar]; exact_mod_cast ha5
  have hn_nonneg : 0 ≤ n := Nat.cast_nonneg _
  have h_step1 : (b - ar) * (n - 2 * ar) + b * (n / 2 - b) ≤ ar * (n / 2 - ar) := by
    have h_id : ar * (n / 2 - ar) - ((b - ar) * (n - 2 * ar) + b * (n / 2 - b)) =
        (b - ar) ^ 2 + (b - ar) * (4 * ar - 3 * n / 2) := by ring
    have h_nonneg : 0 ≤ (b - ar) ^ 2 + (b - ar) * (4 * ar - 3 * n / 2) := by nlinarith
    linarith
  have h_step2 : 25 * (ar * (n / 2 - ar)) ≤ n ^ 2 := by
    have h_id : n ^ 2 - 25 * (ar * (n / 2 - ar)) = (5 * ar - 2 * n) * (5 * ar - n / 2) := by ring
    have h_nonneg : 0 ≤ (5 * ar - 2 * n) * (5 * ar - n / 2) := by nlinarith
    linarith
  have hQ : 25 * twoQuadWeight G μ ≤ n ^ 2 := by linarith
  exact exists_sparse_half_of_twoQuadWeight G μ h0 h1 hsum hQ

/-- Pointwise bound on the 3-part weight function in Case 2 of Razborov Theorem 4.3. -/
theorem threePartWeight_case2_bound (hG : G.CliqueFree 3)
    {a : ℕ} (ha_lt : 2 * a < Fintype.card V)
    {B D : Finset V} (hBD : Disjoint B D)
    (hab : a ≤ B.card)
    (hB_edges : natTwoEdges G B ≤ (B.card - a) * (Fintype.card V - 2 * a))
    (hD_card : D.card = Fintype.card V - a - B.card)
    (hD_deg_le : ∀ u ∈ D, 2 * (G.neighborFinset u ∩ B).card ≤ B.card)
    (v₀ : V)
    (hE_lt : ((G.neighborFinset v₀ ∩ D).card : ℝ) <
      (Fintype.card V : ℝ) / 2 - (B.card : ℝ)) :
    let E := G.neighborFinset v₀ ∩ D
    let F := D \ E
    let p : ℝ := ((Fintype.card V : ℝ) / 2 - (B.card : ℝ) - (E.card : ℝ)) / (F.card : ℝ)
    let μ : V → ℝ := threePartWeight B E F 1 1 p
    (∀ v, 0 ≤ μ v) ∧
    (∀ v, μ v ≤ 1) ∧
    (Fintype.card V : ℝ) ≤ 2 * (∑ v : V, μ v) ∧
    twoQuadWeight G μ ≤
      ((B.card : ℝ) - (a : ℝ)) * ((Fintype.card V : ℝ) - 2 * (a : ℝ)) +
      2 * (natCrossEdges G B E : ℝ) +
      (((Fintype.card V : ℝ) / 2 - (B.card : ℝ)) * ((Fintype.card V : ℝ) / 2 + (B.card : ℝ)) +
        ((Fintype.card V : ℝ) - 4 * (B.card : ℝ)) * (E.card : ℝ) -
        3 * (E.card : ℝ) ^ 2) / 2 := by
  intro E F p μ
  let n : ℝ := (Fintype.card V : ℝ)
  let ar : ℝ := (a : ℝ)
  let b : ℝ := (B.card : ℝ)
  let e : ℝ := (E.card : ℝ)
  let f : ℝ := (F.card : ℝ)
  have hEF_disj : Disjoint E F := Finset.disjoint_sdiff
  have hEF_union : E ∪ F = D := Finset.union_sdiff_of_subset Finset.inter_subset_right
  have hBE : Disjoint B E := hBD.mono_right Finset.inter_subset_right
  have hBF : Disjoint B F := hBD.mono_right Finset.sdiff_subset
  have hEF_card : e + f = n - ar - b := by
    have h_nat : E.card + F.card = D.card := by
      rw [← Finset.card_union_of_disjoint hEF_disj, hEF_union]
    have h_ab_le : a + B.card ≤ Fintype.card V := by
      have he_nonneg : (0 : ℝ) ≤ (E.card : ℝ) := Nat.cast_nonneg _
      have h2b_real : 2 * (B.card : ℝ) < (Fintype.card V : ℝ) := by linarith [hE_lt]
      have h2b_nat : 2 * B.card < Fintype.card V := by exact_mod_cast h2b_real
      omega
    have hD_real : (D.card : ℝ) = n - ar - b := by
      have h_sub : Fintype.card V - a - B.card = Fintype.card V - (a + B.card) := Nat.sub_sub _ _ _
      rw [hD_card, h_sub, Nat.cast_sub h_ab_le, Nat.cast_add]
      change (Fintype.card V : ℝ) - (ar + b) = n - ar - b
      ring
    have h_cast : (E.card : ℝ) + (F.card : ℝ) = (D.card : ℝ) := by exact_mod_cast h_nat
    linarith
  have h2a_lt : 2 * ar < n := by dsimp [ar, n]; exact_mod_cast ha_lt
  have he_lt : e < n / 2 - b := hE_lt
  have hf_pos : 0 < f := by linarith
  have hp_num_pos : 0 < n / 2 - b - e := by linarith
  have hp0 : 0 ≤ p := div_nonneg (le_of_lt hp_num_pos) (le_of_lt hf_pos)
  have hp1 : p ≤ 1 := div_le_one_of_le₀ (by linarith) (le_of_lt hf_pos)
  have hpf : p * f = n / 2 - b - e := div_mul_cancel₀ (n / 2 - b - e) (ne_of_gt hf_pos)
  refine ⟨threePartWeight_nonneg (by norm_num) (by norm_num) hp0,
    threePartWeight_le_one (by norm_num) (by norm_num) hp1, ?_, ?_⟩
  · rw [sum_threePartWeight hBE hBF hEF_disj 1 1 p]
    change n ≤ 2 * (1 * b + 1 * e + p * f)
    linarith [hpf]
  · rw [twoQuadWeight_threePartWeight G hBE hBF hEF_disj 1 1 p]
    have hE_indep : IsIndepFinset G E :=
      (isIndepFinset_neighborFinset G hG v₀).mono G Finset.inter_subset_left
    have hE_edges : natTwoEdges G E = 0 := natTwoEdges_eq_zero_of_isIndepFinset G hE_indep
    have hB_edges_real : (natTwoEdges G B : ℝ) ≤ (b - ar) * (n - 2 * ar) := by
      have h_cast : (natTwoEdges G B : ℝ) ≤
          (((B.card - a : ℕ) * (Fintype.card V - 2 * a : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast hB_edges
      have h2a_le : 2 * a ≤ Fintype.card V := by omega
      rw [Nat.cast_mul, Nat.cast_sub hab, Nat.cast_sub h2a_le, Nat.cast_mul, Nat.cast_ofNat] at h_cast
      exact h_cast
    have hF_edges : 2 * (natTwoEdges G F : ℝ) ≤ f ^ 2 := by
      dsimp [f]
      exact_mod_cast two_mul_natTwoEdges_le_card_sq G hG F
    have hBF_cross : 2 * (natCrossEdges G B F : ℝ) ≤ b * f := by
      have h_nat : 2 * natCrossEdges G B F ≤ B.card * F.card :=
        two_mul_natCrossEdges_le_of_deg_le G B F (fun u hu =>
          hD_deg_le u (Finset.sdiff_subset hu))
      dsimp [b, f]
      exact_mod_cast h_nat
    have hEF_cross : (natCrossEdges G E F : ℝ) ≤ e * f := by
      dsimp [e, f]
      exact_mod_cast natCrossEdges_le_card_mul_card G E F
    have h_term_F : p ^ 2 * (natTwoEdges G F : ℝ) ≤ (n / 2 - b - e) ^ 2 / 2 := by
      have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
      have h1 : p ^ 2 * (2 * (natTwoEdges G F : ℝ)) ≤ p ^ 2 * f ^ 2 :=
        mul_le_mul_of_nonneg_left hF_edges hp2
      have h2 : p ^ 2 * f ^ 2 = (n / 2 - b - e) ^ 2 := by
        calc
          p ^ 2 * f ^ 2 = (p * f) ^ 2 := by ring
          _ = (n / 2 - b - e) ^ 2 := by rw [hpf]
      linarith
    have h_term_BF : 2 * 1 * p * (natCrossEdges G B F : ℝ) ≤ b * (n / 2 - b - e) := by
      have h1 : p * (2 * (natCrossEdges G B F : ℝ)) ≤ p * (b * f) :=
        mul_le_mul_of_nonneg_left hBF_cross hp0
      have h2 : p * (b * f) = b * (n / 2 - b - e) := by
        calc
          p * (b * f) = b * (p * f) := by ring
          _ = b * (n / 2 - b - e) := by rw [hpf]
      linarith
    have h_term_EF : 2 * 1 * p * (natCrossEdges G E F : ℝ) ≤ 2 * e * (n / 2 - b - e) := by
      have h1 : (2 * p) * (natCrossEdges G E F : ℝ) ≤ (2 * p) * (e * f) :=
        mul_le_mul_of_nonneg_left hEF_cross (by linarith)
      have h2 : (2 * p) * (e * f) = 2 * e * (n / 2 - b - e) := by
        calc
          (2 * p) * (e * f) = 2 * e * (p * f) := by ring
          _ = 2 * e * (n / 2 - b - e) := by rw [hpf]
      linarith
    rw [hE_edges]
    simp only [Nat.cast_zero, mul_zero, add_zero, one_pow]
    change 1 * (natTwoEdges G B : ℝ) + p ^ 2 * (natTwoEdges G F : ℝ) +
        2 * 1 * 1 * (natCrossEdges G B E : ℝ) + 2 * 1 * p * (natCrossEdges G B F : ℝ) +
        2 * 1 * p * (natCrossEdges G E F : ℝ) ≤
      (b - ar) * (n - 2 * ar) + 2 * (natCrossEdges G B E : ℝ) +
        ((n / 2 - b) * (n / 2 + b) + (n - 4 * b) * e - 3 * e ^ 2) / 2
    linarith

/-- Case 2 of Razborov Theorem 4.3: if every `v₀ ∈ B` has `|N(v₀) ∩ D| < n / 2 - |B|`,
averaging the 3-part weights over `v₀ ∈ B` yields the desired sparse half-sized induced subgraph. -/
theorem regime_two_fifths_case2 (hG : G.CliqueFree 3)
    {a : ℕ} (ha5 : 2 * Fintype.card V ≤ 5 * a) (ha_lt : 2 * a < Fintype.card V)
    {B D : Finset V} (hBD : Disjoint B D)
    (hab : a ≤ B.card) (hB_lt : 2 * B.card < Fintype.card V)
    (hB_edges : natTwoEdges G B ≤ (B.card - a) * (Fintype.card V - 2 * a))
    (hD_card : D.card = Fintype.card V - a - B.card)
    (hD_deg_gt : ∀ u ∈ D, Fintype.card V - 2 * a < 2 * (G.neighborFinset u ∩ B).card)
    (hD_deg_le : ∀ u ∈ D, 2 * (G.neighborFinset u ∩ B).card ≤ B.card)
    (hE_lt : ∀ v₀ ∈ B, ((G.neighborFinset v₀ ∩ D).card : ℝ) <
      (Fintype.card V : ℝ) / 2 - (B.card : ℝ)) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  let n : ℝ := (Fintype.card V : ℝ)
  let ar : ℝ := (a : ℝ)
  let b : ℝ := (B.card : ℝ)
  let d : ℝ := (D.card : ℝ)
  let S : ℝ := (natCrossEdges G B D : ℝ)
  let e : V → ℝ := fun v₀ => ((G.neighborFinset v₀ ∩ D).card : ℝ)
  let c : V → ℝ := fun v₀ => (natCrossEdges G B (G.neighborFinset v₀ ∩ D) : ℝ)
  let μ : V → V → ℝ := fun v₀ =>
    let E := G.neighborFinset v₀ ∩ D
    let F := D \ E
    let p : ℝ := (n / 2 - b - (E.card : ℝ)) / (F.card : ℝ)
    threePartWeight B E F 1 1 p
  have ha_pos : 0 < a := by omega
  have hb_pos_nat : 0 < B.card := by omega
  have hB_nonempty : B.Nonempty := Finset.card_pos.mp hb_pos_nat
  have hb_pos : 0 < b := by dsimp [b]; exact_mod_cast hb_pos_nat
  have hd_eq : d = n - ar - b := by
    have h_ab_le : a + B.card ≤ Fintype.card V := by omega
    have h_sub : Fintype.card V - a - B.card = Fintype.card V - (a + B.card) := Nat.sub_sub _ _ _
    change (D.card : ℝ) = n - ar - b
    rw [hD_card, h_sub, Nat.cast_sub h_ab_le, Nat.cast_add]
    change (Fintype.card V : ℝ) - (ar + b) = n - ar - b
    ring
  have h_sum_e : (∑ v₀ ∈ B, e v₀) = S := by
    dsimp [e, S]
    rw [natCrossEdges_eq_sum_card_neighborFinset G B D]
    push_cast
    rfl
  have h2S_le : 2 * S ≤ b * (n - ar - b) := by
    have h_nat : 2 * natCrossEdges G B D ≤ B.card * D.card :=
      two_mul_natCrossEdges_le_of_deg_le G B D hD_deg_le
    have h_real : 2 * S ≤ b * d := by dsimp [S, b, d]; exact_mod_cast h_nat
    rw [hd_eq] at h_real
    exact h_real
  have h_cs : S ^ 2 ≤ b * (∑ v₀ ∈ B, e v₀ ^ 2) := by
    rw [← h_sum_e]
    exact sq_sum_le_card_mul_sum_sq B e
  have h_sum_c :
      (∑ v₀ ∈ B, c v₀) ≤ (n / 2 - ar + b / 2) * S - (n - ar - b) * (n / 2 - ar) * (b / 2) := by
    have h_dbl : (∑ v₀ ∈ B, c v₀) = ∑ u ∈ D, ((G.neighborFinset u ∩ B).card : ℝ) ^ 2 := by
      dsimp [c]
      have h_nat := sum_natCrossEdges_neighborFinset_inter_eq_sum_sq G B D
      exact_mod_cast h_nat
    rw [h_dbl]
    have h_pt : ∀ u ∈ D,
        ((G.neighborFinset u ∩ B).card : ℝ) ^ 2 ≤
          (n / 2 - ar + b / 2) * ((G.neighborFinset u ∩ B).card : ℝ) -
          (n / 2 - ar) * (b / 2) := by
      intro u hu
      have h_gt_nat := hD_deg_gt u hu
      have h_le_nat := hD_deg_le u hu
      have h2a_le : 2 * a ≤ Fintype.card V := by omega
      have h_gt_real : n - 2 * ar ≤ 2 * ((G.neighborFinset u ∩ B).card : ℝ) := by
        have h_le' : Fintype.card V - 2 * a ≤ 2 * (G.neighborFinset u ∩ B).card := le_of_lt h_gt_nat
        have h_cast : ((Fintype.card V - 2 * a : ℕ) : ℝ) ≤
            (2 * (G.neighborFinset u ∩ B).card : ℕ) := by exact_mod_cast h_le'
        rw [Nat.cast_sub h2a_le, Nat.cast_mul, Nat.cast_ofNat] at h_cast
        simpa [n, ar] using h_cast
      have h_le_real : 2 * ((G.neighborFinset u ∩ B).card : ℝ) ≤ b := by
        dsimp [b]
        exact_mod_cast h_le_nat
      have h_prod :
          0 ≤ (((G.neighborFinset u ∩ B).card : ℝ) - (n / 2 - ar)) *
            (b / 2 - ((G.neighborFinset u ∩ B).card : ℝ)) := by
        nlinarith
      have h_id :
          (n / 2 - ar + b / 2) * ((G.neighborFinset u ∩ B).card : ℝ) -
            (n / 2 - ar) * (b / 2) - ((G.neighborFinset u ∩ B).card : ℝ) ^ 2 =
          (((G.neighborFinset u ∩ B).card : ℝ) - (n / 2 - ar)) *
            (b / 2 - ((G.neighborFinset u ∩ B).card : ℝ)) := by ring
      linarith
    have h_sum_D : (∑ u ∈ D, ((G.neighborFinset u ∩ B).card : ℝ)) = S := by
      dsimp [S]
      rw [natCrossEdges_comm G B D, natCrossEdges_eq_sum_card_neighborFinset G D B]
      push_cast
      rfl
    calc
      (∑ u ∈ D, ((G.neighborFinset u ∩ B).card : ℝ) ^ 2)
        ≤ ∑ u ∈ D, ((n / 2 - ar + b / 2) * ((G.neighborFinset u ∩ B).card : ℝ) -
            (n / 2 - ar) * (b / 2)) := Finset.sum_le_sum h_pt
      _ = (n / 2 - ar + b / 2) * (∑ u ∈ D, ((G.neighborFinset u ∩ B).card : ℝ)) -
            d * (n / 2 - ar) * (b / 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          dsimp [d]
          ring
      _ = (n / 2 - ar + b / 2) * S - (n - ar - b) * (n / 2 - ar) * (b / 2) := by
          rw [h_sum_D, hd_eq]
  have h_sum_Q :
      (∑ v₀ ∈ B, twoQuadWeight G (μ v₀)) ≤
        b * (b - ar) * (n - 2 * ar) +
        2 * (∑ v₀ ∈ B, c v₀) +
        b * (n / 2 - b) * (n / 2 + b) / 2 +
        (n - 4 * b) * S / 2 -
        (3 / 2) * (∑ v₀ ∈ B, e v₀ ^ 2) := by
    have h_pt : ∀ v₀ ∈ B,
        twoQuadWeight G (μ v₀) ≤
          (b - ar) * (n - 2 * ar) + 2 * c v₀ +
          (n / 2 - b) * (n / 2 + b) / 2 + (n - 4 * b) / 2 * e v₀ - (3 / 2) * e v₀ ^ 2 := by
      intro v₀ hv₀
      have h_b := threePartWeight_case2_bound G hG ha_lt hBD hab hB_edges hD_card hD_deg_le
        v₀ (hE_lt v₀ hv₀)
      have hQ_v₀ := h_b.2.2.2
      dsimp [μ, c, e, n, ar, b] at hQ_v₀ ⊢
      linarith
    calc
      (∑ v₀ ∈ B, twoQuadWeight G (μ v₀))
        ≤ ∑ v₀ ∈ B, ((b - ar) * (n - 2 * ar) + 2 * c v₀ +
            (n / 2 - b) * (n / 2 + b) / 2 + (n - 4 * b) / 2 * e v₀ - (3 / 2) * e v₀ ^ 2) :=
          Finset.sum_le_sum h_pt
      _ = b * (b - ar) * (n - 2 * ar) +
            2 * (∑ v₀ ∈ B, c v₀) +
            b * (n / 2 - b) * (n / 2 + b) / 2 +
            (n - 4 * b) * S / 2 -
            (3 / 2) * (∑ v₀ ∈ B, e v₀ ^ 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
            h_sum_e]
          dsimp [b]
          ring
  have h_mul_8b :
      8 * b * (∑ v₀ ∈ B, twoQuadWeight G (μ v₀)) ≤ 8 * b ^ 2 * ar * (n / 2 - ar) := by
    have hab_real : ar ≤ b := by dsimp [ar, b]; exact_mod_cast hab
    have ha5_real : 2 * n ≤ 5 * ar := by dsimp [n, ar]; exact_mod_cast ha5
    have h_poly := case2_polynomial_ineq n ar b S
      (Nat.cast_nonneg a) hab_real ha5_real h2S_le
    nlinarith [h_sum_Q, h_sum_c, h_cs, h_poly, hb_pos]
  have h_25 : 25 * (ar * (n / 2 - ar)) ≤ n ^ 2 := by
    have ha5_real : 2 * n ≤ 5 * ar := by dsimp [n, ar]; exact_mod_cast ha5
    have hn_nonneg : 0 ≤ n := Nat.cast_nonneg _
    have h_id : n ^ 2 - 25 * (ar * (n / 2 - ar)) = (5 * ar - 2 * n) * (5 * ar - n / 2) := by ring
    have h_nonneg : 0 ≤ (5 * ar - 2 * n) * (5 * ar - n / 2) := by nlinarith
    linarith
  have h_sum_25 : (∑ v₀ ∈ B, 25 * twoQuadWeight G (μ v₀)) ≤ ∑ _v₀ ∈ B, n ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    change 25 * (∑ v₀ ∈ B, twoQuadWeight G (μ v₀)) ≤ b * n ^ 2
    nlinarith [h_mul_8b, h_25, hb_pos]
  have h_exists : ∃ v₀ ∈ B, 25 * twoQuadWeight G (μ v₀) ≤ n ^ 2 := by
    by_contra! h_all_gt
    have h_lt := Finset.sum_lt_sum_of_nonempty hB_nonempty h_all_gt
    linarith
  obtain ⟨v₀, hv₀, hv₀_Q⟩ := h_exists
  have h_b := threePartWeight_case2_bound G hG ha_lt hBD hab hB_edges hD_card hD_deg_le
    v₀ (hE_lt v₀ hv₀)
  exact exists_sparse_half_of_twoQuadWeight G (μ v₀) h_b.1 h_b.2.1 h_b.2.2.1 hv₀_Q

/-- Razborov Theorem 4.3 (`α(G) ≥ 2n/5`): in a triangle-free graph `G` with a maximum independent
set `A` satisfying `2 * |V| ≤ 5 * |A|`, there exists an induced subgraph on `V'` with
`2 * |V'| + 1 ≥ |V|` and `50 * |E(G[V'])| ≤ |V|^2`. -/
theorem regime_two_fifths_alpha (hG : G.CliqueFree 3)
    (A : Finset V) (hA_indep : IsIndepFinset G A)
    (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    (hA_card : 2 * Fintype.card V ≤ 5 * A.card) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_cases h_half : Fintype.card V ≤ 2 * A.card
  · exact regime_half_alpha G A hA_indep h_half
  · have ha_lt : 2 * A.card < Fintype.card V := not_le.mp h_half
    have hA_edges : natTwoEdges G A ≤ (A.card - A.card) * (Fintype.card V - 2 * A.card) := by
      rw [natTwoEdges_eq_zero_of_isIndepFinset G hA_indep]
      omega
    obtain ⟨B, hab, hB_half, hB_edges, hB_cases⟩ :=
      exists_greedy_subset_or_min_deg G A.card A le_rfl (le_of_lt ha_lt) hA_edges
    rcases hB_cases with hB_big | ⟨hB_small, hB_min_deg⟩
    · refine ⟨(B : Set V), ?_, ?_⟩
      · rw [Set.ncard_coe_finset]
        exact hB_big
      · have h_two_edges := natTwoEdges_eq_two_mul_ncard_edgeSet G B
        have h1 : 10 * (B.card - A.card) ≤ Fintype.card V := by omega
        have h2 : 5 * (Fintype.card V - 2 * A.card) ≤ Fintype.card V := by omega
        have h_mul :
            (10 * (B.card - A.card)) * (5 * (Fintype.card V - 2 * A.card)) ≤
              Fintype.card V * Fintype.card V :=
          Nat.mul_le_mul h1 h2
        nlinarith
    · have hB_lt : 2 * B.card < Fintype.card V := by omega
      let C := highDegSet G B
      have hC_indep : IsIndepFinset G C := isIndepFinset_high_degree G hG B
      have hC_card : C.card ≤ A.card := hA_max C hC_indep
      have hBC_card : (B ∪ C).card ≤ B.card + A.card := by
        calc
          (B ∪ C).card ≤ B.card + C.card := Finset.card_union_le B C
          _ ≤ B.card + A.card := Nat.add_le_add_left hC_card B.card
      have h_sdiff_card :
          Fintype.card V - A.card - B.card ≤ (Finset.univ \ (B ∪ C)).card := by
        have h_add := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (B ∪ C))
        rw [Finset.card_univ] at h_add
        omega
      obtain ⟨D, hD_sub, hD_card⟩ :=
        Finset.exists_subset_card_eq h_sdiff_card
      have hBD : Disjoint B D := by
        rw [Finset.disjoint_left]
        intro x hxB hxD
        have hx := hD_sub hxD
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hx
        exact hx.1 hxB
      have hD_deg_gt :
          ∀ u ∈ D, Fintype.card V - 2 * A.card < 2 * (G.neighborFinset u ∩ B).card := by
        intro u hu
        have hu' := hD_sub hu
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hu'
        exact hB_min_deg u hu'.1
      have hD_deg_le : ∀ u ∈ D, 2 * (G.neighborFinset u ∩ B).card ≤ B.card := by
        intro u hu
        have hu' := hD_sub hu
        simp only [C, highDegSet, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
          Finset.mem_filter, true_and, not_or, not_and, not_lt] at hu'
        exact hu'.2 hu'.1
      by_cases h_case1 :
          ∃ v₀ ∈ B, (Fintype.card V : ℝ) / 2 - (B.card : ℝ) ≤
            ((G.neighborFinset v₀ ∩ D).card : ℝ)
      · obtain ⟨v₀, _, hv₀⟩ := h_case1
        exact regime_two_fifths_case1 G hG hA_card ha_lt hBD hab hB_lt hB_edges hD_deg_le hv₀
      · push Not at h_case1
        exact regime_two_fifths_case2 G hG hA_card ha_lt hBD hab hB_lt hB_edges
          hD_card hD_deg_gt hD_deg_le h_case1

end Erdos128
