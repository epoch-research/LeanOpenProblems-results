import Submission.GreedyDecomp

/-!
# Multi-Scale Sphere-Cut 8-Colorability Theorem
-/

open SimpleGraph

namespace Erdos74

universe u
variable {U : Type u}

/- ### Basic `ballSet` properties -/

lemma self_subset_ballSet {H : SimpleGraph U} (C : Set U) (R : ℕ) :
    C ⊆ ballSet H C R :=
  fun u hu => ⟨u, hu, Walk.nil, Nat.zero_le R⟩

lemma ballSet_mono_set {H : SimpleGraph U} {C₁ C₂ : Set U} (hC : C₁ ⊆ C₂) (R : ℕ) :
    ballSet H C₁ R ⊆ ballSet H C₂ R := by
  rintro v ⟨u, hu, p, hp⟩
  exact ⟨u, hC hu, p, hp⟩

lemma ballSet_mono_radius {H : SimpleGraph U} (C : Set U) {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) :
    ballSet H C R₁ ⊆ ballSet H C R₂ := by
  rintro v ⟨u, hu, p, hp⟩
  exact ⟨u, hu, p, le_trans hp hR⟩

/-- 1-Lipschitz gap property of `ballSet`: there is no edge between `ballSet H C R` and the
complement of `ballSet H C (R + 1)`. -/
lemma not_adj_of_mem_ballSet_of_notMem_ballSet {H : SimpleGraph U} {C : Set U} {R : ℕ}
    {u v : U} (hu : u ∈ ballSet H C R) (hv : v ∉ ballSet H C (R + 1)) :
    ¬ H.Adj u v := by
  intro hadj
  rcases hu with ⟨c, hc, p, hp⟩
  exact hv ⟨c, hc, p.concat hadj, by simp [Walk.length_concat]; omega⟩

/- ### Growth threshold function `g_bound` -/

/-- The explicit growth threshold function `g(k) = 2 k (25 k^2)^k (2k + 1) + 1`. -/
def g_bound (k : ℕ) : ℕ :=
  2 * k * (25 * k ^ 2) ^ k * (2 * k + 1) + 1

lemma one_le_twentyfive_sq_pow {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    1 ≤ (25 * k ^ 2) ^ m := by
  apply Nat.one_le_pow
  nlinarith

lemma two_mul_lt_g_bound {a : ℕ} (ha : 1 ≤ a) :
    2 * a * (2 * a + 1) < g_bound a := by
  unfold g_bound
  have hpow : 1 ≤ (25 * a ^ 2) ^ a := one_le_twentyfive_sq_pow ha a
  have hle : 2 * a * 1 * (2 * a + 1) ≤ 2 * a * (25 * a ^ 2) ^ a * (2 * a + 1) :=
    Nat.mul_le_mul_right (2 * a + 1) (Nat.mul_le_mul_left (2 * a) hpow)
  nlinarith

lemma bound_lt_g_bound {m k : ℕ} (hm : m ≤ k + 1) :
    2 * m * (25 * m ^ 2) ^ m * (2 * k + 1) < g_bound (k + 1) := by
  unfold g_bound
  have h1 : 2 * m ≤ 2 * (k + 1) := by omega
  have hbase : 25 * m ^ 2 ≤ 25 * (k + 1) ^ 2 := by nlinarith
  have hbase_pos : 1 ≤ 25 * (k + 1) ^ 2 := by nlinarith
  have h2 : (25 * m ^ 2) ^ m ≤ (25 * (k + 1) ^ 2) ^ (k + 1) :=
    le_trans (Nat.pow_le_pow_left hbase m) (Nat.pow_le_pow_right hbase_pos hm)
  have h3 : 2 * k + 1 ≤ 2 * (k + 1) + 1 := by omega
  have h12 : 2 * m * (25 * m ^ 2) ^ m ≤ 2 * (k + 1) * (25 * (k + 1) ^ 2) ^ (k + 1) :=
    Nat.mul_le_mul h1 h2
  have h123 : 2 * m * (25 * m ^ 2) ^ m * (2 * k + 1) ≤
      2 * (k + 1) * (25 * (k + 1) ^ 2) ^ (k + 1) * (2 * (k + 1) + 1) :=
    Nat.mul_le_mul h12 h3
  omega

lemma g_bound_strictMono : StrictMono g_bound := by
  intro a b hab
  unfold g_bound
  have hb : 1 ≤ b := by omega
  have h1 : 2 * a ≤ 2 * b := by omega
  have hbase : 25 * a ^ 2 ≤ 25 * b ^ 2 := by nlinarith
  have hbase_pos : 1 ≤ 25 * b ^ 2 := by nlinarith
  have h2 : (25 * a ^ 2) ^ a ≤ (25 * b ^ 2) ^ b :=
    le_trans (Nat.pow_le_pow_left hbase a) (Nat.pow_le_pow_right hbase_pos (le_of_lt hab))
  have h12 : 2 * a * (25 * a ^ 2) ^ a ≤ 2 * b * (25 * b ^ 2) ^ b :=
    Nat.mul_le_mul h1 h2
  have h12_pos : 1 ≤ 2 * b * (25 * b ^ 2) ^ b := by
    have hp : 1 ≤ (25 * b ^ 2) ^ b := one_le_twentyfive_sq_pow hb b
    nlinarith
  have h3 : 2 * a + 1 < 2 * b + 1 := by omega
  have hlt : 2 * a * (25 * a ^ 2) ^ a * (2 * a + 1) <
      2 * b * (25 * b ^ 2) ^ b * (2 * b + 1) := by
    calc 2 * a * (25 * a ^ 2) ^ a * (2 * a + 1)
      _ ≤ 2 * b * (25 * b ^ 2) ^ b * (2 * a + 1) := Nat.mul_le_mul_right _ h12
      _ < 2 * b * (25 * b ^ 2) ^ b * (2 * b + 1) := Nat.mul_lt_mul_of_pos_left h3 h12_pos
  omega

/- ### Good Centers and No-Jump Bounds in a `GreedyDecomp` -/

variable [DecidableEq U] {H : SimpleGraph U}

/-- An index `j` is a Good Center of `D` if `1 ≤ j < D.r` and `D.ℓ j` jumps by a factor of at least
`4 j (4 j + 1)` over `D.ℓ (j - 1)`. -/
def isGood (D : GreedyDecomp H) (j : ℕ) : Prop :=
  1 ≤ j ∧ j < D.r ∧ 4 * j * (4 * j + 1) * D.ℓ (j - 1) + 3 ≤ D.ℓ j

lemma U_set_card_le_of_pos (D : GreedyDecomp H) {m : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ D.r) :
    (D.U_set m).card ≤ 2 * m * D.ℓ (m - 1) := by
  apply D.U_set_card_le hm (D.ℓ (m - 1))
  intro i hi
  exact D.ℓ_mono (by omega) (by omega)

lemma isGood_girth_bound (D : GreedyDecomp H) {j : ℕ} (hj : isGood D j) :
    2 * ((D.U_set j).card * (2 * (2 * j) + 1)) + 3 ≤ D.ℓ j := by
  rcases hj with ⟨hj_pos, hj_lt, hj_jump⟩
  have hcard : (D.U_set j).card ≤ 2 * j * D.ℓ (j - 1) :=
    U_set_card_le_of_pos D hj_pos (le_of_lt hj_lt)
  have hmul : 2 * ((D.U_set j).card * (2 * (2 * j) + 1)) + 3 ≤
      4 * j * (4 * j + 1) * D.ℓ (j - 1) + 3 := by
    nlinarith
  exact le_trans hmul hj_jump

lemma ell_le_of_no_good (D : GreedyDecomp H) {a m : ℕ} (hm : m ≤ D.r)
    (h_no : ∀ i, a < i → i < m → ¬ isGood D i) :
    ∀ d, a + d < m → D.ℓ (a + d) ≤ (25 * m ^ 2) ^ d * D.ℓ a := by
  intro d
  induction d with
  | zero =>
    intro _
    simp
  | succ d ih =>
    intro hlt
    have hd_lt : a + d < m := by omega
    have ih_d := ih hd_lt
    let i := a + d + 1
    have hi_gt : a < i := by omega
    have hi_lt : i < m := hlt
    have hi_not_good : ¬ isGood D i := h_no i hi_gt hi_lt
    have hi_pos : 1 ≤ i := by omega
    have hi_r : i < D.r := lt_of_lt_of_le hi_lt hm
    have h_step : D.ℓ i ≤ 4 * i * (4 * i + 1) * D.ℓ (a + d) + 2 := by
      by_contra h_ge
      push Not at h_ge
      have h_jump : 4 * i * (4 * i + 1) * D.ℓ (i - 1) + 3 ≤ D.ℓ i := by
        change 4 * i * (4 * i + 1) * D.ℓ (a + d) + 3 ≤ D.ℓ i
        omega
      exact hi_not_good ⟨hi_pos, hi_r, h_jump⟩
    have h_ell_pos : 1 ≤ D.ℓ (a + d) := D.h_pos (a + d) (by omega)
    have h_c1 : 4 * i * (4 * i + 1) + 2 ≤ 25 * m ^ 2 := by nlinarith
    have h_c2 : (4 * i * (4 * i + 1) + 2) * D.ℓ (a + d) ≤ (25 * m ^ 2) * D.ℓ (a + d) :=
      Nat.mul_le_mul_right _ h_c1
    have h_coeff : 4 * i * (4 * i + 1) * D.ℓ (a + d) + 2 ≤ (25 * m ^ 2) * D.ℓ (a + d) := by
      nlinarith
    calc D.ℓ (a + (d + 1))
      _ = D.ℓ i := rfl
      _ ≤ (25 * m ^ 2) * D.ℓ (a + d) := le_trans h_step h_coeff
      _ ≤ (25 * m ^ 2) * ((25 * m ^ 2) ^ d * D.ℓ a) := Nat.mul_le_mul_left _ ih_d
      _ = (25 * m ^ 2) ^ (d + 1) * D.ℓ a := by ring

lemma U_set_card_le_of_no_good (D : GreedyDecomp H) {a m : ℕ} (ham : a < m) (hm : m ≤ D.r)
    (h_no : ∀ i, a < i → i < m → ¬ isGood D i) :
    (D.U_set m).card ≤ 2 * m * (25 * m ^ 2) ^ m * D.ℓ a := by
  have hm_pos : 1 ≤ m := by omega
  have hcard : (D.U_set m).card ≤ 2 * m * D.ℓ (m - 1) := U_set_card_le_of_pos D hm_pos hm
  let d := m - 1 - a
  have had : a + d = m - 1 := by omega
  have hd_lt : a + d < m := by omega
  have hell : D.ℓ (m - 1) ≤ (25 * m ^ 2) ^ d * D.ℓ a := by
    rw [← had]
    exact ell_le_of_no_good D hm h_no d hd_lt
  have hpow : (25 * m ^ 2) ^ d ≤ (25 * m ^ 2) ^ m := by
    apply Nat.pow_le_pow_right
    · nlinarith
    · omega
  have hell' : D.ℓ (m - 1) ≤ (25 * m ^ 2) ^ m * D.ℓ a :=
    le_trans hell (Nat.mul_le_mul_right _ hpow)
  calc (D.U_set m).card
    _ ≤ 2 * m * D.ℓ (m - 1) := hcard
    _ ≤ 2 * m * ((25 * m ^ 2) ^ m * D.ℓ a) := Nat.mul_le_mul_left _ hell'
    _ = 2 * m * (25 * m ^ 2) ^ m * D.ℓ a := by ring

/- ### Layer 4-Colorability under Edge-Deletion Bound -/

/-- Hypothesis that every vertex subset of `H` of size `< g_bound (k + 1)` can be made 2-colorable
by deleting at most `k` edges. -/
def HasEdgeDistBound (H : SimpleGraph U) : Prop :=
  ∀ (S : Finset U) (k : ℕ), S.card < g_bound (k + 1) →
    ∃ F : Finset (Sym2 U), F.card ≤ k ∧
      ((onSet H (S : Set U)).deleteEdges (F : Set (Sym2 U))).Colorable 2

lemma g_bound_le_U_set_card (D : GreedyDecomp H) (hH : HasEdgeDistBound H)
    {m : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ D.r) :
    g_bound m ≤ (D.U_set m).card := by
  by_contra hlt
  push Not at hlt
  have hlt' : (D.U_set m).card < g_bound ((m - 1) + 1) := by
    rwa [Nat.sub_add_cancel hm_pos]
  rcases hH (D.U_set m) (m - 1) hlt' with ⟨F, hF_card, hF_col⟩
  have hm_le : m ≤ F.card := D.card_le_of_deleteEdges_colorable_two hm F hF_col
  omega

lemma idx_le_half_ell (D : GreedyDecomp H) (hH : HasEdgeDistBound H)
    {a : ℕ} (ha : a < D.r) :
    a ≤ (D.ℓ a - 1) / 2 := by
  by_cases ha_zero : a = 0
  · omega
  · have ha_pos : 1 ≤ a := by omega
    have hg : g_bound a ≤ (D.U_set a).card := g_bound_le_U_set_card D hH ha_pos (le_of_lt ha)
    have hcard : (D.U_set a).card ≤ 2 * a * D.ℓ (a - 1) :=
      U_set_card_le_of_pos D ha_pos (le_of_lt ha)
    have hmono : D.ℓ (a - 1) ≤ D.ℓ a := D.ℓ_mono (by omega) ha
    have hell_eq : D.ℓ a = 2 * ((D.ℓ a - 1) / 2) + 1 := by
      rcases D.h_odd a ha with ⟨k, hk⟩
      omega
    have hlt : 2 * a * (2 * a + 1) < g_bound a := two_mul_lt_g_bound ha_pos
    have hle : g_bound a ≤ 2 * a * D.ℓ a :=
      le_trans hg (le_trans hcard (Nat.mul_le_mul_left (2 * a) hmono))
    nlinarith

lemma U_set_card_lt_g_bound_of_no_good (D : GreedyDecomp H) (hH : HasEdgeDistBound H)
    {a m : ℕ} (ham : a < m) (hm : m ≤ D.r)
    (h_no : ∀ i, a < i → i < m → ¬ isGood D i) :
    (D.U_set m).card < g_bound ((D.ℓ a - 1) / 2 + 1) := by
  let k := (D.ℓ a - 1) / 2
  have ha_lt : a < D.r := lt_of_lt_of_le ham hm
  have hell_eq : D.ℓ a = 2 * k + 1 := by
    rcases D.h_odd a ha_lt with ⟨c, hc⟩
    omega
  have hak : a ≤ k := idx_le_half_ell D hH ha_lt
  have hmk : m ≤ k + 1 := by
    by_contra hgt
    push Not at hgt
    have hk_lt_m : k + 1 < m := hgt
    have hak1 : a < k + 1 := by omega
    have hk1_r : k + 1 ≤ D.r := by omega
    have h_no' : ∀ i, a < i → i < k + 1 → ¬ isGood D i :=
      fun i hai hik => h_no i hai (lt_trans hik hk_lt_m)
    have h1 : (D.U_set (k + 1)).card ≤ 2 * (k + 1) * (25 * (k + 1) ^ 2) ^ (k + 1) * D.ℓ a :=
      U_set_card_le_of_no_good D hak1 hk1_r h_no'
    rw [hell_eq] at h1
    have h2 : 2 * (k + 1) * (25 * (k + 1) ^ 2) ^ (k + 1) * (2 * k + 1) < g_bound (k + 1) :=
      bound_lt_g_bound le_rfl
    have h3 : g_bound (k + 1) ≤ (D.U_set (k + 1)).card :=
      g_bound_le_U_set_card D hH (by omega) hk1_r
    omega
  have h1 : (D.U_set m).card ≤ 2 * m * (25 * m ^ 2) ^ m * D.ℓ a :=
    U_set_card_le_of_no_good D ham hm h_no
  rw [hell_eq] at h1
  exact lt_of_le_of_lt h1 (bound_lt_g_bound hmk)

lemma layer_colorable_four_of_no_good [Fintype U] (D : GreedyDecomp H) (hH : HasEdgeDistBound H)
    {a m : ℕ} (ham : a < m) (hm : m ≤ D.r)
    (h_no : ∀ i, a < i → i < m → ¬ isGood D i) :
    (onSet H ((D.U_set m \ D.U_set a : Finset U) : Set U)).Colorable 4 := by
  let S : Finset U := D.U_set m \ D.U_set a
  let k : ℕ := (D.ℓ a - 1) / 2
  have ha_lt : a < D.r := lt_of_lt_of_le ham hm
  have hell_eq : D.ℓ a = 2 * k + 1 := by
    rcases D.h_odd a ha_lt with ⟨c, hc⟩
    omega
  have hS_card : S.card < g_bound (k + 1) := by
    have hsub : S.card ≤ (D.U_set m).card := Finset.card_le_card Finset.sdiff_subset
    exact lt_of_le_of_lt hsub (U_set_card_lt_g_bound_of_no_good D hH ham hm h_no)
  rcases hH S k hS_card with ⟨F, hF_card, hF_col⟩
  apply colorable_four_of_deleteEdges_bipartite S F hF_card hF_col
  intro u w hw_odd
  have hS_disj : ∀ x ∈ (S : Set U), x ∉ (D.U_set a : Set U) := by
    intro x hx
    exact (Finset.mem_sdiff.mp hx).2
  have heq : onSet H (S : Set U) =
      onSet (H.deleteEdges (D.D_set a : Set (Sym2 U))) (S : Set U) :=
    D.onSet_eq_onSet_deleteEdges_of_disjoint (le_of_lt ha_lt) hS_disj
  have hle_graph : onSet H (S : Set U) ≤ H.deleteEdges (D.D_set a : Set (Sym2 U)) := by
    rw [heq]
    exact onSet_le _ _
  let w' := w.map (Hom.ofLE hle_graph)
  have hw'_len : w'.length = w.length := Walk.length_map _ _
  have hw'_odd : Odd w'.length := by rwa [hw'_len]
  have hg : D.ℓ a ≤ w.length := hw'_len ▸ D.h_girth a ha_lt u w' hw'_odd
  omega

/- ### Sphere Separator and Piece Partition -/

/-- The sphere separator at index `j` of radius `2 j` around `D.U_set j` (nonempty only when
`isGood D j` holds). -/
def Sph (D : GreedyDecomp H) (j : ℕ) : Set U :=
  {v : U | isGood D j ∧ v ∈ ballSet H (D.U_set j : Set U) (2 * j) ∧
    v ∉ ballSet H (D.U_set j : Set U) (2 * j - 1)}

/-- The `j`-th piece of the complement of the sphere separator. -/
def Piece (D : GreedyDecomp H) (j : ℕ) : Set U :=
  {v : U | (isGood D j ∨ j = D.r) ∧
    (j < D.r → v ∈ ballSet H (D.U_set j : Set U) (2 * j - 1)) ∧
    (∀ i < j, isGood D i → v ∉ ballSet H (D.U_set i : Set U) (2 * i))}

lemma sph_colorable_two [Fintype U] (D : GreedyDecomp H) (j : ℕ) :
    (onSet H (Sph D j)).Colorable 2 := by
  by_cases hj : isGood D j
  · apply D.ballSet_diff_U_set_colorable_two hj.2.1 (isGood_girth_bound D hj)
    · intro v hv
      exact hv.2.1
    · intro v hv hvU
      exact hv.2.2 (self_subset_ballSet (D.U_set j : Set U) (2 * j - 1) hvU)
  · have h_empty : Sph D j ⊆ ∅ := fun v hv => hj hv.1
    exact colorable_of_le (onSet_mono H h_empty) (onSet_empty_colorable H 2)

lemma sph_no_cross_edges (D : GreedyDecomp H) {i j : ℕ} (hne : i ≠ j)
    {u v : U} (hu : u ∈ Sph D i) (hv : v ∈ Sph D j) :
    ¬ H.Adj u v := by
  wlog hij : i < j generalizing i j u v
  · intro hadj
    exact this hne.symm hv hu (by omega) hadj.symm
  have hi_pos : 1 ≤ i := hu.1.1
  have hu_ball : u ∈ ballSet H (D.U_set j : Set U) (2 * j - 2) := by
    have h1 : u ∈ ballSet H (D.U_set i : Set U) (2 * i) := hu.2.1
    have h2 : ballSet H (D.U_set i : Set U) (2 * i) ⊆ ballSet H (D.U_set j : Set U) (2 * i) :=
      ballSet_mono_set (Finset.coe_subset.mpr (D.U_set_mono (le_of_lt hij))) (2 * i)
    have h3 : ballSet H (D.U_set j : Set U) (2 * i) ⊆ ballSet H (D.U_set j : Set U) (2 * j - 2) :=
      ballSet_mono_radius (D.U_set j : Set U) (by omega)
    exact h3 (h2 h1)
  have hv_not : v ∉ ballSet H (D.U_set j : Set U) ((2 * j - 2) + 1) := by
    have heq : (2 * j - 2) + 1 = 2 * j - 1 := by omega
    rw [heq]
    exact hv.2.2
  exact not_adj_of_mem_ballSet_of_notMem_ballSet hu_ball hv_not

lemma piece_no_cross_edges (D : GreedyDecomp H) {i j : ℕ} (hne : i ≠ j)
    {u v : U} (hu : u ∈ Piece D i) (hv : v ∈ Piece D j) :
    ¬ H.Adj u v := by
  wlog hij : i < j generalizing i j u v
  · intro hadj
    exact this hne.symm hv hu (by omega) hadj.symm
  have hj_le_r : j ≤ D.r := by
    rcases hv.1 with hj_good | rfl
    · exact le_of_lt hj_good.2.1
    · exact le_rfl
  have hi_lt_r : i < D.r := lt_of_lt_of_le hij hj_le_r
  have hi_good : isGood D i := by
    rcases hu.1 with hi_g | hi_eq
    · exact hi_g
    · omega
  have hi_pos : 1 ≤ i := hi_good.1
  have hu_ball : u ∈ ballSet H (D.U_set i : Set U) (2 * i - 1) := hu.2.1 hi_lt_r
  have hv_not : v ∉ ballSet H (D.U_set i : Set U) ((2 * i - 1) + 1) := by
    have heq : (2 * i - 1) + 1 = 2 * i := by omega
    rw [heq]
    exact hv.2.2 i hij hi_good
  exact not_adj_of_mem_ballSet_of_notMem_ballSet hu_ball hv_not

lemma exists_prev_good_or_zero (D : GreedyDecomp H) {j : ℕ} (hj : 1 ≤ j) :
    ∃ a < j, (a = 0 ∨ isGood D a) ∧ ∀ i, a < i → i < j → ¬ isGood D i := by
  induction j with
  | zero => omega
  | succ j' ih =>
    by_cases h_good : isGood D j'
    · refine ⟨j', Nat.lt_succ_self j', Or.inr h_good, ?_⟩
      intro i hi1 hi2
      omega
    · by_cases hj'_zero : j' = 0
      · subst hj'_zero
        refine ⟨0, by omega, Or.inl rfl, ?_⟩
        intro i hi1 hi2
        omega
      · rcases ih (by omega) with ⟨a, ha_lt, ha_or, ha_no⟩
        refine ⟨a, by omega, ha_or, ?_⟩
        intro i hai hij
        rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
        · exact ha_no i hai hlt
        · exact h_good

lemma piece_colorable_six [Fintype U] (D : GreedyDecomp H) (hH : HasEdgeDistBound H) (j : ℕ) :
    (onSet H (Piece D j)).Colorable 6 := by
  by_cases hj_valid : isGood D j ∨ j = D.r
  · by_cases hj_zero : j = 0
    · subst hj_zero
      have hr_zero : D.r = 0 := by
        rcases hj_valid with hj_g | h_eq
        · have := hj_g.1; omega
        · omega
      have h_col2 : (onSet H (Piece D 0)).Colorable 2 := by
        apply D.outside_all_colorable_two
        intro x _ hx
        rw [hr_zero, D.U_set_zero] at hx
        exact Finset.notMem_empty x hx
      exact h_col2.mono (by omega)
    · have hj_pos : 1 ≤ j := by omega
      have hj_le_r : j ≤ D.r := by
        rcases hj_valid with hj_g | rfl
        · exact le_of_lt hj_g.2.1
        · exact le_rfl
      rcases exists_prev_good_or_zero D hj_pos with ⟨a, ha_lt, ha_or, ha_no⟩
      let S₁ : Set U := ((D.U_set j \ D.U_set a : Finset U) : Set U)
      let S₂ : Set U := Piece D j \ (D.U_set j : Set U)
      have hcol₁ : (onSet H S₁).Colorable 4 :=
        layer_colorable_four_of_no_good D hH ha_lt hj_le_r ha_no
      have hcol₂ : (onSet H S₂).Colorable 2 := by
        rcases hj_valid with hj_good | rfl
        · apply D.ballSet_diff_U_set_colorable_two hj_good.2.1 (isGood_girth_bound D hj_good)
          · intro v hv
            have hv_in : v ∈ ballSet H (D.U_set j : Set U) (2 * j - 1) :=
              hv.1.2.1 hj_good.2.1
            exact ballSet_mono_radius (D.U_set j : Set U) (by omega) hv_in
          · intro v hv
            exact hv.2
        · apply D.outside_all_colorable_two
          intro v hv
          exact hv.2
      have hsub : Piece D j ⊆ S₁ ∪ S₂ := by
        intro v hv
        by_cases hvU : v ∈ (D.U_set j : Set U)
        · left
          change v ∈ ((D.U_set j \ D.U_set a : Finset U) : Set U)
          rw [Finset.coe_sdiff, Set.mem_sdiff]
          refine ⟨hvU, ?_⟩
          rcases ha_or with rfl | ha_good
          · simp [D.U_set_zero]
          · intro hva
            have hva_ball : v ∈ ballSet H (D.U_set a : Set U) (2 * a) :=
              self_subset_ballSet (D.U_set a : Set U) (2 * a) hva
            exact hv.2.2 a ha_lt ha_good hva_ball
        · right
          exact ⟨hv, hvU⟩
      exact colorable_of_le (onSet_mono H hsub) (onSet_union_colorable hcol₁ hcol₂)
  · have h_empty : Piece D j ⊆ ∅ := fun v hv => hj_valid hv.1
    exact colorable_of_le (onSet_mono H h_empty) (onSet_empty_colorable H 6)

lemma univ_subset_sph_union_piece (D : GreedyDecomp H) :
    (Set.univ : Set U) ⊆ (⋃ j, Sph D j) ∪ (⋃ j, Piece D j) := by
  classical
  intro v _
  by_cases hv_sph : v ∈ ⋃ j, Sph D j
  · exact Or.inl hv_sph
  · right
    rw [Set.mem_iUnion] at hv_sph ⊢
    push Not at hv_sph
    let Q : ℕ → Prop := fun j =>
      (isGood D j ∨ j = D.r) ∧ (j < D.r → v ∈ ballSet H (D.U_set j : Set U) (2 * j - 1))
    have hQ_ex : ∃ j, Q j := ⟨D.r, Or.inr rfl, fun h => False.elim (Nat.lt_irrefl D.r h)⟩
    let j₀ := Nat.find hQ_ex
    have hj₀ : Q j₀ := Nat.find_spec hQ_ex
    refine ⟨j₀, hj₀.1, hj₀.2, ?_⟩
    intro i hi_lt hi_good hv_ball
    have hnotQ : ¬ Q i := Nat.find_min hQ_ex hi_lt
    have hv_not_inner : v ∉ ballSet H (D.U_set i : Set U) (2 * i - 1) := by
      intro hv_in
      exact hnotQ ⟨Or.inl hi_good, fun _ => hv_in⟩
    exact hv_sph i ⟨hi_good, hv_ball, hv_not_inner⟩

/-- Multi-Scale Sphere-Cut 8-Colorability Theorem: any finite graph `H` satisfying `HasEdgeDistBound H`
is 8-colorable. -/
theorem colorable_eight_of_hasEdgeDistBound [Fintype U]
    (H : SimpleGraph U) (hH : HasEdgeDistBound H) :
    H.Colorable 8 := by
  rcases exists_greedyDecomp H with ⟨D⟩
  have hcol_sph : (onSet H (⋃ j, Sph D j)).Colorable 2 :=
    onSet_iUnion_colorable (sph_colorable_two D) (fun _ _ hne _ hu _ hv =>
      sph_no_cross_edges D hne hu hv)
  have hcol_piece : (onSet H (⋃ j, Piece D j)).Colorable 6 :=
    onSet_iUnion_colorable (piece_colorable_six D hH) (fun _ _ hne _ hu _ hv =>
      piece_no_cross_edges D hne hu hv)
  have hcol_union : (onSet H ((⋃ j, Sph D j) ∪ (⋃ j, Piece D j))).Colorable (2 + 6) :=
    onSet_union_colorable hcol_sph hcol_piece
  have hle : H ≤ onSet H ((⋃ j, Sph D j) ∪ (⋃ j, Piece D j)) := by
    intro u v hadj
    exact ⟨hadj, univ_subset_sph_union_piece D (Set.mem_univ u),
      univ_subset_sph_union_piece D (Set.mem_univ v)⟩
  exact colorable_of_le hle hcol_union

end Erdos74
