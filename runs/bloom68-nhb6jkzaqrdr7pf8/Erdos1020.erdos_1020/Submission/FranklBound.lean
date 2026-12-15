import Submission.CoreDecomposition

/-!
# Frankl Family Cardinality Bounds and Binomial Transition Identities

This file defines `aVal`, `bVal`, `gVal`, proves that `(A_frankl n r s j).card ≤ gVal n r M_j j`,
and establishes the binomial transition identities and quasi-convexity bounds showing that
`gVal n r (j * (s + 1) - 1) j ≤ max (aVal r s) (bVal n r s)` for all `3 ≤ r`, `1 ≤ s`,
`r * (s + 1) - 1 ≤ n`, and `1 ≤ j ≤ r`.
-/

namespace Erdos1020

/-- The clique construction bound `a(r, s) = (r * (s + 1) - 1).choose r`. -/
def aVal (r s : ℕ) : ℕ := (r * (s + 1) - 1).choose r

/-- The star construction bound `b(n, r, s) = n.choose r - (n - s).choose r`. -/
def bVal (n r s : ℕ) : ℕ := n.choose r - (n - s).choose r

/-- The Vandermonde tail sum `g(n, r, M, j) = ∑ d ∈ Icc j r, M.choose d * (n - M).choose (r - d)`. -/
def gVal (n r M j : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc j r, M.choose d * (n - M).choose (r - d)

/-- General prefix-intersection family `{F ∈ univ.powersetCard r : j ≤ |F ∩ [0, M)|}`. -/
def A_prefix (n r M j : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard r).filter (fun F ↦ j ≤ (F.filter (fun v ↦ v.val < M)).card)

lemma A_frankl_eq_A_prefix (n r s j : ℕ) :
    A_frankl n r s j = A_prefix n r (j * (s + 1) - 1) j := by
  unfold A_frankl A_prefix
  rw [mul_comm (s + 1) j]

/- ## 1. Pascal Recurrence and `card_A_prefix_le_gVal` -/

lemma choose_zero_of_ne_zero {k : ℕ} (hk : k ≠ 0) : (0 : ℕ).choose k = 0 := by
  cases k with
  | zero => contradiction
  | succ k => rfl

lemma gVal_eq_zero_of_lt (n r M j : ℕ) (h : r < j) : gVal n r M j = 0 := by
  unfold gVal
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

lemma gVal_self (M r j : ℕ) (hj : j ≤ r) : gVal M r M j = M.choose r := by
  unfold gVal
  rw [Nat.sub_self, Finset.sum_eq_single r]
  · simp
  · intro d hd hdr
    rw [Finset.mem_Icc] at hd
    have hrd : r - d ≠ 0 := by omega
    rw [choose_zero_of_ne_zero hrd, mul_zero]
  · intro hr
    exfalso
    exact hr (Finset.mem_Icc.mpr ⟨hj, le_rfl⟩)

lemma gVal_pascal (n r M j : ℕ) (hj : 1 ≤ j) (hM : M < n) :
    gVal n r M j = gVal (n - 1) r M j + gVal (n - 1) (r - 1) M j := by
  by_cases hjr : j ≤ r
  · unfold gVal
    have hIcc1 : Finset.Icc j r = insert r (Finset.Ico j r) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hIcc2 : Finset.Icc j (r - 1) = Finset.Ico j r := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc1, hIcc2, Finset.sum_insert Finset.right_notMem_Ico,
      Finset.sum_insert Finset.right_notMem_Ico]
    simp only [Nat.sub_self, Nat.choose_zero_right, mul_one]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun d hd ↦ ?_)
    rw [Finset.mem_Ico] at hd
    rw [← mul_add]
    congr 1
    have hnM : n - M = (n - 1 - M) + 1 := by omega
    have hrd : r - d = (r - 1 - d) + 1 := by omega
    rw [hnM, hrd, Nat.choose_succ_succ, add_comm]
  · rw [gVal_eq_zero_of_lt _ _ _ _ (by omega), gVal_eq_zero_of_lt _ _ _ _ (by omega),
      gVal_eq_zero_of_lt _ _ _ _ (by omega)]

lemma filter_map_embInit_val_lt {n : ℕ} (A : Finset (Fin (n - 1))) (M : ℕ) :
    ((A.map embInit).filter (fun v : Fin n ↦ v.val < M)).card =
      (A.filter (fun v : Fin (n - 1) ↦ v.val < M)).card := by
  rw [Finset.filter_map, Finset.card_map]
  rfl

lemma delLast_A_prefix_subset {n r M j : ℕ} :
    delLast (A_prefix n r M j) ⊆ A_prefix (n - 1) r M j := by
  intro A hA
  simp only [delLast, A_prefix, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and, Finset.mem_powersetCard] at hA ⊢
  rw [Finset.card_map] at hA
  rw [filter_map_embInit_val_lt] at hA
  exact hA

lemma linkLast_A_prefix_subset {n r M j : ℕ} (hr : 1 ≤ r) (hM : M < n) :
    linkLast (A_prefix n r M j) (by omega) ⊆ A_prefix (n - 1) (r - 1) M j := by
  intro A hA
  have hn : 0 < n := by omega
  simp only [linkLast, A_prefix, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and, Finset.mem_powersetCard] at hA ⊢
  have hnot : lastV hn ∉ A.map embInit := lastV_notMem_map_embInit hn A
  have hcard_union : (A.map embInit ∪ {lastV hn}).card = A.card + 1 :=
    card_map_embInit_union_lastV hn A
  have hlast_filter : ({lastV hn} : Finset (Fin n)).filter (fun v : Fin n ↦ v.val < M) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v hv
    rw [Finset.mem_singleton] at hv
    subst hv
    change ¬ (n - 1 < M)
    omega
  have hfilter_union : ((A.map embInit ∪ {lastV hn}).filter (fun v : Fin n ↦ v.val < M)).card =
      (A.filter (fun v : Fin (n - 1) ↦ v.val < M)).card := by
    rw [Finset.filter_union, hlast_filter, Finset.union_empty, filter_map_embInit_val_lt]
  refine ⟨by omega, ?_⟩
  rw [← hfilter_union]
  exact hA.2

theorem card_A_prefix_le_gVal (n r M j : ℕ) (hj : 1 ≤ j) (hM : M ≤ n) :
    (A_prefix n r M j).card ≤ gVal n r M j := by
  obtain ⟨k, rfl⟩ : ∃ k, n = M + k := ⟨n - M, by omega⟩
  clear hM
  induction k generalizing r with
  | zero =>
    have hM0 : M + 0 = M := Nat.add_zero M
    rw [hM0]
    by_cases hjr : j ≤ r
    · rw [gVal_self M r j hjr]
      calc (A_prefix M r M j).card
        _ ≤ (Finset.univ.powersetCard r : Finset (Finset (Fin M))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = M.choose r := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · have hemp : A_prefix M r M j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro F hF
        simp only [A_prefix, Finset.mem_filter, Finset.mem_powersetCard] at hF
        have hle : (F.filter (fun v ↦ v.val < M)).card ≤ F.card :=
          Finset.card_filter_le _ _
        omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  | succ k ih =>
    by_cases hjr : j ≤ r
    · have hn : 0 < M + (k + 1) := by omega
      rw [card_eq_card_delLast_add_card_linkLast (A_prefix (M + (k + 1)) r M j) hn,
        gVal_pascal (M + (k + 1)) r M j hj (by omega)]
      have hsub : M + (k + 1) - 1 = M + k := by omega
      have hdel : (delLast (A_prefix (M + (k + 1)) r M j)).card ≤ gVal (M + k) r M j := by
        calc (delLast (A_prefix (M + (k + 1)) r M j)).card
          _ ≤ (A_prefix (M + (k + 1) - 1) r M j).card :=
              Finset.card_le_card delLast_A_prefix_subset
          _ = (A_prefix (M + k) r M j).card := by rw [hsub]
          _ ≤ gVal (M + k) r M j := ih r
      have hlink : (linkLast (A_prefix (M + (k + 1)) r M j) hn).card ≤
          gVal (M + k) (r - 1) M j := by
        calc (linkLast (A_prefix (M + (k + 1)) r M j) hn).card
          _ ≤ (A_prefix (M + (k + 1) - 1) (r - 1) M j).card :=
              Finset.card_le_card (linkLast_A_prefix_subset (by omega) (by omega))
          _ = (A_prefix (M + k) (r - 1) M j).card := by rw [hsub]
          _ ≤ gVal (M + k) (r - 1) M j := ih (r - 1)
      conv_rhs => rw [hsub]
      exact add_le_add hdel hlink
    · have hemp : A_prefix (M + (k + 1)) r M j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro F hF
        simp only [A_prefix, Finset.mem_filter, Finset.mem_powersetCard] at hF
        have hle : (F.filter (fun v ↦ v.val < M)).card ≤ F.card :=
          Finset.card_filter_le _ _
        omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _

theorem card_A_frankl_le_gVal (n r s j : ℕ) (hj : 1 ≤ j) (hM : j * (s + 1) - 1 ≤ n) :
    (A_frankl n r s j).card ≤ gVal n r (j * (s + 1) - 1) j := by
  rw [A_frankl_eq_A_prefix]
  exact card_A_prefix_le_gVal n r (j * (s + 1) - 1) j hj hM

/- ## 2. Telescoping and Boundary Identities for `gVal`, `aVal`, `bVal` -/

theorem gVal_step_M (n r M j : ℕ) (hj : 1 ≤ j) (hjr : j ≤ r) (hM : M < n) :
    gVal n r M j + M.choose (j - 1) * (n - 1 - M).choose (r - j) = gVal n r (M + 1) j := by
  obtain ⟨k, rfl⟩ : ∃ k, n = M + 1 + k := ⟨n - (M + 1), by omega⟩
  clear hM
  induction k generalizing r with
  | zero =>
    simp only [add_zero]
    rw [gVal_self (M + 1) r j hjr, gVal_pascal (M + 1) r M j hj (by omega)]
    have hsub : M + 1 - 1 = M := by omega
    rw [hsub, Nat.sub_self, gVal_self M r j hjr]
    rcases eq_or_lt_of_le hjr with rfl | hjlt
    · rw [gVal_eq_zero_of_lt M (j - 1) M j (by omega), Nat.sub_self, Nat.choose_zero_right,
        mul_one, add_zero]
      have hj1 : j = j - 1 + 1 := by omega
      conv_rhs => rw [hj1]
      rw [Nat.choose_succ_succ' M (j - 1)]
      conv_rhs => rw [← hj1]
      omega
    · rw [gVal_self M (r - 1) j (by omega)]
      have hrj : r - j ≠ 0 := by omega
      rw [choose_zero_of_ne_zero hrj, mul_zero, add_zero]
      have hr1 : r = r - 1 + 1 := by omega
      conv_rhs => rw [hr1]
      rw [Nat.choose_succ_succ' M (r - 1)]
      conv_rhs => rw [← hr1]
      omega
  | succ k ih =>
    rw [gVal_pascal (M + 1 + (k + 1)) r M j hj (by omega),
      gVal_pascal (M + 1 + (k + 1)) r (M + 1) j hj (by omega)]
    have hsub1 : M + 1 + (k + 1) - 1 = M + 1 + k := by omega
    have hsub2 : M + 1 + k - M = k + 1 := by omega
    have hsub3 : M + 1 + k - 1 - M = k := by omega
    rw [hsub1, hsub2]
    rcases eq_or_lt_of_le hjr with rfl | hjlt
    · rw [gVal_eq_zero_of_lt (M + 1 + k) (j - 1) M j (by omega),
        gVal_eq_zero_of_lt (M + 1 + k) (j - 1) (M + 1) j (by omega),
        Nat.sub_self, Nat.choose_zero_right, add_zero, add_zero]
      have ih1 := ih j le_rfl
      rw [hsub3, Nat.sub_self, Nat.choose_zero_right] at ih1
      exact ih1
    · have ih1 := ih r hjr
      have ih2 := ih (r - 1) (by omega)
      rw [hsub3] at ih1 ih2
      have hrj : r - j = r - 1 - j + 1 := by omega
      have hch : (k + 1).choose (r - j) = k.choose (r - j) + k.choose (r - 1 - j) := by
        conv_lhs => rw [hrj]
        rw [Nat.choose_succ_succ' k (r - 1 - j)]
        rw [← hrj, add_comm]
      rw [hch, mul_add]
      linarith

theorem gVal_one_add_choose (n r M : ℕ) (hr : 1 ≤ r) (hM : M ≤ n) :
    gVal n r M 1 + (n - M).choose r = n.choose r := by
  induction M with
  | zero =>
    simp only [Nat.sub_zero]
    have h0 : gVal n r 0 1 = 0 := by
      unfold gVal
      refine Finset.sum_eq_zero (fun d hd ↦ ?_)
      rw [Finset.mem_Icc] at hd
      have hd0 : d ≠ 0 := by omega
      rw [choose_zero_of_ne_zero hd0, zero_mul]
    rw [h0, zero_add]
  | succ M ih =>
    have h1 := gVal_step_M n r M 1 le_rfl hr (by omega)
    simp only [Nat.sub_self, Nat.choose_zero_right, one_mul] at h1
    have h2 : (n - M).choose r = (n - (M + 1)).choose r + (n - 1 - M).choose (r - 1) := by
      have hnM : n - M = (n - (M + 1)) + 1 := by omega
      have hnM2 : n - 1 - M = n - (M + 1) := by omega
      have hr1 : r = (r - 1) + 1 := by omega
      rw [hnM2]
      conv_lhs => rw [hnM, hr1]
      rw [Nat.choose_succ_succ' (n - (M + 1)) (r - 1)]
      rw [← hr1, add_comm]
    have ih' := ih (by omega)
    linarith

theorem gVal_one_eq_bVal (n r s : ℕ) (hr : 1 ≤ r) (hs : s ≤ n) :
    gVal n r s 1 = bVal n r s := by
  have h := gVal_one_add_choose n r s hr hs
  unfold bVal
  omega

theorem gVal_top_eq_aVal (n r s : ℕ) (_hr : 1 ≤ r) (_hn : r * (s + 1) - 1 ≤ n) :
    gVal n r (r * (s + 1) - 1) r = aVal r s := by
  unfold gVal aVal
  rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.choose_zero_right, mul_one]

theorem bVal_pascal (n r s : ℕ) (hr : 2 ≤ r) (hs : s < n) :
    bVal n r s = bVal (n - 1) r s + bVal (n - 1) (r - 1) s := by
  rw [← gVal_one_eq_bVal n r s (by omega) (by omega),
    ← gVal_one_eq_bVal (n - 1) r s (by omega) (by omega),
    ← gVal_one_eq_bVal (n - 1) (r - 1) s (by omega) (by omega)]
  exact gVal_pascal n r s 1 le_rfl hs

theorem bVal_eq_sum (n r s : ℕ) (hr : 1 ≤ r) (hs : s ≤ n) :
    bVal n r s = ∑ u ∈ Finset.range s, (n - 1 - u).choose (r - 1) := by
  rw [← gVal_one_eq_bVal n r s hr hs]
  induction s with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have h := gVal_one_add_choose n r 0 hr (Nat.zero_le n)
    simp only [Nat.sub_zero] at h
    omega
  | succ s ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    have h := gVal_step_M n r s 1 le_rfl hr (by omega)
    simp only [Nat.sub_self, Nat.choose_zero_right, one_mul] at h
    exact h.symm

/- ## 3. Absorption Identity and `aVal r s ≤ bVal n r s` for `n ≥ n_1` -/

lemma choose_mul_succ_sub_one (j s : ℕ) (hj : 1 ≤ j) :
    (j * (s + 1) - 1).choose j = s * (j * (s + 1) - 1).choose (j - 1) := by
  have hpos : 1 ≤ j * (s + 1) := Nat.mul_pos hj (Nat.succ_pos s)
  have hM : (j * (s + 1) - 1) + 1 = j * (s + 1) := by omega
  have hj' : (j - 1) + 1 = j := by omega
  have h1 : (j * (s + 1)).choose j * j = (j * (s + 1)) * (j * (s + 1) - 1).choose (j - 1) := by
    have h := Nat.add_one_mul_choose_eq (j * (s + 1) - 1) (j - 1)
    rw [hM, hj'] at h
    linarith
  have h2 : (j * (s + 1)).choose j =
      (j * (s + 1) - 1).choose j + (j * (s + 1) - 1).choose (j - 1) := by
    have h := Nat.choose_succ_succ' (j * (s + 1) - 1) (j - 1)
    rw [hM, hj'] at h
    linarith
  rw [h2, add_mul] at h1
  have h3 : (j * (s + 1) - 1).choose j * j =
      s * (j * (s + 1) - 1).choose (j - 1) * j := by
    nlinarith
  exact Nat.eq_of_mul_eq_mul_right hj h3

theorem aVal_eq_mul_choose (r s : ℕ) (hr : 1 ≤ r) :
    aVal r s = s * (r * (s + 1) - 1).choose (r - 1) :=
  choose_mul_succ_sub_one r s hr

lemma choose_convex_step (A B k : ℕ) (hAB : A ≤ B) :
    (A + 1).choose k + B.choose k ≤ A.choose k + (B + 1).choose k := by
  rcases k with _ | k
  · simp
  · rw [Nat.choose_succ_succ A k, Nat.choose_succ_succ B k]
    have hle : A.choose k ≤ B.choose k := Nat.choose_le_choose k hAB
    linarith

lemma choose_add_choose_ge_two_mul (m A B k : ℕ) (h : 2 * m ≤ A + B) :
    2 * m.choose k ≤ A.choose k + B.choose k := by
  wlog hAB : A ≤ B generalizing A B
  · rw [add_comm (A.choose k)]
    exact this B A (by omega) (by omega)
  by_cases hmA : m ≤ A
  · have h1 : m.choose k ≤ A.choose k := Nat.choose_le_choose k hmA
    have h2 : m.choose k ≤ B.choose k := Nat.choose_le_choose k (by omega)
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, m = A + d := ⟨m - A, by omega⟩
    clear hmA
    induction d generalizing A B with
    | zero =>
      simp only [add_zero] at h ⊢
      have h2 : A.choose k ≤ B.choose k := Nat.choose_le_choose k hAB
      omega
    | succ d ih =>
      have hB : A ≤ B - 1 := by omega
      have hB2 : A + 1 ≤ B - 1 := by omega
      have hB1 : B = (B - 1) + 1 := by omega
      have hstep := choose_convex_step A (B - 1) k hB
      rw [← hB1] at hstep
      have hAd : A + 1 + d = A + (d + 1) := by omega
      have ih' := ih (A + 1) (B - 1) hB2 (by omega)
      rw [hAd] at ih'
      linarith

theorem aVal_le_bVal_of_ge (n r s : ℕ) (hr : 1 ≤ r) (hn : r * (s + 1) - 1 + (s / 2 + 1) ≤ n) :
    aVal r s ≤ bVal n r s := by
  have hrs : s + 1 ≤ r * (s + 1) := Nat.le_mul_of_pos_left (s + 1) hr
  let m := r * (s + 1) - 1
  rw [bVal_eq_sum n r s hr (by omega), aVal_eq_mul_choose r s hr]
  have h2 : 2 * (s * m.choose (r - 1)) ≤
      ∑ u ∈ Finset.range s, (n - 1 - u).choose (r - 1) +
      ∑ u ∈ Finset.range s, (n - 1 - (s - 1 - u)).choose (r - 1) := by
    rw [← Finset.sum_add_distrib]
    calc 2 * (s * m.choose (r - 1))
      _ = ∑ _u ∈ Finset.range s, 2 * m.choose (r - 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          ring
      _ ≤ ∑ u ∈ Finset.range s,
            ((n - 1 - u).choose (r - 1) + (n - 1 - (s - 1 - u)).choose (r - 1)) := by
          refine Finset.sum_le_sum (fun u hu ↦ ?_)
          rw [Finset.mem_range] at hu
          refine choose_add_choose_ge_two_mul m (n - 1 - u) (n - 1 - (s - 1 - u)) (r - 1) ?_
          dsimp [m]
          omega
  have hrev : ∑ u ∈ Finset.range s, (n - 1 - (s - 1 - u)).choose (r - 1) =
      ∑ u ∈ Finset.range s, (n - 1 - u).choose (r - 1) := by
    conv_rhs => rw [← Finset.sum_range_reflect (fun u ↦ (n - 1 - u).choose (r - 1)) s]
  dsimp [m] at h2
  linarith

/- ## 4. Step in `j`, Discrete Quasi-Convexity, and Single-Crossing Lemma -/

/-- The threshold `M_j = j * (s + 1) - 1`. -/
def M_val (s j : ℕ) : ℕ := j * (s + 1) - 1

/-- The positive step sum `S_j` in `g(j + 1) - g(j) = S_j - B_j`. -/
def S_val (n r s j : ℕ) : ℕ :=
  ∑ u ∈ Finset.range (s + 1),
    (M_val s j + u).choose j * (n - 1 - M_val s j - u).choose (r - 1 - j)

/-- The negative step term `B_j` in `g(j + 1) - g(j) = S_j - B_j`. -/
def B_val (n r s j : ℕ) : ℕ :=
  (M_val s j).choose j * (n - M_val s j).choose (r - j)

lemma gVal_step_j (n r M j : ℕ) (hjr : j ≤ r) :
    gVal n r M j = gVal n r M (j + 1) + M.choose j * (n - M).choose (r - j) := by
  unfold gVal
  have hIcc : Finset.Icc j r = insert j (Finset.Icc (j + 1) r) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : j ∉ Finset.Icc (j + 1) r := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnot, add_comm]

lemma gVal_add_M (n r M k j : ℕ) (hj : 1 ≤ j) (hjr : j ≤ r) (hMk : M + k ≤ n) :
    gVal n r M j +
      ∑ u ∈ Finset.range k, (M + u).choose (j - 1) * (n - 1 - M - u).choose (r - j) =
    gVal n r (M + k) j := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih (by omega)]
    have hstep := gVal_step_M n r (M + k) j hj hjr (by omega)
    have hsub : n - 1 - (M + k) = n - 1 - M - k := by omega
    have hadd : M + k + 1 = M + (k + 1) := by omega
    rw [hsub, hadd] at hstep
    exact hstep

theorem gVal_M_val_step (n r s j : ℕ) (hj : 1 ≤ j) (hjr : j + 1 ≤ r)
    (hn : M_val s (j + 1) ≤ n) :
    gVal n r (M_val s j) j + S_val n r s j =
      gVal n r (M_val s (j + 1)) (j + 1) + B_val n r s j := by
  have hM_pos : 1 ≤ j * (s + 1) := Nat.mul_pos hj (Nat.succ_pos s)
  have hM_step : M_val s j + (s + 1) = M_val s (j + 1) := by
    dsimp [M_val]
    have : (j + 1) * (s + 1) = j * (s + 1) + (s + 1) := by ring
    omega
  have h1 := gVal_step_j n r (M_val s j) j (by omega)
  have h2 := gVal_add_M n r (M_val s j) (s + 1) (j + 1) (by omega) hjr (by omega)
  rw [hM_step, Nat.add_sub_cancel] at h2
  have hhr : r - (j + 1) = r - 1 - j := by omega
  simp only [hhr] at h2
  dsimp [S_val, B_val]
  linarith

/-- Discrete quasi-convexity: if `f k ≤ f (k + 1) → f (k + 1) ≤ f (k + 2)` on `[1, L]`,
then `f j ≤ max (f 1) (f L)` for all `1 ≤ j ≤ L`. -/
lemma quasi_convex_le_max (f : ℕ → ℕ) (L : ℕ)
    (hqc : ∀ k, 1 ≤ k → k + 2 ≤ L → f k ≤ f (k + 1) → f (k + 1) ≤ f (k + 2))
    {j : ℕ} (hj1 : 1 ≤ j) (hjL : j ≤ L) :
    f j ≤ max (f 1) (f L) := by
  by_cases h_inc : ∃ i, 1 ≤ i ∧ i < j ∧ f i ≤ f (i + 1)
  · rcases h_inc with ⟨i, hi1, hij, hfi⟩
    have h_mono : ∀ d, i + 1 + d ≤ L → f i ≤ f (i + 1 + d) ∧ f (i + d) ≤ f (i + 1 + d) := by
      intro d
      induction d with
      | zero =>
        intro _
        simp only [add_zero]
        exact ⟨hfi, hfi⟩
      | succ d ih =>
        intro hdL
        obtain ⟨h1, h2⟩ := ih (by omega)
        have h3 : f (i + 1 + d) ≤ f (i + 1 + d + 1) := by
          have h_eq1 : i + d + 1 = i + 1 + d := by omega
          have h_eq2 : i + d + 2 = i + 1 + d + 1 := by omega
          rw [← h_eq1] at h2
          have hq := hqc (i + d) (by omega) (by omega) h2
          rw [h_eq1, h_eq2] at hq
          exact hq
        have h_eq3 : i + 1 + (d + 1) = i + 1 + d + 1 := by omega
        have h_eq4 : i + (d + 1) = i + 1 + d := by omega
        rw [h_eq3, h_eq4]
        exact ⟨le_trans h1 h3, h3⟩
    have h_step : ∀ m, j ≤ m → m ≤ L → f j ≤ f m := by
      intro m hjm
      obtain ⟨d, rfl⟩ : ∃ d, m = j + d := ⟨m - j, by omega⟩
      clear hjm
      induction d with
      | zero =>
        intro _
        simp
      | succ d ih =>
        intro hdL
        have ih' := ih (by omega)
        have h_next := (h_mono (j - i - 1 + (d + 1)) (by omega)).2
        have heq1 : i + (j - i - 1 + (d + 1)) = j + d := by omega
        have heq2 : i + 1 + (j - i - 1 + (d + 1)) = j + (d + 1) := by omega
        rw [heq1, heq2] at h_next
        exact le_trans ih' h_next
    exact le_trans (h_step L hjL le_rfl) (le_max_right (f 1) (f L))
  · push Not at h_inc
    have h_dec : ∀ d, d < j → f (1 + d) ≤ f 1 := by
      intro d
      induction d with
      | zero =>
        intro _
        simp
      | succ d ih =>
        intro hd
        have ih' := ih (by omega)
        have hlt := h_inc (1 + d) (by omega) (by omega)
        have heq : 1 + (d + 1) = 1 + d + 1 := by omega
        rw [heq]
        omega
    have h_j := h_dec (j - 1) (by omega)
    have heq : 1 + (j - 1) = j := by omega
    rw [heq] at h_j
    exact le_trans h_j (le_max_left (f 1) (f L))

/-- Pure `ℕ` single-crossing weighted sum lemma: if `A` crosses above `B` at most once and `w`
grows faster than `w_0 > 0`, then `∑ w_0 * B ≤ ∑ w_0 * A` implies `∑ w * B ≤ ∑ w * A`. -/
lemma weighted_sum_le_of_single_crossing {s : ℕ} (A B w w_0 : ℕ → ℕ)
    (hw0_pos : ∀ u ≤ s, 0 < w_0 u)
    (h_cross : ∀ u < s, B u < A u → B (u + 1) < A (u + 1))
    (h_weight : ∀ u < s, w_0 (u + 1) * w u ≤ w_0 u * w (u + 1))
    (h_sum : ∑ u ∈ Finset.range (s + 1), w_0 u * B u ≤
             ∑ u ∈ Finset.range (s + 1), w_0 u * A u) :
    ∑ u ∈ Finset.range (s + 1), w u * B u ≤
    ∑ u ∈ Finset.range (s + 1), w u * A u := by
  have h_cross_le : ∀ u v, u ≤ v → v ≤ s → B u < A u → B v ≤ A v := by
    intro u v huv hvs hlt
    suffices B v < A v by omega
    obtain ⟨k, rfl⟩ : ∃ k, v = u + k := ⟨v - u, by omega⟩
    clear huv
    induction k with
    | zero =>
      simpa using hlt
    | succ k ih =>
      have ih' := ih (by omega)
      have hstep := h_cross (u + k) (by omega) ih'
      have heq2 : u + (k + 1) = u + k + 1 := by omega
      rw [heq2]
      exact hstep
  have h_weight_le : ∀ u v, u ≤ v → v ≤ s → w_0 v * w u ≤ w_0 u * w v := by
    intro u v huv
    obtain ⟨k, rfl⟩ : ∃ k, v = u + k := ⟨v - u, by omega⟩
    clear huv
    induction k with
    | zero =>
      intro _
      simp [mul_comm]
    | succ k ih =>
      intro huks
      have ih' := ih (by omega)
      have hstep := h_weight (u + k) (by omega)
      have hpos : 0 < w_0 (u + k) := hw0_pos (u + k) (by omega)
      have hmul : w_0 (u + k + 1) * w u * w_0 (u + k) ≤
          w_0 u * w (u + k + 1) * w_0 (u + k) := by
        calc w_0 (u + k + 1) * w u * w_0 (u + k)
          _ = w_0 (u + k + 1) * (w_0 (u + k) * w u) := by ring
          _ ≤ w_0 (u + k + 1) * (w_0 u * w (u + k)) := Nat.mul_le_mul_left _ ih'
          _ = w_0 u * (w_0 (u + k + 1) * w (u + k)) := by ring
          _ ≤ w_0 u * (w_0 (u + k) * w (u + k + 1)) := Nat.mul_le_mul_left _ hstep
          _ = w_0 u * w (u + k + 1) * w_0 (u + k) := by ring
      have heq : u + (k + 1) = u + k + 1 := by omega
      rw [heq]
      exact Nat.le_of_mul_le_mul_right hmul hpos
  by_cases h_ex : ∃ u ∈ Finset.range (s + 1), B u < A u
  · let P : ℕ → Prop := fun u ↦ u ∈ Finset.range (s + 1) ∧ B u < A u
    have hP : ∃ u, P u := h_ex
    let u0 := Nat.find hP
    have hu0_spec : P u0 := Nat.find_spec hP
    have hu0_s : u0 ≤ s := by
      have := Finset.mem_range.mp hu0_spec.1
      omega
    have hu0_min : ∀ u < u0, A u ≤ B u := by
      intro u hu
      have hnot := Nat.find_min hP hu
      simp only [P, Finset.mem_range, not_and, not_lt] at hnot
      exact hnot (by omega)
    have hu0_ge : ∀ u, u0 ≤ u → u ≤ s → B u ≤ A u := by
      intro u hu hs'
      exact h_cross_le u0 u hu hs' hu0_spec.2
    have h_split : ∀ f : ℕ → ℕ,
        ∑ u ∈ Finset.range (s + 1), f u =
          ∑ u ∈ Finset.range u0, f u + ∑ u ∈ Finset.Ico u0 (s + 1), f u := by
      intro f
      rw [← Finset.sum_union]
      · congr 1
        ext u
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      · rw [Finset.disjoint_iff_ne]
        intro a ha b hb
        simp only [Finset.mem_range, Finset.mem_Ico] at ha hb
        omega
    have h_w0_ineq :
        ∑ u ∈ Finset.range u0, w_0 u * (B u - A u) ≤
        ∑ u ∈ Finset.Ico u0 (s + 1), w_0 u * (A u - B u) := by
      have hB_split := h_split (fun u ↦ w_0 u * B u)
      have hA_split := h_split (fun u ↦ w_0 u * A u)
      have h_left : ∑ u ∈ Finset.range u0, w_0 u * B u =
          ∑ u ∈ Finset.range u0, w_0 u * A u +
          ∑ u ∈ Finset.range u0, w_0 u * (B u - A u) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun u hu ↦ ?_)
        rw [Finset.mem_range] at hu
        have hle := hu0_min u hu
        rw [← mul_add, Nat.add_sub_of_le hle]
      have h_right : ∑ u ∈ Finset.Ico u0 (s + 1), w_0 u * A u =
          ∑ u ∈ Finset.Ico u0 (s + 1), w_0 u * B u +
          ∑ u ∈ Finset.Ico u0 (s + 1), w_0 u * (A u - B u) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun u hu ↦ ?_)
        rw [Finset.mem_Ico] at hu
        have hle := hu0_ge u hu.1 (by omega)
        rw [← mul_add, Nat.add_sub_of_le hle]
      linarith
    have h_left_w :
        w_0 u0 * ∑ u ∈ Finset.range u0, w u * (B u - A u) ≤
        w u0 * ∑ u ∈ Finset.range u0, w_0 u * (B u - A u) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun u hu ↦ ?_)
      rw [Finset.mem_range] at hu
      have hw := h_weight_le u u0 (by omega) hu0_s
      calc w_0 u0 * (w u * (B u - A u))
        _ = (w_0 u0 * w u) * (B u - A u) := by ring
        _ ≤ (w_0 u * w u0) * (B u - A u) := Nat.mul_le_mul_right _ hw
        _ = w u0 * (w_0 u * (B u - A u)) := by ring
    have h_right_w :
        w u0 * ∑ u ∈ Finset.Ico u0 (s + 1), w_0 u * (A u - B u) ≤
        w_0 u0 * ∑ u ∈ Finset.Ico u0 (s + 1), w u * (A u - B u) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun u hu ↦ ?_)
      rw [Finset.mem_Ico] at hu
      have hw := h_weight_le u0 u hu.1 (by omega)
      calc w u0 * (w_0 u * (A u - B u))
        _ = (w_0 u * w u0) * (A u - B u) := by ring
        _ ≤ (w_0 u0 * w u) * (A u - B u) := Nat.mul_le_mul_right _ hw
        _ = w_0 u0 * (w u * (A u - B u)) := by ring
    have h_comb :
        w_0 u0 * ∑ u ∈ Finset.range u0, w u * (B u - A u) ≤
        w_0 u0 * ∑ u ∈ Finset.Ico u0 (s + 1), w u * (A u - B u) := by
      calc w_0 u0 * ∑ u ∈ Finset.range u0, w u * (B u - A u)
        _ ≤ w u0 * ∑ u ∈ Finset.range u0, w_0 u * (B u - A u) := h_left_w
        _ ≤ w u0 * ∑ u ∈ Finset.Ico u0 (s + 1), w_0 u * (A u - B u) :=
            Nat.mul_le_mul_left _ h_w0_ineq
        _ ≤ w_0 u0 * ∑ u ∈ Finset.Ico u0 (s + 1), w u * (A u - B u) := h_right_w
    have h_w_ineq :
        ∑ u ∈ Finset.range u0, w u * (B u - A u) ≤
        ∑ u ∈ Finset.Ico u0 (s + 1), w u * (A u - B u) :=
      Nat.le_of_mul_le_mul_left h_comb (hw0_pos u0 hu0_s)
    have hB_split := h_split (fun u ↦ w u * B u)
    have hA_split := h_split (fun u ↦ w u * A u)
    have h_left2 : ∑ u ∈ Finset.range u0, w u * B u =
        ∑ u ∈ Finset.range u0, w u * A u +
        ∑ u ∈ Finset.range u0, w u * (B u - A u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u hu ↦ ?_)
      rw [Finset.mem_range] at hu
      have hle := hu0_min u hu
      rw [← mul_add, Nat.add_sub_of_le hle]
    have h_right2 : ∑ u ∈ Finset.Ico u0 (s + 1), w u * A u =
        ∑ u ∈ Finset.Ico u0 (s + 1), w u * B u +
        ∑ u ∈ Finset.Ico u0 (s + 1), w u * (A u - B u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u hu ↦ ?_)
      rw [Finset.mem_Ico] at hu
      have hle := hu0_ge u hu.1 (by omega)
      rw [← mul_add, Nat.add_sub_of_le hle]
    linarith
  · push Not at h_ex
    have h_eq : ∀ u ∈ Finset.range (s + 1), A u = B u := by
      by_contra h_not
      push Not at h_not
      rcases h_not with ⟨u0, hu0, hne⟩
      have hlt : A u0 < B u0 := lt_of_le_of_ne (h_ex u0 hu0) hne
      have hpos : w_0 u0 * A u0 < w_0 u0 * B u0 :=
        Nat.mul_lt_mul_of_pos_left hlt (hw0_pos u0 (by rw [Finset.mem_range] at hu0; omega))
      have hsum_lt : ∑ u ∈ Finset.range (s + 1), w_0 u * A u <
          ∑ u ∈ Finset.range (s + 1), w_0 u * B u := by
        refine Finset.sum_lt_sum (fun u hu ↦ ?_) ⟨u0, hu0, hpos⟩
        exact Nat.mul_le_mul_left _ (h_ex u hu)
      omega
    have h_sum_eq : ∑ u ∈ Finset.range (s + 1), w u * B u =
        ∑ u ∈ Finset.range (s + 1), w u * A u := by
      refine Finset.sum_congr rfl (fun u hu ↦ ?_)
      rw [h_eq u hu]
    omega

/- ## 5. Single-Crossing of `(A u, B u)` and Quasi-Convexity for `2 * x ≤ s` -/

lemma choose_succ_top_mul (X m : ℕ) :
    (X + 1 - m) * (X + 1).choose m = (X + 1) * X.choose m := by
  have h1 := Nat.add_one_mul_choose_eq X m
  have h2 := Nat.choose_succ_right_eq (X + 1) m
  linarith

lemma M_val_choose_ratio_mono (s j u : ℕ) (hj : 2 ≤ j) (hs : 1 ≤ s) :
    (M_val s (j - 1) + u).choose (j - 1) * (M_val s j).choose j ≤
    (M_val s (j - 1)).choose (j - 1) * (M_val s j + u).choose j := by
  induction u with
  | zero =>
    simp [mul_comm]
  | succ u ih =>
    have hM1 : M_val s (j - 1) + (u + 1) = (M_val s (j - 1) + u) + 1 := by omega
    have hM2 : M_val s j + (u + 1) = (M_val s j + u) + 1 := by omega
    have hpos1 : 1 ≤ (j - 1) * (s + 1) := Nat.mul_pos (by omega) (by omega)
    have hpos2 : 1 ≤ j * (s + 1) := Nat.mul_pos (by omega) (by omega)
    have hsub1 : (M_val s (j - 1) + u) + 1 - (j - 1) = (j - 1) * s + u := by
      dsimp [M_val]
      have : (j - 1) * (s + 1) = (j - 1) * s + (j - 1) := by ring
      omega
    have htop1 : (M_val s (j - 1) + u) + 1 = (j - 1) * s + (j - 1) + u := by
      dsimp [M_val]
      have : (j - 1) * (s + 1) = (j - 1) * s + (j - 1) := by ring
      omega
    have hsub2 : (M_val s j + u) + 1 - j = j * s + u := by
      dsimp [M_val]
      have : j * (s + 1) = j * s + j := by ring
      omega
    have htop2 : (M_val s j + u) + 1 = j * s + j + u := by
      dsimp [M_val]
      have : j * (s + 1) = j * s + j := by ring
      omega
    have hstep1 : ((j - 1) * s + u) * (M_val s (j - 1) + (u + 1)).choose (j - 1) =
        ((j - 1) * s + (j - 1) + u) * (M_val s (j - 1) + u).choose (j - 1) := by
      have h := choose_succ_top_mul (M_val s (j - 1) + u) (j - 1)
      rw [hsub1] at h
      conv_rhs at h => rw [htop1]
      rw [← hM1] at h
      exact h
    have hstep2 : (j * s + u) * (M_val s j + (u + 1)).choose j =
        (j * s + j + u) * (M_val s j + u).choose j := by
      have h := choose_succ_top_mul (M_val s j + u) j
      rw [hsub2] at h
      conv_rhs at h => rw [htop2]
      rw [← hM2] at h
      exact h
    have h_factor : ((j - 1) * s + (j - 1) + u) * (j * s + u) ≤
        ((j - 1) * s + u) * (j * s + j + u) := by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      have hj1 : j' + 2 - 1 = j' + 1 := by omega
      rw [hj1]
      nlinarith
    have h_mul :
        ((j - 1) * s + u) * (j * s + u) *
          ((M_val s (j - 1) + (u + 1)).choose (j - 1) * (M_val s j).choose j) ≤
        ((j - 1) * s + u) * (j * s + u) *
          ((M_val s (j - 1)).choose (j - 1) * (M_val s j + (u + 1)).choose j) := by
      calc ((j - 1) * s + u) * (j * s + u) *
            ((M_val s (j - 1) + (u + 1)).choose (j - 1) * (M_val s j).choose j)
        _ = (j * s + u) * (((j - 1) * s + u) * (M_val s (j - 1) + (u + 1)).choose (j - 1)) *
              (M_val s j).choose j := by ring
        _ = (j * s + u) * (((j - 1) * s + (j - 1) + u) * (M_val s (j - 1) + u).choose (j - 1)) *
              (M_val s j).choose j := by rw [hstep1]
        _ = (((j - 1) * s + (j - 1) + u) * (j * s + u)) *
              ((M_val s (j - 1) + u).choose (j - 1) * (M_val s j).choose j) := by ring
        _ ≤ (((j - 1) * s + u) * (j * s + j + u)) *
              ((M_val s (j - 1)).choose (j - 1) * (M_val s j + u).choose j) :=
            Nat.mul_le_mul h_factor ih
        _ = ((j - 1) * s + u) * (M_val s (j - 1)).choose (j - 1) *
              ((j * s + j + u) * (M_val s j + u).choose j) := by ring
        _ = ((j - 1) * s + u) * (M_val s (j - 1)).choose (j - 1) *
              ((j * s + u) * (M_val s j + (u + 1)).choose j) := by rw [← hstep2]
        _ = ((j - 1) * s + u) * (j * s + u) *
              ((M_val s (j - 1)).choose (j - 1) * (M_val s j + (u + 1)).choose j) := by ring
    have h_pos : 0 < ((j - 1) * s + u) * (j * s + u) := by
      refine Nat.mul_pos ?_ ?_
      · have : 1 ≤ (j - 1) * s := Nat.mul_pos (by omega) hs
        omega
      · have : 1 ≤ j * s := Nat.mul_pos (by omega) hs
        omega
    exact Nat.le_of_mul_le_mul_left h_mul h_pos

lemma M_val_choose_weight_step (s j u : ℕ) (hj : 1 ≤ j) (hs : 1 ≤ s) :
    (s + (u + 1)) * (M_val s j + u).choose j ≤
    (s + u) * (M_val s j + (u + 1)).choose j := by
  have hM : M_val s j + (u + 1) = (M_val s j + u) + 1 := by omega
  have hpos : 1 ≤ j * (s + 1) := Nat.mul_pos hj (by omega)
  have hsub : (M_val s j + u) + 1 - j = j * s + u := by
    dsimp [M_val]
    have : j * (s + 1) = j * s + j := by ring
    omega
  have htop : (M_val s j + u) + 1 = j * s + j + u := by
    dsimp [M_val]
    have : j * (s + 1) = j * s + j := by ring
    omega
  have hstep : (j * s + u) * (M_val s j + (u + 1)).choose j =
      (j * s + j + u) * (M_val s j + u).choose j := by
    have h := choose_succ_top_mul (M_val s j + u) j
    rw [hsub] at h
    conv_rhs at h => rw [htop]
    rw [← hM] at h
    exact h
  have h_factor : (j * s + u) * (s + (u + 1)) ≤ (s + u) * (j * s + j + u) := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    nlinarith
  have h_mul : (j * s + u) * ((s + (u + 1)) * (M_val s j + u).choose j) ≤
      (j * s + u) * ((s + u) * (M_val s j + (u + 1)).choose j) := by
    calc (j * s + u) * ((s + (u + 1)) * (M_val s j + u).choose j)
      _ = ((j * s + u) * (s + (u + 1))) * (M_val s j + u).choose j := by ring
      _ ≤ ((s + u) * (j * s + j + u)) * (M_val s j + u).choose j :=
          Nat.mul_le_mul_right _ h_factor
      _ = (s + u) * ((j * s + j + u) * (M_val s j + u).choose j) := by ring
      _ = (s + u) * ((j * s + u) * (M_val s j + (u + 1)).choose j) := by rw [← hstep]
      _ = (j * s + u) * ((s + u) * (M_val s j + (u + 1)).choose j) := by ring
  have h_pos : 0 < j * s + u := by
    have : 1 ≤ j * s := Nat.mul_pos hj hs
    omega
  exact Nat.le_of_mul_le_mul_left h_mul h_pos

/-- The positive term `A(u)` in `D(u) = A(u) - B(u)`. -/
def A_term (d s x u : ℕ) : ℕ :=
  (d * (s + 1) + x).choose d * ((d - 1) * (s + 1) + x - 1 - u).choose (d - 2)

/-- The negative term `B(u)` in `D(u) = A(u) - B(u)`. -/
def B_term (d s x u : ℕ) : ℕ :=
  ((d - 1) * (s + 1) + x).choose (d - 1) * (d * (s + 1) + x - 1 - u).choose (d - 1)

lemma single_crossing_AB (d s x : ℕ) (hd : 2 ≤ d) (hs : 1 ≤ s) :
    ∀ u < s, B_term d s x u < A_term d s x u → B_term d s x (u + 1) < A_term d s x (u + 1) := by
  intro u hu hlt
  let N := d * (s + 1) + x
  let N1 := (d - 1) * (s + 1) + x
  have hN1_ge : s + 1 ≤ N1 := by
    dsimp [N1]
    have : 1 * (s + 1) ≤ (d - 1) * (s + 1) := Nat.mul_le_mul_right (s + 1) (by omega)
    omega
  have hN_ge : 2 * (s + 1) ≤ N := by
    dsimp [N]
    have : 2 * (s + 1) ≤ d * (s + 1) := Nat.mul_le_mul_right (s + 1) hd
    omega
  have hstepA : (N1 - 1 - u) * A_term d s x (u + 1) = (N1 - 1 - u - (d - 2)) * A_term d s x u := by
    unfold A_term
    change (N1 - 1 - u) * (N.choose d * (N1 - 1 - (u + 1)).choose (d - 2)) =
      (N1 - 1 - u - (d - 2)) * (N.choose d * (N1 - 1 - u).choose (d - 2))
    have hX : N1 - 1 - u = (N1 - 1 - (u + 1)) + 1 := by omega
    have h := choose_succ_top_mul (N1 - 1 - (u + 1)) (d - 2)
    rw [← hX] at h
    calc (N1 - 1 - u) * (N.choose d * (N1 - 1 - (u + 1)).choose (d - 2))
      _ = N.choose d * ((N1 - 1 - u) * (N1 - 1 - (u + 1)).choose (d - 2)) := by ring
      _ = N.choose d * ((N1 - 1 - u - (d - 2)) * (N1 - 1 - u).choose (d - 2)) := by rw [← h]
      _ = (N1 - 1 - u - (d - 2)) * (N.choose d * (N1 - 1 - u).choose (d - 2)) := by ring
  have hstepB : (N - 1 - u) * B_term d s x (u + 1) = (N - 1 - u - (d - 1)) * B_term d s x u := by
    unfold B_term
    change (N - 1 - u) * (N1.choose (d - 1) * (N - 1 - (u + 1)).choose (d - 1)) =
      (N - 1 - u - (d - 1)) * (N1.choose (d - 1) * (N - 1 - u).choose (d - 1))
    have hX : N - 1 - u = (N - 1 - (u + 1)) + 1 := by omega
    have h := choose_succ_top_mul (N - 1 - (u + 1)) (d - 1)
    rw [← hX] at h
    calc (N - 1 - u) * (N1.choose (d - 1) * (N - 1 - (u + 1)).choose (d - 1))
      _ = N1.choose (d - 1) * ((N - 1 - u) * (N - 1 - (u + 1)).choose (d - 1)) := by ring
      _ = N1.choose (d - 1) * ((N - 1 - u - (d - 1)) * (N - 1 - u).choose (d - 1)) := by rw [← h]
      _ = (N - 1 - u - (d - 1)) * (N1.choose (d - 1) * (N - 1 - u).choose (d - 1)) := by ring
  have h_coeff : (N - 1 - u - (d - 1)) * (N1 - 1 - u) ≤
      (N1 - 1 - u - (d - 2)) * (N - 1 - u) := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
    obtain ⟨w, rfl⟩ : ∃ w, s = u + 1 + w := ⟨s - 1 - u, by omega⟩
    have h1 : N - 1 - u - (d' + 2 - 1) = d' * (u + 1 + w) + u + 2 + 2 * w + x := by
      dsimp [N]
      have : (d' + 2) * (u + 1 + w + 1) = d' * (u + 1 + w) + d' + 2 * u + 2 * w + 4 := by ring
      omega
    have h2 : N1 - 1 - u = d' * (u + 1 + w) + d' + 1 + w + x := by
      dsimp [N1]
      have : (d' + 1) * (u + 1 + w + 1) = d' * (u + 1 + w) + d' + u + w + 2 := by ring
      omega
    have h3 : N1 - 1 - u - (d' + 2 - 2) = d' * (u + 1 + w) + 1 + w + x := by
      omega
    have h4 : N - 1 - u = d' * (u + 1 + w) + d' + u + 3 + 2 * w + x := by
      dsimp [N]
      have : (d' + 2) * (u + 1 + w + 1) = d' * (u + 1 + w) + d' + 2 * u + 2 * w + 4 := by ring
      omega
    rw [h1, h3, h2, h4]
    nlinarith
  have h_pos_A : 0 < N1 - 1 - u - (d - 2) := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
    dsimp [N1]
    have : (d' + 1) * (s + 1) = d' * s + d' + s + 1 := by ring
    omega
  have h_pos_N : 0 < N - 1 - u := by omega
  have h_mul_lt :
      ((N - 1 - u) * (N1 - 1 - u)) * B_term d s x (u + 1) <
      ((N - 1 - u) * (N1 - 1 - u)) * A_term d s x (u + 1) := by
    calc ((N - 1 - u) * (N1 - 1 - u)) * B_term d s x (u + 1)
      _ = (N1 - 1 - u) * ((N - 1 - u) * B_term d s x (u + 1)) := by ring
      _ = (N1 - 1 - u) * ((N - 1 - u - (d - 1)) * B_term d s x u) := by rw [hstepB]
      _ = ((N - 1 - u - (d - 1)) * (N1 - 1 - u)) * B_term d s x u := by ring
      _ ≤ ((N1 - 1 - u - (d - 2)) * (N - 1 - u)) * B_term d s x u :=
          Nat.mul_le_mul_right _ h_coeff
      _ < ((N1 - 1 - u - (d - 2)) * (N - 1 - u)) * A_term d s x u :=
          Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos h_pos_A h_pos_N)
      _ = (N - 1 - u) * ((N1 - 1 - u - (d - 2)) * A_term d s x u) := by ring
      _ = (N - 1 - u) * ((N1 - 1 - u) * A_term d s x (u + 1)) := by rw [← hstepA]
      _ = ((N - 1 - u) * (N1 - 1 - u)) * A_term d s x (u + 1) := by ring
  exact lt_of_mul_lt_mul_left h_mul_lt (Nat.zero_le _)

/-- Rising product `∏ i ∈ range k, (X + 1 + i - m)`. -/
def P_prod (X m k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, (X + 1 + i - m)

lemma P_prod_mul_choose (X m k : ℕ) :
    P_prod X m k * (X + k).choose m = P_prod X 0 k * X.choose m := by
  induction k with
  | zero =>
    simp [P_prod]
  | succ k ih =>
    unfold P_prod at ih ⊢
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    simp only [Nat.sub_zero] at ih ⊢
    have hstep := choose_succ_top_mul (X + k) m
    have heq1 : X + 1 + k = X + k + 1 := by omega
    have heq2 : X + (k + 1) = X + k + 1 := by omega
    rw [heq1, heq2]
    calc (∏ i ∈ Finset.range k, (X + 1 + i - m)) * (X + k + 1 - m) * (X + k + 1).choose m
      _ = (∏ i ∈ Finset.range k, (X + 1 + i - m)) *
            ((X + k + 1 - m) * (X + k + 1).choose m) := by ring
      _ = (∏ i ∈ Finset.range k, (X + 1 + i - m)) *
            ((X + k + 1) * (X + k).choose m) := by rw [hstep]
      _ = ((∏ i ∈ Finset.range k, (X + 1 + i - m)) * (X + k).choose m) * (X + k + 1) := by ring
      _ = ((∏ i ∈ Finset.range k, (X + 1 + i)) * X.choose m) * (X + k + 1) := by rw [ih]
      _ = (∏ i ∈ Finset.range k, (X + 1 + i)) * (X + k + 1) * X.choose m := by ring

lemma mul_le_mul_of_le_of_le_of_add_le {a b c d : ℕ}
    (hda : d ≤ a) (hdb : d ≤ b) (hadd : c + d ≤ a + b) :
    c * d ≤ a * b := by
  obtain ⟨u, rfl⟩ : ∃ u, a = d + u := ⟨a - d, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, b = d + v := ⟨b - d, by omega⟩
  by_cases hcd : c ≤ d + u + v
  · obtain ⟨w, hw⟩ : ∃ w, d + u + v = c + w := ⟨d + u + v - c, by omega⟩
    nlinarith
  · omega

lemma pair_P_Q_le (d s x i : ℕ) (hd : 2 ≤ d) (hx : 2 * x ≤ s) (hi : i ≤ s) :
    let D0 := (d - 1) * s + x
    let A := D0 + d - 1
    let P := fun u ↦ (A - u) * (D0 + u)
    let Q := fun u ↦ (A + 1 + u) * (D0 - u)
    Q i * Q (s - i) ≤ P i * P (s - i) := by
  intro D0 A P Q
  wlog his : 2 * i ≤ s generalizing i
  · have h_symm := this (s - i) (by omega) (by omega)
    have hsi : s - (s - i) = i := by omega
    rw [hsi] at h_symm
    calc Q i * Q (s - i)
      _ = Q (s - i) * Q i := mul_comm _ _
      _ ≤ P (s - i) * P i := h_symm
      _ = P i * P (s - i) := mul_comm _ _
  obtain ⟨d', hd'⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, s = 2 * i + w := ⟨s - 2 * i, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z, i + w = x + z := ⟨i + w - x, by omega⟩
  let K := d' * s
  have hD0 : D0 = K + 2 * i + w + x := by
    dsimp [D0, K]
    have hd1 : d - 1 = d' + 1 := by omega
    rw [hd1]
    have : (d' + 1) * s = d' * s + s := by ring
    omega
  have hA : A = D0 + d' + 1 := by
    dsimp [A]
    omega
  have hPi : P i = (K + 2 * x + z + d' + 1) * (K + 3 * i + w + x) := by
    dsimp [P]
    have h1 : A - i = K + 2 * x + z + d' + 1 := by omega
    have h2 : D0 + i = K + 3 * i + w + x := by omega
    rw [h1, h2]
  have hPsi : P (s - i) = (K + i + x + d' + 1) * (K + 3 * i + 2 * w + x) := by
    dsimp [P]
    have h1 : A - (s - i) = K + i + x + d' + 1 := by omega
    have h2 : D0 + (s - i) = K + 3 * i + 2 * w + x := by omega
    rw [h1, h2]
  have hQi : Q i = (K + 3 * i + w + x + d' + 2) * (K + 2 * x + z) := by
    dsimp [Q]
    have h1 : A + 1 + i = K + 3 * i + w + x + d' + 2 := by omega
    have h2 : D0 - i = K + 2 * x + z := by omega
    rw [h1, h2]
  have hQsi : Q (s - i) = (K + 3 * i + 2 * w + x + d' + 2) * (K + i + x) := by
    dsimp [Q]
    have h1 : A + 1 + (s - i) = K + 3 * i + 2 * w + x + d' + 2 := by omega
    have h2 : D0 - (s - i) = K + i + x := by omega
    rw [h1, h2]
  rw [hPi, hPsi, hQi, hQsi]
  have hK : K = d' * (2 * i + w) := by
    dsimp [K]
    rw [hw]
  have h_w : 2 * x ≤ 2 * i + w := by omega
  refine mul_le_mul_of_le_of_le_of_add_le ?_ ?_ ?_
  · nlinarith
  · nlinarith
  · nlinarith

lemma choose_mul_choose_le_of_two_mul_le (d s x : ℕ) (hd : 2 ≤ d) (hs : 1 ≤ s) (hx : 2 * x ≤ s) :
    let N := d * (s + 1) + x
    let N1 := (d - 1) * (s + 1) + x
    let N2 := (d - 2) * (s + 1) + x
    N.choose d * N2.choose (d - 1) ≤ N1.choose (d - 1) * N1.choose d := by
  intro N N1 N2
  let D0 := (d - 1) * s + x
  let A := D0 + d - 1
  let P := fun u ↦ (A - u) * (D0 + u)
  let Q := fun u ↦ (A + 1 + u) * (D0 - u)
  have h_sq :
      (∏ i ∈ Finset.range (s + 1), Q i) * (∏ i ∈ Finset.range (s + 1), Q i) ≤
      (∏ i ∈ Finset.range (s + 1), P i) * (∏ i ∈ Finset.range (s + 1), P i) := by
    have hQ_rev : ∏ i ∈ Finset.range (s + 1), Q (s - i) = ∏ i ∈ Finset.range (s + 1), Q i := by
      simpa using Finset.prod_range_reflect Q (s + 1)
    have hP_rev : ∏ i ∈ Finset.range (s + 1), P (s - i) = ∏ i ∈ Finset.range (s + 1), P i := by
      simpa using Finset.prod_range_reflect P (s + 1)
    calc (∏ i ∈ Finset.range (s + 1), Q i) * (∏ i ∈ Finset.range (s + 1), Q i)
      _ = (∏ i ∈ Finset.range (s + 1), Q i) * (∏ i ∈ Finset.range (s + 1), Q (s - i)) := by
          rw [hQ_rev]
      _ = ∏ i ∈ Finset.range (s + 1), (Q i * Q (s - i)) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ i ∈ Finset.range (s + 1), (P i * P (s - i)) := by
          refine Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) (fun i hi ↦ ?_)
          rw [Finset.mem_range] at hi
          exact pair_P_Q_le d s x i hd hx (by omega)
      _ = (∏ i ∈ Finset.range (s + 1), P i) * (∏ i ∈ Finset.range (s + 1), P (s - i)) :=
          Finset.prod_mul_distrib
      _ = (∏ i ∈ Finset.range (s + 1), P i) * (∏ i ∈ Finset.range (s + 1), P i) := by
          rw [hP_rev]
  have hQP : ∏ i ∈ Finset.range (s + 1), Q i ≤ ∏ i ∈ Finset.range (s + 1), P i :=
    Nat.mul_self_le_mul_self_iff.mp h_sq
  obtain ⟨d', hd'⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  have hP1 : P_prod N1 d (s + 1) = ∏ i ∈ Finset.range (s + 1), (D0 + i) := by
    unfold P_prod
    refine Finset.prod_congr rfl (fun i hi ↦ ?_)
    dsimp [N1, D0]
    have hd1 : d - 1 = d' + 1 := by omega
    rw [hd1, hd']
    have : (d' + 1) * (s + 1) = (d' + 1) * s + d' + 1 := by ring
    omega
  have hP2 : P_prod N2 0 (s + 1) = ∏ i ∈ Finset.range (s + 1), (A - i) := by
    rw [← Finset.prod_range_reflect (fun i ↦ A - i) (s + 1)]
    unfold P_prod
    refine Finset.prod_congr rfl (fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    dsimp [N2, A, D0]
    have hd1 : d - 1 = d' + 1 := by omega
    have hd2 : d - 2 = d' := by omega
    rw [hd1, hd2, hd']
    have : (d' + 1) * s = d' * s + s := by ring
    have : d' * (s + 1) = d' * s + d' := by ring
    omega
  have hQ1 : P_prod N1 0 (s + 1) = ∏ i ∈ Finset.range (s + 1), (A + 1 + i) := by
    unfold P_prod
    refine Finset.prod_congr rfl (fun i hi ↦ ?_)
    dsimp [N1, A, D0]
    have hd1 : d - 1 = d' + 1 := by omega
    rw [hd1, hd']
    have : (d' + 1) * (s + 1) = (d' + 1) * s + d' + 1 := by ring
    omega
  have hQ2 : P_prod N2 (d - 1) (s + 1) = ∏ i ∈ Finset.range (s + 1), (D0 - i) := by
    rw [← Finset.prod_range_reflect (fun i ↦ D0 - i) (s + 1)]
    unfold P_prod
    refine Finset.prod_congr rfl (fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    dsimp [N2, D0]
    have hd1 : d - 1 = d' + 1 := by omega
    have hd2 : d - 2 = d' := by omega
    rw [hd1, hd2]
    have : (d' + 1) * s = d' * s + s := by ring
    have : d' * (s + 1) = d' * s + d' := by ring
    omega
  have hprodP : P_prod N2 0 (s + 1) * P_prod N1 d (s + 1) = ∏ i ∈ Finset.range (s + 1), P i := by
    rw [hP2, hP1, ← Finset.prod_mul_distrib]
  have hprodQ : P_prod N1 0 (s + 1) * P_prod N2 (d - 1) (s + 1) =
      ∏ i ∈ Finset.range (s + 1), Q i := by
    rw [hQ1, hQ2, ← Finset.prod_mul_distrib]
  have hN1_add : N1 + (s + 1) = N := by
    dsimp [N1, N]
    have hd1 : d - 1 = d' + 1 := by omega
    rw [hd1, hd']
    ring
  have hN2_add : N2 + (s + 1) = N1 := by
    dsimp [N2, N1]
    have hd1 : d - 1 = d' + 1 := by omega
    have hd2 : d - 2 = d' := by omega
    rw [hd1, hd2]
    ring
  have hrel1 := P_prod_mul_choose N1 d (s + 1)
  rw [hN1_add] at hrel1
  have hrel2 := P_prod_mul_choose N2 (d - 1) (s + 1)
  rw [hN2_add] at hrel2
  have h_eq :
      (∏ i ∈ Finset.range (s + 1), P i) * (N.choose d * N2.choose (d - 1)) =
      (∏ i ∈ Finset.range (s + 1), Q i) * (N1.choose (d - 1) * N1.choose d) := by
    calc (∏ i ∈ Finset.range (s + 1), P i) * (N.choose d * N2.choose (d - 1))
      _ = (P_prod N2 0 (s + 1) * P_prod N1 d (s + 1)) *
            (N.choose d * N2.choose (d - 1)) := by rw [hprodP]
      _ = (P_prod N2 0 (s + 1) * N2.choose (d - 1)) *
            (P_prod N1 d (s + 1) * N.choose d) := by ring
      _ = (P_prod N2 (d - 1) (s + 1) * N1.choose (d - 1)) *
            (P_prod N1 0 (s + 1) * N1.choose d) := by rw [← hrel2, hrel1]
      _ = (P_prod N1 0 (s + 1) * P_prod N2 (d - 1) (s + 1)) *
            (N1.choose (d - 1) * N1.choose d) := by ring
      _ = (∏ i ∈ Finset.range (s + 1), Q i) * (N1.choose (d - 1) * N1.choose d) := by rw [hprodQ]
  have h_le :
      (∏ i ∈ Finset.range (s + 1), P i) * (N.choose d * N2.choose (d - 1)) ≤
      (∏ i ∈ Finset.range (s + 1), P i) * (N1.choose (d - 1) * N1.choose d) := by
    rw [h_eq]
    exact Nat.mul_le_mul_right _ hQP
  have hP_pos : 0 < ∏ i ∈ Finset.range (s + 1), P i := by
    rw [← hprodP]
    refine Nat.mul_pos ?_ ?_
    · rw [hP2]
      refine Finset.prod_pos (fun i hi ↦ ?_)
      rw [Finset.mem_range] at hi
      dsimp [A, D0]
      have : 1 * s ≤ (d - 1) * s := Nat.mul_le_mul_right s (by omega)
      omega
    · rw [hP1]
      refine Finset.prod_pos (fun i hi ↦ ?_)
      dsimp [D0]
      have : 1 ≤ (d - 1) * s := Nat.mul_pos (by omega) hs
      omega
  exact Nat.le_of_mul_le_mul_left h_le hP_pos

lemma sum_B_term_le_sum_A_term_of_two_mul_le (d s x : ℕ) (hd : 2 ≤ d) (hs : 1 ≤ s)
    (hx : 2 * x ≤ s) :
    ∑ u ∈ Finset.range (s + 1), B_term d s x u ≤
    ∑ u ∈ Finset.range (s + 1), A_term d s x u := by
  let N := d * (s + 1) + x
  let N1 := (d - 1) * (s + 1) + x
  let N2 := (d - 2) * (s + 1) + x
  have hN1_ge : s + 1 ≤ N1 := by
    dsimp [N1]
    have : 1 * (s + 1) ≤ (d - 1) * (s + 1) := Nat.mul_le_mul_right (s + 1) (by omega)
    omega
  have hN_ge : s + 1 ≤ N := by
    dsimp [N]
    have : 1 * (s + 1) ≤ d * (s + 1) := Nat.mul_le_mul_right (s + 1) (by omega)
    omega
  have hN1_sub : N1 - (s + 1) = N2 := by
    dsimp [N1, N2]
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
    have hd1 : d' + 2 - 1 = d' + 1 := by omega
    have hd2 : d' + 2 - 2 = d' := by omega
    rw [hd1, hd2]
    have : (d' + 1) * (s + 1) = d' * (s + 1) + (s + 1) := by ring
    omega
  have hN_sub : N - (s + 1) = N1 := by
    dsimp [N, N1]
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
    have hd1 : d' + 2 - 1 = d' + 1 := by omega
    rw [hd1]
    have : (d' + 2) * (s + 1) = (d' + 1) * (s + 1) + (s + 1) := by ring
    omega
  have hsumA : ∑ u ∈ Finset.range (s + 1), (N1 - 1 - u).choose (d - 2) + N2.choose (d - 1) =
      N1.choose (d - 1) := by
    have hb := bVal_eq_sum N1 (d - 1) (s + 1) (by omega) hN1_ge
    have hg := gVal_one_add_choose N1 (d - 1) (s + 1) (by omega) hN1_ge
    have hg_eq := gVal_one_eq_bVal N1 (d - 1) (s + 1) (by omega) hN1_ge
    have hd2 : d - 1 - 1 = d - 2 := by omega
    rw [hd2] at hb
    rw [hN1_sub] at hg
    linarith
  have hsumB : ∑ u ∈ Finset.range (s + 1), (N - 1 - u).choose (d - 1) + N1.choose d =
      N.choose d := by
    have hb := bVal_eq_sum N d (s + 1) (by omega) hN_ge
    have hg := gVal_one_add_choose N d (s + 1) (by omega) hN_ge
    have hg_eq := gVal_one_eq_bVal N d (s + 1) (by omega) hN_ge
    rw [hN_sub] at hg
    linarith
  have hA_id :
      ∑ u ∈ Finset.range (s + 1), A_term d s x u + N.choose d * N2.choose (d - 1) =
      N.choose d * N1.choose (d - 1) := by
    unfold A_term
    change ∑ u ∈ Finset.range (s + 1), N.choose d * (N1 - 1 - u).choose (d - 2) +
        N.choose d * N2.choose (d - 1) = N.choose d * N1.choose (d - 1)
    rw [← Finset.mul_sum, ← mul_add, hsumA]
  have hB_id :
      ∑ u ∈ Finset.range (s + 1), B_term d s x u + N1.choose (d - 1) * N1.choose d =
      N.choose d * N1.choose (d - 1) := by
    unfold B_term
    change ∑ u ∈ Finset.range (s + 1), N1.choose (d - 1) * (N - 1 - u).choose (d - 1) +
        N1.choose (d - 1) * N1.choose d = N.choose d * N1.choose (d - 1)
    rw [← Finset.mul_sum, ← mul_add, hsumB, mul_comm]
  have h_ineq := choose_mul_choose_le_of_two_mul_le d s x hd hs hx
  dsimp [N, N1, N2] at h_ineq
  linarith

lemma B_mul_S_le_of_weighted_AB (n r s j x : ℕ) (hj : 2 ≤ j) (hjr : j + 1 ≤ r)
    (hs : 1 ≤ s) (hn : n = r * (s + 1) - 1 + x)
    (h_weighted :
      ∑ u ∈ Finset.range (s + 1), (M_val s j + u).choose j * B_term (r - (j - 1)) s x u ≤
      ∑ u ∈ Finset.range (s + 1), (M_val s j + u).choose j * A_term (r - (j - 1)) s x u) :
    B_val n r s j * S_val n r s (j - 1) ≤ B_val n r s (j - 1) * S_val n r s j := by
  let d := r - (j - 1)
  have hd : 2 ≤ d := by omega
  have hN : n - M_val s (j - 1) = d * (s + 1) + x := by
    dsimp [M_val, d]
    have hpos : 1 ≤ (j - 1) * (s + 1) := Nat.mul_pos (by omega) (by omega)
    have hmul : r * (s + 1) = (j - 1) * (s + 1) + (r - (j - 1)) * (s + 1) := by
      rw [← add_mul, Nat.add_sub_of_le (by omega)]
    omega
  have hN1 : n - M_val s j = (d - 1) * (s + 1) + x := by
    dsimp [M_val, d]
    have hpos : 1 ≤ j * (s + 1) := Nat.mul_pos (by omega) (by omega)
    have hd1 : r - (j - 1) - 1 = r - j := by omega
    rw [hd1]
    have hmul : r * (s + 1) = j * (s + 1) + (r - j) * (s + 1) := by
      rw [← add_mul, Nat.add_sub_of_le (by omega)]
    omega
  have hBS_left :
      B_val n r s j * S_val n r s (j - 1) ≤
      (M_val s (j - 1)).choose (j - 1) *
        ∑ u ∈ Finset.range (s + 1), (M_val s j + u).choose j * B_term d s x u := by
    unfold B_val S_val B_term
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun u hu ↦ ?_)
    have hr1 : r - j = d - 1 := by omega
    have hr2 : r - 1 - (j - 1) = d - 1 := by omega
    have hn1 : n - 1 - M_val s (j - 1) - u = d * (s + 1) + x - 1 - u := by omega
    rw [hN1, hr1, hr2, hn1]
    have h_ratio := M_val_choose_ratio_mono s j u hj hs
    calc (M_val s j).choose j * ((d - 1) * (s + 1) + x).choose (d - 1) *
            ((M_val s (j - 1) + u).choose (j - 1) * (d * (s + 1) + x - 1 - u).choose (d - 1))
      _ = ((M_val s (j - 1) + u).choose (j - 1) * (M_val s j).choose j) *
            (((d - 1) * (s + 1) + x).choose (d - 1) *
              (d * (s + 1) + x - 1 - u).choose (d - 1)) := by ring
      _ ≤ ((M_val s (j - 1)).choose (j - 1) * (M_val s j + u).choose j) *
            (((d - 1) * (s + 1) + x).choose (d - 1) *
              (d * (s + 1) + x - 1 - u).choose (d - 1)) :=
          Nat.mul_le_mul_right _ h_ratio
      _ = (M_val s (j - 1)).choose (j - 1) *
            ((M_val s j + u).choose j *
              (((d - 1) * (s + 1) + x).choose (d - 1) *
                (d * (s + 1) + x - 1 - u).choose (d - 1))) := by ring
  have hBS_right :
      (M_val s (j - 1)).choose (j - 1) *
        ∑ u ∈ Finset.range (s + 1), (M_val s j + u).choose j * A_term d s x u =
      B_val n r s (j - 1) * S_val n r s j := by
    unfold B_val S_val A_term
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u hu ↦ ?_)
    have hr1 : r - (j - 1) = d := rfl
    have hr2 : r - 1 - j = d - 2 := by omega
    have hn1 : n - 1 - M_val s j - u = (d - 1) * (s + 1) + x - 1 - u := by omega
    rw [hN, hr1, hr2, hn1]
    ring
  calc B_val n r s j * S_val n r s (j - 1)
    _ ≤ (M_val s (j - 1)).choose (j - 1) *
          ∑ u ∈ Finset.range (s + 1), (M_val s j + u).choose j * B_term d s x u := hBS_left
    _ ≤ (M_val s (j - 1)).choose (j - 1) *
          ∑ u ∈ Finset.range (s + 1), (M_val s j + u).choose j * A_term d s x u :=
        Nat.mul_le_mul_left _ h_weighted
    _ = B_val n r s (j - 1) * S_val n r s j := hBS_right

lemma B_val_pos (n r s j : ℕ) (hj : 1 ≤ j) (hjr : j ≤ r) (hs : 1 ≤ s)
    (hn : r * (s + 1) - 1 ≤ n) :
    0 < B_val n r s j := by
  unfold B_val
  refine Nat.mul_pos ?_ ?_
  · refine Nat.choose_pos ?_
    dsimp [M_val]
    have : j * 2 ≤ j * (s + 1) := Nat.mul_le_mul_left j (by omega)
    omega
  · refine Nat.choose_pos ?_
    dsimp [M_val]
    have : (r - j) * 2 ≤ (r - j) * (s + 1) := Nat.mul_le_mul_left (r - j) (by omega)
    have hmul : r * (s + 1) = j * (s + 1) + (r - j) * (s + 1) := by
      rw [← add_mul, Nat.add_sub_of_le hjr]
    omega

lemma gVal_qc_step_of_B_mul_S_le (n r s k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ r)
    (hs : 1 ≤ s) (hn : r * (s + 1) - 1 ≤ n)
    (hBS : B_val n r s (k + 1) * S_val n r s k ≤ B_val n r s k * S_val n r s (k + 1))
    (h_inc : gVal n r (M_val s k) k ≤ gVal n r (M_val s (k + 1)) (k + 1)) :
    gVal n r (M_val s (k + 1)) (k + 1) ≤ gVal n r (M_val s (k + 2)) (k + 2) := by
  have hM1 : M_val s (k + 1) ≤ n := by
    dsimp [M_val]
    have : (k + 1) * (s + 1) ≤ r * (s + 1) := Nat.mul_le_mul_right (s + 1) (by omega)
    omega
  have hM2 : M_val s (k + 2) ≤ n := by
    dsimp [M_val]
    have : (k + 2) * (s + 1) ≤ r * (s + 1) := Nat.mul_le_mul_right (s + 1) hk2
    omega
  have hstep1 := gVal_M_val_step n r s k hk1 (by omega) hM1
  have hstep2 := gVal_M_val_step n r s (k + 1) (by omega) hk2 hM2
  have hBk_le : B_val n r s k ≤ S_val n r s k := by omega
  have hB1_pos : 0 < B_val n r s (k + 1) := B_val_pos n r s (k + 1) (by omega) (by omega) hs hn
  have hBk1_le : B_val n r s k * B_val n r s (k + 1) ≤ B_val n r s k * S_val n r s (k + 1) := by
    calc B_val n r s k * B_val n r s (k + 1)
      _ = B_val n r s (k + 1) * B_val n r s k := mul_comm _ _
      _ ≤ B_val n r s (k + 1) * S_val n r s k := Nat.mul_le_mul_left _ hBk_le
      _ ≤ B_val n r s k * S_val n r s (k + 1) := hBS
  have hB0_pos : 0 < B_val n r s k := B_val_pos n r s k hk1 (by omega) hs hn
  have h_le : B_val n r s (k + 1) ≤ S_val n r s (k + 1) :=
    Nat.le_of_mul_le_mul_left hBk1_le hB0_pos
  have hk11 : k + 1 + 1 = k + 2 := by omega
  rw [hk11] at hstep2
  omega

theorem gVal_le_max_of_two_mul_le (n r s L j : ℕ) (_hL : 1 ≤ L) (hLr : L ≤ r)
    (hs : 1 ≤ s) (hn : r * (s + 1) - 1 ≤ n) (hx : 2 * (n - (r * (s + 1) - 1)) ≤ s)
    (hj1 : 1 ≤ j) (hjL : j ≤ L) :
    gVal n r (M_val s j) j ≤ max (gVal n r (M_val s 1) 1) (gVal n r (M_val s L) L) := by
  let x := n - (r * (s + 1) - 1)
  have hn_eq : n = r * (s + 1) - 1 + x := by omega
  refine quasi_convex_le_max (fun k ↦ gVal n r (M_val s k) k) L (fun k hk1 hkL hinc ↦ ?_) hj1 hjL
  have hk2 : k + 2 ≤ r := le_trans hkL hLr
  refine gVal_qc_step_of_B_mul_S_le n r s k hk1 hk2 hs hn ?_ hinc
  have hk1_sub : k + 1 - 1 = k := by omega
  have hBS := B_mul_S_le_of_weighted_AB n r s (k + 1) x (by omega) hk2 hs hn_eq ?_
  · rw [hk1_sub] at hBS
    exact hBS
  · rw [hk1_sub]
    have hd : 2 ≤ r - k := by omega
    have h_sum := sum_B_term_le_sum_A_term_of_two_mul_le (r - k) s x hd hs hx
    have h_w := weighted_sum_le_of_single_crossing
      (A_term (r - k) s x) (B_term (r - k) s x)
      (fun u ↦ (M_val s (k + 1) + u).choose (k + 1)) (fun _ ↦ 1)
      (fun _ _ ↦ Nat.one_pos)
      (single_crossing_AB (r - k) s x hd hs)
      (fun u _ ↦ by
        simp only [one_mul]
        exact Nat.choose_le_choose (k + 1) (by omega))
      (by simpa only [one_mul] using h_sum)
    exact h_w

/- ### Special Small `s` Bounds (`s = 1, 2`) at `n_1` -/

lemma S_val_le_B_val_s1 (r j : ℕ) (hj1 : 1 ≤ j) (hjr : j + 1 ≤ r) :
    S_val (2 * r) r 1 j ≤ B_val (2 * r) r 1 j := by
  let d := r - j
  have hd1 : 1 ≤ d := by omega
  have hrd : r = j + d := by omega
  unfold S_val B_val
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hM : M_val 1 j = 2 * j - 1 := by dsimp [M_val]; omega
  rw [hM]
  have h0_top : 2 * r - 1 - (2 * j - 1) - 0 = 2 * d := by omega
  have h1_left : 2 * j - 1 + 1 = 2 * j := by omega
  have h1_top : 2 * r - 1 - (2 * j - 1) - 1 = 2 * d - 1 := by omega
  have hB_top : 2 * r - (2 * j - 1) = 2 * d + 1 := by omega
  have h_bot : r - 1 - j = d - 1 := by omega
  have hB_bot : r - j = d := rfl
  rw [h0_top, h1_left, h1_top, hB_top, h_bot, hB_bot]
  have hj_eq : (2 * j).choose j = 2 * (2 * j - 1).choose j := by
    have h := choose_succ_top_mul (2 * j - 1) j
    have h1 : 2 * j - 1 + 1 - j = j := by omega
    have h2 : 2 * j - 1 + 1 = 2 * j := by omega
    rw [h1, h2] at h
    have h' : j * (2 * j).choose j = j * (2 * (2 * j - 1).choose j) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) h'
  have hd_eq : 2 * (2 * d - 1).choose (d - 1) = (2 * d).choose d := by
    have h := Nat.add_one_mul_choose_eq (2 * d - 1) (d - 1)
    have h1 : 2 * d - 1 + 1 = 2 * d := by omega
    have h2 : d - 1 + 1 = d := by omega
    rw [h1, h2] at h
    have h' : d * (2 * (2 * d - 1).choose (d - 1)) = d * (2 * d).choose d := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) h'
  have hpascal : (2 * d + 1).choose d = (2 * d).choose (d - 1) + (2 * d).choose d := by
    have h := Nat.choose_succ_succ (2 * d) (d - 1)
    have h1 : (d - 1).succ = d := by omega
    rw [h1] at h
    exact h
  rw [Nat.add_zero, hj_eq, hpascal]
  have hmul : 2 * (2 * j - 1).choose j * (2 * d - 1).choose (d - 1) =
      (2 * j - 1).choose j * (2 * d).choose d := by
    calc 2 * (2 * j - 1).choose j * (2 * d - 1).choose (d - 1)
      _ = (2 * j - 1).choose j * (2 * (2 * d - 1).choose (d - 1)) := by ring
      _ = (2 * j - 1).choose j * (2 * d).choose d := by rw [hd_eq]
  rw [hmul, mul_add]

lemma S_val_le_B_val_s2 (r j : ℕ) (hj1 : 1 ≤ j) (hjr : j + 1 ≤ r) :
    S_val (3 * r + 1) r 2 j ≤ B_val (3 * r + 1) r 2 j := by
  let d := r - j
  have hd1 : 1 ≤ d := by omega
  have hrd : r = j + d := by omega
  unfold S_val B_val
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hM : M_val 2 j = 3 * j - 1 := by dsimp [M_val]; omega
  rw [hM]
  have h0_top : 3 * r + 1 - 1 - (3 * j - 1) - 0 = 3 * d + 1 := by omega
  have h1_left : 3 * j - 1 + 1 = 3 * j := by omega
  have h1_top : 3 * r + 1 - 1 - (3 * j - 1) - 1 = 3 * d := by omega
  have h2_left : 3 * j - 1 + 2 = 3 * j + 1 := by omega
  have h2_top : 3 * r + 1 - 1 - (3 * j - 1) - 2 = 3 * d - 1 := by omega
  have hB_top : 3 * r + 1 - (3 * j - 1) = 3 * d + 2 := by omega
  have h_bot : r - 1 - j = d - 1 := by omega
  have hB_bot : r - j = d := rfl
  rw [h0_top, h1_left, h1_top, h2_left, h2_top, hB_top, h_bot, hB_bot]
  have hpascal1 : (3 * d + 2).choose d = (3 * d + 1).choose (d - 1) + (3 * d + 1).choose d := by
    have h := Nat.choose_succ_succ (3 * d + 1) (d - 1)
    have h1 : (d - 1).succ = d := by omega
    rw [h1] at h
    exact h
  have hpascal2 : (3 * d + 1).choose d = (3 * d).choose (d - 1) + (3 * d).choose d := by
    have h := Nat.choose_succ_succ (3 * d) (d - 1)
    have h1 : (d - 1).succ = d := by omega
    rw [h1] at h
    exact h
  rw [Nat.add_zero, hpascal1, hpascal2, mul_add, mul_add, ← add_assoc]
  suffices h_rem :
      (3 * j).choose j * (3 * d).choose (d - 1) +
        (3 * j + 1).choose j * (3 * d - 1).choose (d - 1) ≤
      (3 * j - 1).choose j * (3 * d).choose (d - 1) +
        (3 * j - 1).choose j * (3 * d).choose d by omega
  have hj1_eq : 2 * (3 * j).choose j = 3 * (3 * j - 1).choose j := by
    have h := choose_succ_top_mul (3 * j - 1) j
    have h1 : 3 * j - 1 + 1 - j = 2 * j := by omega
    have h2 : 3 * j - 1 + 1 = 3 * j := by omega
    rw [h1, h2] at h
    have h' : j * (2 * (3 * j).choose j) = j * (3 * (3 * j - 1).choose j) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) h'
  have hj2_eq : 2 * (2 * j + 1) * (3 * j + 1).choose j = 3 * (3 * j + 1) * (3 * j - 1).choose j := by
    have h := choose_succ_top_mul (3 * j) j
    have h1 : 3 * j + 1 - j = 2 * j + 1 := by omega
    rw [h1] at h
    calc 2 * (2 * j + 1) * (3 * j + 1).choose j
      _ = 2 * ((2 * j + 1) * (3 * j + 1).choose j) := by ring
      _ = 2 * ((3 * j + 1) * (3 * j).choose j) := by rw [h]
      _ = (3 * j + 1) * (2 * (3 * j).choose j) := by ring
      _ = (3 * j + 1) * (3 * (3 * j - 1).choose j) := by rw [hj1_eq]
      _ = 3 * (3 * j + 1) * (3 * j - 1).choose j := by ring
  have hd1_eq : (2 * d + 1) * (3 * d).choose (d - 1) = 3 * d * (3 * d - 1).choose (d - 1) := by
    have h := choose_succ_top_mul (3 * d - 1) (d - 1)
    have h1 : 3 * d - 1 + 1 - (d - 1) = 2 * d + 1 := by omega
    have h2 : 3 * d - 1 + 1 = 3 * d := by omega
    rw [h1, h2] at h
    exact h
  have hd2_eq : (3 * d).choose d = 3 * (3 * d - 1).choose (d - 1) := by
    have h := Nat.add_one_mul_choose_eq (3 * d - 1) (d - 1)
    have h1 : 3 * d - 1 + 1 = 3 * d := by omega
    have h2 : d - 1 + 1 = d := by omega
    rw [h1, h2] at h
    have h' : d * (3 * d).choose d = d * (3 * (3 * d - 1).choose (d - 1)) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) h'
  let C := (3 * j - 1).choose j * (3 * d - 1).choose (d - 1)
  have h_lhs : 2 * (2 * j + 1) * (2 * d + 1) *
      ((3 * j).choose j * (3 * d).choose (d - 1) +
        (3 * j + 1).choose j * (3 * d - 1).choose (d - 1)) =
      (36 * j * d + 15 * d + 9 * j + 3) * C := by
    have t1 : 2 * (2 * j + 1) * (2 * d + 1) * ((3 * j).choose j * (3 * d).choose (d - 1)) =
        (9 * d * (2 * j + 1)) * C := by
      calc 2 * (2 * j + 1) * (2 * d + 1) * ((3 * j).choose j * (3 * d).choose (d - 1))
        _ = (2 * j + 1) * (2 * (3 * j).choose j) * ((2 * d + 1) * (3 * d).choose (d - 1)) := by ring
        _ = (2 * j + 1) * (3 * (3 * j - 1).choose j) * (3 * d * (3 * d - 1).choose (d - 1)) := by
            rw [hj1_eq, hd1_eq]
        _ = (9 * d * (2 * j + 1)) * C := by dsimp [C]; ring
    have t2 : 2 * (2 * j + 1) * (2 * d + 1) * ((3 * j + 1).choose j * (3 * d - 1).choose (d - 1)) =
        (3 * (3 * j + 1) * (2 * d + 1)) * C := by
      calc 2 * (2 * j + 1) * (2 * d + 1) * ((3 * j + 1).choose j * (3 * d - 1).choose (d - 1))
        _ = (2 * d + 1) * (2 * (2 * j + 1) * (3 * j + 1).choose j) * (3 * d - 1).choose (d - 1) := by ring
        _ = (2 * d + 1) * (3 * (3 * j + 1) * (3 * j - 1).choose j) * (3 * d - 1).choose (d - 1) := by
            rw [hj2_eq]
        _ = (3 * (3 * j + 1) * (2 * d + 1)) * C := by dsimp [C]; ring
    rw [mul_add, t1, t2, ← add_mul]
    congr 1
    ring
  have h_rhs : 2 * (2 * j + 1) * (2 * d + 1) *
      ((3 * j - 1).choose j * (3 * d).choose (d - 1) +
        (3 * j - 1).choose j * (3 * d).choose d) =
      (36 * j * d + 18 * d + 12 * j + 6) * C := by
    have t1 : 2 * (2 * j + 1) * (2 * d + 1) * ((3 * j - 1).choose j * (3 * d).choose (d - 1)) =
        (6 * d * (2 * j + 1)) * C := by
      calc 2 * (2 * j + 1) * (2 * d + 1) * ((3 * j - 1).choose j * (3 * d).choose (d - 1))
        _ = 2 * (2 * j + 1) * (3 * j - 1).choose j * ((2 * d + 1) * (3 * d).choose (d - 1)) := by ring
        _ = 2 * (2 * j + 1) * (3 * j - 1).choose j * (3 * d * (3 * d - 1).choose (d - 1)) := by
            rw [hd1_eq]
        _ = (6 * d * (2 * j + 1)) * C := by dsimp [C]; ring
    have t2 : 2 * (2 * j + 1) * (2 * d + 1) * ((3 * j - 1).choose j * (3 * d).choose d) =
        (6 * (2 * j + 1) * (2 * d + 1)) * C := by
      rw [hd2_eq]
      dsimp [C]
      ring
    rw [mul_add, t1, t2, ← add_mul]
    congr 1
    ring
  have h_ineq : 2 * (2 * j + 1) * (2 * d + 1) *
      ((3 * j).choose j * (3 * d).choose (d - 1) +
        (3 * j + 1).choose j * (3 * d - 1).choose (d - 1)) ≤
      2 * (2 * j + 1) * (2 * d + 1) *
      ((3 * j - 1).choose j * (3 * d).choose (d - 1) +
        (3 * j - 1).choose j * (3 * d).choose d) := by
    rw [h_lhs, h_rhs]
    exact Nat.mul_le_mul_right C (by omega)
  exact Nat.le_of_mul_le_mul_left h_ineq (by positivity)

lemma gVal_le_bVal_of_S_val_le_B_val (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hn : r * (s + 1) - 1 ≤ n)
    (hSB : ∀ k, 1 ≤ k → k + 1 ≤ r → S_val n r s k ≤ B_val n r s k)
    (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    gVal n r (M_val s j) j ≤ bVal n r s := by
  have h1 : gVal n r (M_val s 1) 1 = bVal n r s := by
    have hM1 : M_val s 1 = s := by dsimp [M_val]; omega
    have hsn : s ≤ n := by
      have : 1 * (s + 1) ≤ r * (s + 1) := Nat.mul_le_mul_right (s + 1) hr
      omega
    rw [hM1]
    exact gVal_one_eq_bVal n r s hr hsn
  rw [← h1]
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hj1 with h_eq | h_lt
    · rw [← h_eq]
    · have hj_ge : 1 ≤ j := by omega
      have hM : M_val s (j + 1) ≤ n := by
        dsimp [M_val]
        have : (j + 1) * (s + 1) ≤ r * (s + 1) := Nat.mul_le_mul_right (s + 1) hjr
        omega
      have hstep := gVal_M_val_step n r s j hj_ge hjr hM
      have hSB_j := hSB j hj_ge hjr
      have ih_j := ih hj_ge (by omega)
      omega

/- ### Weighted Quasi-Convexity Bounds for `s = 3` and `s = 5` at `n_1` -/

lemma A_term_step (d s x u : ℕ) (hd : 2 ≤ d) (_hs : 1 ≤ s) (hu : u < s) :
    ((d - 1) * (s + 1) + x - 1 - u) * A_term d s x (u + 1) =
    ((d - 1) * (s + 1) + x - 1 - u - (d - 2)) * A_term d s x u := by
  let N := d * (s + 1) + x
  let N1 := (d - 1) * (s + 1) + x
  have hN1_ge : s + 1 ≤ N1 := by
    dsimp [N1]
    have : 1 * (s + 1) ≤ (d - 1) * (s + 1) := Nat.mul_le_mul_right (s + 1) (by omega)
    omega
  unfold A_term
  change (N1 - 1 - u) * (N.choose d * (N1 - 1 - (u + 1)).choose (d - 2)) =
    (N1 - 1 - u - (d - 2)) * (N.choose d * (N1 - 1 - u).choose (d - 2))
  have hX : N1 - 1 - u = (N1 - 1 - (u + 1)) + 1 := by omega
  have h := choose_succ_top_mul (N1 - 1 - (u + 1)) (d - 2)
  rw [← hX] at h
  calc (N1 - 1 - u) * (N.choose d * (N1 - 1 - (u + 1)).choose (d - 2))
    _ = N.choose d * ((N1 - 1 - u) * (N1 - 1 - (u + 1)).choose (d - 2)) := by ring
    _ = N.choose d * ((N1 - 1 - u - (d - 2)) * (N1 - 1 - u).choose (d - 2)) := by rw [← h]
    _ = (N1 - 1 - u - (d - 2)) * (N.choose d * (N1 - 1 - u).choose (d - 2)) := by ring

lemma B_term_step (d s x u : ℕ) (hd : 2 ≤ d) (hs : 1 ≤ s) (hu : u < s) :
    (d * (s + 1) + x - 1 - u) * B_term d s x (u + 1) =
    (d * (s + 1) + x - 1 - u - (d - 1)) * B_term d s x u := by
  let N := d * (s + 1) + x
  let N1 := (d - 1) * (s + 1) + x
  have hN_ge : 2 * (s + 1) ≤ N := by
    dsimp [N]
    have : 2 * (s + 1) ≤ d * (s + 1) := Nat.mul_le_mul_right (s + 1) hd
    omega
  unfold B_term
  change (N - 1 - u) * (N1.choose (d - 1) * (N - 1 - (u + 1)).choose (d - 1)) =
    (N - 1 - u - (d - 1)) * (N1.choose (d - 1) * (N - 1 - u).choose (d - 1))
  have hX : N - 1 - u = (N - 1 - (u + 1)) + 1 := by omega
  have h := choose_succ_top_mul (N - 1 - (u + 1)) (d - 1)
  rw [← hX] at h
  calc (N - 1 - u) * (N1.choose (d - 1) * (N - 1 - (u + 1)).choose (d - 1))
    _ = N1.choose (d - 1) * ((N - 1 - u) * (N - 1 - (u + 1)).choose (d - 1)) := by ring
    _ = N1.choose (d - 1) * ((N - 1 - u - (d - 1)) * (N - 1 - u).choose (d - 1)) := by rw [← h]
    _ = (N - 1 - u - (d - 1)) * (N1.choose (d - 1) * (N - 1 - u).choose (d - 1)) := by ring

lemma A_term_zero_mul (d s x : ℕ) (hd : 2 ≤ d) (hs : 1 ≤ s) :
    d * ((d - 1) * (s + 1) + x) * A_term d s x 0 =
    (d - 1) * (d * (s + 1) + x) * B_term d s x 0 := by
  let N := d * (s + 1) + x
  let N1 := (d - 1) * (s + 1) + x
  have hN1_ge : 1 ≤ N1 := by
    dsimp [N1]
    have : 1 * (s + 1) ≤ (d - 1) * (s + 1) := Nat.mul_le_mul_right (s + 1) (by omega)
    omega
  have hN_ge : 1 ≤ N := by
    dsimp [N]
    have : 2 * (s + 1) ≤ d * (s + 1) := Nat.mul_le_mul_right (s + 1) hd
    omega
  have h1 : N * (N - 1).choose (d - 1) = N.choose d * d := by
    have h := Nat.add_one_mul_choose_eq (N - 1) (d - 1)
    have ha : N - 1 + 1 = N := by omega
    have hb : d - 1 + 1 = d := by omega
    rw [ha, hb] at h
    exact h
  have h2 : N1 * (N1 - 1).choose (d - 2) = N1.choose (d - 1) * (d - 1) := by
    have h := Nat.add_one_mul_choose_eq (N1 - 1) (d - 2)
    have ha : N1 - 1 + 1 = N1 := by omega
    have hb : d - 2 + 1 = d - 1 := by omega
    rw [ha, hb] at h
    exact h
  unfold A_term B_term
  change d * N1 * (N.choose d * (N1 - 1 - 0).choose (d - 2)) =
    (d - 1) * N * (N1.choose (d - 1) * (N - 1 - 0).choose (d - 1))
  rw [Nat.sub_zero, Nat.sub_zero]
  calc d * N1 * (N.choose d * (N1 - 1).choose (d - 2))
    _ = (N.choose d * d) * (N1 * (N1 - 1).choose (d - 2)) := by ring
    _ = (N * (N - 1).choose (d - 1)) * (N1.choose (d - 1) * (d - 1)) := by rw [← h1, h2]
    _ = (d - 1) * N * (N1.choose (d - 1) * (N - 1).choose (d - 1)) := by ring

lemma chain_step_3 (A w c a : ℕ → ℕ)
    (h0 : c 0 * A 1 = a 0 * A 0)
    (h1 : c 1 * A 2 = a 1 * A 1)
    (h2 : c 2 * A 3 = a 2 * A 2) :
    (c 0 * c 1 * c 2) * (∑ u ∈ Finset.range 4, w u * A u) =
    (w 0 * c 0 * c 1 * c 2 + w 1 * a 0 * c 1 * c 2 +
      w 2 * a 0 * a 1 * c 2 + w 3 * a 0 * a 1 * a 2) * A 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have e1 : c 0 * c 1 * c 2 * A 1 = a 0 * c 1 * c 2 * A 0 := by
    calc c 0 * c 1 * c 2 * A 1 = (c 0 * A 1) * (c 1 * c 2) := by ring
      _ = (a 0 * A 0) * (c 1 * c 2) := by rw [h0]
      _ = a 0 * c 1 * c 2 * A 0 := by ring
  have e2 : c 0 * c 1 * c 2 * A 2 = a 0 * a 1 * c 2 * A 0 := by
    calc c 0 * c 1 * c 2 * A 2 = (c 1 * A 2) * (c 0 * c 2) := by ring
      _ = (a 1 * A 1) * (c 0 * c 2) := by rw [h1]
      _ = a 1 * ((c 0 * A 1) * c 2) := by ring
      _ = a 1 * ((a 0 * A 0) * c 2) := by rw [h0]
      _ = a 0 * a 1 * c 2 * A 0 := by ring
  have e3 : c 0 * c 1 * c 2 * A 3 = a 0 * a 1 * a 2 * A 0 := by
    calc c 0 * c 1 * c 2 * A 3 = (c 2 * A 3) * (c 0 * c 1) := by ring
      _ = (a 2 * A 2) * (c 0 * c 1) := by rw [h2]
      _ = a 2 * ((c 1 * A 2) * c 0) := by ring
      _ = a 2 * ((a 1 * A 1) * c 0) := by rw [h1]
      _ = a 1 * a 2 * (c 0 * A 1) := by ring
      _ = a 1 * a 2 * (a 0 * A 0) := by rw [h0]
      _ = a 0 * a 1 * a 2 * A 0 := by ring
  calc (c 0 * c 1 * c 2) * (w 0 * A 0 + w 1 * A 1 + w 2 * A 2 + w 3 * A 3)
    _ = w 0 * (c 0 * c 1 * c 2) * A 0 + w 1 * (c 0 * c 1 * c 2 * A 1) +
          w 2 * (c 0 * c 1 * c 2 * A 2) + w 3 * (c 0 * c 1 * c 2 * A 3) := by ring
    _ = w 0 * (c 0 * c 1 * c 2) * A 0 + w 1 * (a 0 * c 1 * c 2 * A 0) +
          w 2 * (a 0 * a 1 * c 2 * A 0) + w 3 * (a 0 * a 1 * a 2 * A 0) := by rw [e1, e2, e3]
    _ = (w 0 * c 0 * c 1 * c 2 + w 1 * a 0 * c 1 * c 2 +
          w 2 * a 0 * a 1 * c 2 + w 3 * a 0 * a 1 * a 2) * A 0 := by ring

lemma chain_step_5 (A w c a : ℕ → ℕ)
    (h0 : c 0 * A 1 = a 0 * A 0)
    (h1 : c 1 * A 2 = a 1 * A 1)
    (h2 : c 2 * A 3 = a 2 * A 2)
    (h3 : c 3 * A 4 = a 3 * A 3)
    (h4 : c 4 * A 5 = a 4 * A 4) :
    (c 0 * c 1 * c 2 * c 3 * c 4) * (∑ u ∈ Finset.range 6, w u * A u) =
    (w 0 * c 0 * c 1 * c 2 * c 3 * c 4 +
      w 1 * a 0 * c 1 * c 2 * c 3 * c 4 +
      w 2 * a 0 * a 1 * c 2 * c 3 * c 4 +
      w 3 * a 0 * a 1 * a 2 * c 3 * c 4 +
      w 4 * a 0 * a 1 * a 2 * a 3 * c 4 +
      w 5 * a 0 * a 1 * a 2 * a 3 * a 4) * A 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have e1 : c 0 * c 1 * c 2 * c 3 * c 4 * A 1 = a 0 * c 1 * c 2 * c 3 * c 4 * A 0 := by
    calc c 0 * c 1 * c 2 * c 3 * c 4 * A 1 = (c 0 * A 1) * (c 1 * c 2 * c 3 * c 4) := by ring
      _ = (a 0 * A 0) * (c 1 * c 2 * c 3 * c 4) := by rw [h0]
      _ = a 0 * c 1 * c 2 * c 3 * c 4 * A 0 := by ring
  have e2 : c 0 * c 1 * c 2 * c 3 * c 4 * A 2 = a 0 * a 1 * c 2 * c 3 * c 4 * A 0 := by
    calc c 0 * c 1 * c 2 * c 3 * c 4 * A 2 = (c 1 * A 2) * (c 0 * c 2 * c 3 * c 4) := by ring
      _ = (a 1 * A 1) * (c 0 * c 2 * c 3 * c 4) := by rw [h1]
      _ = a 1 * ((c 0 * A 1) * (c 2 * c 3 * c 4)) := by ring
      _ = a 1 * ((a 0 * A 0) * (c 2 * c 3 * c 4)) := by rw [h0]
      _ = a 0 * a 1 * c 2 * c 3 * c 4 * A 0 := by ring
  have e3 : c 0 * c 1 * c 2 * c 3 * c 4 * A 3 = a 0 * a 1 * a 2 * c 3 * c 4 * A 0 := by
    calc c 0 * c 1 * c 2 * c 3 * c 4 * A 3 = (c 2 * A 3) * (c 0 * c 1 * c 3 * c 4) := by ring
      _ = (a 2 * A 2) * (c 0 * c 1 * c 3 * c 4) := by rw [h2]
      _ = a 2 * ((c 1 * A 2) * (c 0 * c 3 * c 4)) := by ring
      _ = a 2 * ((a 1 * A 1) * (c 0 * c 3 * c 4)) := by rw [h1]
      _ = a 1 * a 2 * ((c 0 * A 1) * (c 3 * c 4)) := by ring
      _ = a 1 * a 2 * ((a 0 * A 0) * (c 3 * c 4)) := by rw [h0]
      _ = a 0 * a 1 * a 2 * c 3 * c 4 * A 0 := by ring
  have e4 : c 0 * c 1 * c 2 * c 3 * c 4 * A 4 = a 0 * a 1 * a 2 * a 3 * c 4 * A 0 := by
    calc c 0 * c 1 * c 2 * c 3 * c 4 * A 4 = (c 3 * A 4) * (c 0 * c 1 * c 2 * c 4) := by ring
      _ = (a 3 * A 3) * (c 0 * c 1 * c 2 * c 4) := by rw [h3]
      _ = a 3 * ((c 2 * A 3) * (c 0 * c 1 * c 4)) := by ring
      _ = a 3 * ((a 2 * A 2) * (c 0 * c 1 * c 4)) := by rw [h2]
      _ = a 2 * a 3 * ((c 1 * A 2) * (c 0 * c 4)) := by ring
      _ = a 2 * a 3 * ((a 1 * A 1) * (c 0 * c 4)) := by rw [h1]
      _ = a 1 * a 2 * a 3 * ((c 0 * A 1) * c 4) := by ring
      _ = a 1 * a 2 * a 3 * ((a 0 * A 0) * c 4) := by rw [h0]
      _ = a 0 * a 1 * a 2 * a 3 * c 4 * A 0 := by ring
  have e5 : c 0 * c 1 * c 2 * c 3 * c 4 * A 5 = a 0 * a 1 * a 2 * a 3 * a 4 * A 0 := by
    calc c 0 * c 1 * c 2 * c 3 * c 4 * A 5 = (c 4 * A 5) * (c 0 * c 1 * c 2 * c 3) := by ring
      _ = (a 4 * A 4) * (c 0 * c 1 * c 2 * c 3) := by rw [h4]
      _ = a 4 * ((c 3 * A 4) * (c 0 * c 1 * c 2)) := by ring
      _ = a 4 * ((a 3 * A 3) * (c 0 * c 1 * c 2)) := by rw [h3]
      _ = a 3 * a 4 * ((c 2 * A 3) * (c 0 * c 1)) := by ring
      _ = a 3 * a 4 * ((a 2 * A 2) * (c 0 * c 1)) := by rw [h2]
      _ = a 2 * a 3 * a 4 * ((c 1 * A 2) * c 0) := by ring
      _ = a 2 * a 3 * a 4 * ((a 1 * A 1) * c 0) := by rw [h1]
      _ = a 1 * a 2 * a 3 * a 4 * (c 0 * A 1) := by ring
      _ = a 1 * a 2 * a 3 * a 4 * (a 0 * A 0) := by rw [h0]
      _ = a 0 * a 1 * a 2 * a 3 * a 4 * A 0 := by ring
  calc (c 0 * c 1 * c 2 * c 3 * c 4) *
        (w 0 * A 0 + w 1 * A 1 + w 2 * A 2 + w 3 * A 3 + w 4 * A 4 + w 5 * A 5)
    _ = w 0 * (c 0 * c 1 * c 2 * c 3 * c 4) * A 0 +
          w 1 * (c 0 * c 1 * c 2 * c 3 * c 4 * A 1) +
          w 2 * (c 0 * c 1 * c 2 * c 3 * c 4 * A 2) +
          w 3 * (c 0 * c 1 * c 2 * c 3 * c 4 * A 3) +
          w 4 * (c 0 * c 1 * c 2 * c 3 * c 4 * A 4) +
          w 5 * (c 0 * c 1 * c 2 * c 3 * c 4 * A 5) := by ring
    _ = w 0 * (c 0 * c 1 * c 2 * c 3 * c 4) * A 0 +
          w 1 * (a 0 * c 1 * c 2 * c 3 * c 4 * A 0) +
          w 2 * (a 0 * a 1 * c 2 * c 3 * c 4 * A 0) +
          w 3 * (a 0 * a 1 * a 2 * c 3 * c 4 * A 0) +
          w 4 * (a 0 * a 1 * a 2 * a 3 * c 4 * A 0) +
          w 5 * (a 0 * a 1 * a 2 * a 3 * a 4 * A 0) := by rw [e1, e2, e3, e4, e5]
    _ = (w 0 * c 0 * c 1 * c 2 * c 3 * c 4 +
          w 1 * a 0 * c 1 * c 2 * c 3 * c 4 +
          w 2 * a 0 * a 1 * c 2 * c 3 * c 4 +
          w 3 * a 0 * a 1 * a 2 * c 3 * c 4 +
          w 4 * a 0 * a 1 * a 2 * a 3 * c 4 +
          w 5 * a 0 * a 1 * a 2 * a 3 * a 4) * A 0 := by ring

lemma sum_weighted_AB_s3 (d : ℕ) (hd : 2 ≤ d) :
    ∑ u ∈ Finset.range 4, (3 + u) * B_term d 3 2 u ≤
    ∑ u ∈ Finset.range 4, (3 + u) * A_term d 3 2 u := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  let cA : ℕ → ℕ := fun u ↦ 4 * k + (5 - u)
  let aA : ℕ → ℕ := fun u ↦ 3 * k + (5 - u)
  let cB : ℕ → ℕ := fun u ↦ 4 * k + (9 - u)
  let aB : ℕ → ℕ := fun u ↦ 3 * k + (8 - u)
  have hA_step : ∀ u < 3, cA u * A_term (k + 2) 3 2 (u + 1) = aA u * A_term (k + 2) 3 2 u := by
    intro u hu
    have h := A_term_step (k + 2) 3 2 u (by omega) (by omega) hu
    have h1 : (k + 2 - 1) * (3 + 1) + 2 - 1 - u = cA u := by dsimp [cA]; omega
    have h2 : (k + 2 - 1) * (3 + 1) + 2 - 1 - u - (k + 2 - 2) = aA u := by dsimp [aA]; omega
    rw [h2, h1] at h
    exact h
  have hB_step : ∀ u < 3, cB u * B_term (k + 2) 3 2 (u + 1) = aB u * B_term (k + 2) 3 2 u := by
    intro u hu
    have h := B_term_step (k + 2) 3 2 u (by omega) (by omega) hu
    have h1 : (k + 2) * (3 + 1) + 2 - 1 - u = cB u := by dsimp [cB]; omega
    have h2 : (k + 2) * (3 + 1) + 2 - 1 - u - (k + 2 - 1) = aB u := by dsimp [aB]; omega
    rw [h2, h1] at h
    exact h
  have hA_sum := chain_step_3 (A_term (k + 2) 3 2) (fun u ↦ 3 + u) cA aA
    (hA_step 0 (by omega)) (hA_step 1 (by omega)) (hA_step 2 (by omega))
  have hB_sum := chain_step_3 (B_term (k + 2) 3 2) (fun u ↦ 3 + u) cB aB
    (hB_step 0 (by omega)) (hB_step 1 (by omega)) (hB_step 2 (by omega))
  have h0_rel : (k + 2) * (4 * k + 6) * A_term (k + 2) 3 2 0 =
      (k + 1) * (4 * k + 10) * B_term (k + 2) 3 2 0 := by
    have h := A_term_zero_mul (k + 2) 3 2 (by omega) (by omega)
    have h1 : (k + 2 - 1) * (3 + 1) + 2 = 4 * k + 6 := by omega
    have h2 : (k + 2) * (3 + 1) + 2 = 4 * k + 10 := by omega
    have h3 : k + 2 - 1 = k + 1 := by omega
    rw [h1, h2, h3] at h
    exact h
  let PA := cA 0 * cA 1 * cA 2
  let PB := cB 0 * cB 1 * cB 2
  let SA := (3 + 0) * cA 0 * cA 1 * cA 2 + (3 + 1) * aA 0 * cA 1 * cA 2 +
    (3 + 2) * aA 0 * aA 1 * cA 2 + (3 + 3) * aA 0 * aA 1 * aA 2
  let SB := (3 + 0) * cB 0 * cB 1 * cB 2 + (3 + 1) * aB 0 * cB 1 * cB 2 +
    (3 + 2) * aB 0 * aB 1 * cB 2 + (3 + 3) * aB 0 * aB 1 * aB 2
  have h_lhs : ((k + 2) * (4 * k + 6) * PA * PB) *
      (∑ u ∈ Finset.range 4, (3 + u) * B_term (k + 2) 3 2 u) =
      ((k + 2) * (4 * k + 6) * PA * SB) * B_term (k + 2) 3 2 0 := by
    calc ((k + 2) * (4 * k + 6) * PA * PB) *
          (∑ u ∈ Finset.range 4, (3 + u) * B_term (k + 2) 3 2 u)
      _ = (k + 2) * (4 * k + 6) * PA *
          (PB * (∑ u ∈ Finset.range 4, (3 + u) * B_term (k + 2) 3 2 u)) := by ring
      _ = (k + 2) * (4 * k + 6) * PA * (SB * B_term (k + 2) 3 2 0) := by rw [hB_sum]
      _ = ((k + 2) * (4 * k + 6) * PA * SB) * B_term (k + 2) 3 2 0 := by ring
  have h_rhs : ((k + 2) * (4 * k + 6) * PA * PB) *
      (∑ u ∈ Finset.range 4, (3 + u) * A_term (k + 2) 3 2 u) =
      ((k + 1) * (4 * k + 10) * PB * SA) * B_term (k + 2) 3 2 0 := by
    calc ((k + 2) * (4 * k + 6) * PA * PB) *
          (∑ u ∈ Finset.range 4, (3 + u) * A_term (k + 2) 3 2 u)
      _ = (k + 2) * (4 * k + 6) * PB *
          (PA * (∑ u ∈ Finset.range 4, (3 + u) * A_term (k + 2) 3 2 u)) := by ring
      _ = (k + 2) * (4 * k + 6) * PB * (SA * A_term (k + 2) 3 2 0) := by rw [hA_sum]
      _ = PB * SA * ((k + 2) * (4 * k + 6) * A_term (k + 2) 3 2 0) := by ring
      _ = PB * SA * ((k + 1) * (4 * k + 10) * B_term (k + 2) 3 2 0) := by rw [h0_rel]
      _ = ((k + 1) * (4 * k + 10) * PB * SA) * B_term (k + 2) 3 2 0 := by ring
  have h_poly : (k + 2) * (4 * k + 6) * PA * SB +
      (3584 * k ^ 6 + 48832 * k ^ 5 + 256704 * k ^ 4 + 678608 * k ^ 3 +
        961072 * k ^ 2 + 695520 * k + 201600) =
      (k + 1) * (4 * k + 10) * PB * SA := by
    dsimp [PA, PB, SA, SB, cA, aA, cB, aB]
    ring
  have h_mul : ((k + 2) * (4 * k + 6) * PA * PB) *
      (∑ u ∈ Finset.range 4, (3 + u) * B_term (k + 2) 3 2 u) ≤
      ((k + 2) * (4 * k + 6) * PA * PB) *
      (∑ u ∈ Finset.range 4, (3 + u) * A_term (k + 2) 3 2 u) := by
    rw [h_lhs, h_rhs]
    refine Nat.mul_le_mul_right _ ?_
    omega
  have h_pos : 0 < (k + 2) * (4 * k + 6) * PA * PB := by
    dsimp [PA, PB, cA, cB]
    positivity
  exact Nat.le_of_mul_le_mul_left h_mul h_pos

lemma poly_s5 (k : ℕ) :
    let cA : ℕ → ℕ := fun u ↦ 6 * k + (8 - u)
    let aA : ℕ → ℕ := fun u ↦ 5 * k + (8 - u)
    let cB : ℕ → ℕ := fun u ↦ 6 * k + (14 - u)
    let aB : ℕ → ℕ := fun u ↦ 5 * k + (13 - u)
    let PA := cA 0 * cA 1 * cA 2 * cA 3 * cA 4
    let PB := cB 0 * cB 1 * cB 2 * cB 3 * cB 4
    let SA := (5 + 0) * cA 0 * cA 1 * cA 2 * cA 3 * cA 4 +
      (5 + 1) * aA 0 * cA 1 * cA 2 * cA 3 * cA 4 +
      (5 + 2) * aA 0 * aA 1 * cA 2 * cA 3 * cA 4 +
      (5 + 3) * aA 0 * aA 1 * aA 2 * cA 3 * cA 4 +
      (5 + 4) * aA 0 * aA 1 * aA 2 * aA 3 * cA 4 +
      (5 + 5) * aA 0 * aA 1 * aA 2 * aA 3 * aA 4
    let SB := (5 + 0) * cB 0 * cB 1 * cB 2 * cB 3 * cB 4 +
      (5 + 1) * aB 0 * cB 1 * cB 2 * cB 3 * cB 4 +
      (5 + 2) * aB 0 * aB 1 * cB 2 * cB 3 * cB 4 +
      (5 + 3) * aB 0 * aB 1 * aB 2 * cB 3 * cB 4 +
      (5 + 4) * aB 0 * aB 1 * aB 2 * aB 3 * cB 4 +
      (5 + 5) * aB 0 * aB 1 * aB 2 * aB 3 * aB 4
    (k + 2) * (6 * k + 9) * PA * SB +
      (312035328 * k ^ 10 + 5794094592 * k ^ 9 + 47110263552 * k ^ 8 +
        221367788928 * k ^ 7 + 666722814912 * k ^ 6 + 1346186052288 * k ^ 5 +
        1846475661888 * k ^ 4 + 1699379174592 * k ^ 3 + 1004348632320 * k ^ 2 +
        344134137600 * k + 51891840000) =
      (k + 1) * (6 * k + 15) * PB * SA := by
  intro cA aA cB aB PA PB SA SB
  dsimp [PA, PB, SA, SB, cA, aA, cB, aB]
  ring

lemma sum_weighted_AB_s5 (d : ℕ) (hd : 2 ≤ d) :
    ∑ u ∈ Finset.range 6, (5 + u) * B_term d 5 3 u ≤
    ∑ u ∈ Finset.range 6, (5 + u) * A_term d 5 3 u := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  let cA : ℕ → ℕ := fun u ↦ 6 * k + (8 - u)
  let aA : ℕ → ℕ := fun u ↦ 5 * k + (8 - u)
  let cB : ℕ → ℕ := fun u ↦ 6 * k + (14 - u)
  let aB : ℕ → ℕ := fun u ↦ 5 * k + (13 - u)
  have hA_step : ∀ u < 5, cA u * A_term (k + 2) 5 3 (u + 1) = aA u * A_term (k + 2) 5 3 u := by
    intro u hu
    have h := A_term_step (k + 2) 5 3 u (by omega) (by omega) hu
    have h1 : (k + 2 - 1) * (5 + 1) + 3 - 1 - u = cA u := by dsimp [cA]; omega
    have h2 : (k + 2 - 1) * (5 + 1) + 3 - 1 - u - (k + 2 - 2) = aA u := by dsimp [aA]; omega
    rw [h2, h1] at h
    exact h
  have hB_step : ∀ u < 5, cB u * B_term (k + 2) 5 3 (u + 1) = aB u * B_term (k + 2) 5 3 u := by
    intro u hu
    have h := B_term_step (k + 2) 5 3 u (by omega) (by omega) hu
    have h1 : (k + 2) * (5 + 1) + 3 - 1 - u = cB u := by dsimp [cB]; omega
    have h2 : (k + 2) * (5 + 1) + 3 - 1 - u - (k + 2 - 1) = aB u := by dsimp [aB]; omega
    rw [h2, h1] at h
    exact h
  have hA_sum := chain_step_5 (A_term (k + 2) 5 3) (fun u ↦ 5 + u) cA aA
    (hA_step 0 (by omega)) (hA_step 1 (by omega)) (hA_step 2 (by omega))
    (hA_step 3 (by omega)) (hA_step 4 (by omega))
  have hB_sum := chain_step_5 (B_term (k + 2) 5 3) (fun u ↦ 5 + u) cB aB
    (hB_step 0 (by omega)) (hB_step 1 (by omega)) (hB_step 2 (by omega))
    (hB_step 3 (by omega)) (hB_step 4 (by omega))
  have h0_rel : (k + 2) * (6 * k + 9) * A_term (k + 2) 5 3 0 =
      (k + 1) * (6 * k + 15) * B_term (k + 2) 5 3 0 := by
    have h := A_term_zero_mul (k + 2) 5 3 (by omega) (by omega)
    have h1 : (k + 2 - 1) * (5 + 1) + 3 = 6 * k + 9 := by omega
    have h2 : (k + 2) * (5 + 1) + 3 = 6 * k + 15 := by omega
    have h3 : k + 2 - 1 = k + 1 := by omega
    rw [h1, h2, h3] at h
    exact h
  let PA := cA 0 * cA 1 * cA 2 * cA 3 * cA 4
  let PB := cB 0 * cB 1 * cB 2 * cB 3 * cB 4
  let SA := (5 + 0) * cA 0 * cA 1 * cA 2 * cA 3 * cA 4 +
    (5 + 1) * aA 0 * cA 1 * cA 2 * cA 3 * cA 4 +
    (5 + 2) * aA 0 * aA 1 * cA 2 * cA 3 * cA 4 +
    (5 + 3) * aA 0 * aA 1 * aA 2 * cA 3 * cA 4 +
    (5 + 4) * aA 0 * aA 1 * aA 2 * aA 3 * cA 4 +
    (5 + 5) * aA 0 * aA 1 * aA 2 * aA 3 * aA 4
  let SB := (5 + 0) * cB 0 * cB 1 * cB 2 * cB 3 * cB 4 +
    (5 + 1) * aB 0 * cB 1 * cB 2 * cB 3 * cB 4 +
    (5 + 2) * aB 0 * aB 1 * cB 2 * cB 3 * cB 4 +
    (5 + 3) * aB 0 * aB 1 * aB 2 * cB 3 * cB 4 +
    (5 + 4) * aB 0 * aB 1 * aB 2 * aB 3 * cB 4 +
    (5 + 5) * aB 0 * aB 1 * aB 2 * aB 3 * aB 4
  have h_lhs : ((k + 2) * (6 * k + 9) * PA * PB) *
      (∑ u ∈ Finset.range 6, (5 + u) * B_term (k + 2) 5 3 u) =
      ((k + 2) * (6 * k + 9) * PA * SB) * B_term (k + 2) 5 3 0 := by
    calc ((k + 2) * (6 * k + 9) * PA * PB) *
          (∑ u ∈ Finset.range 6, (5 + u) * B_term (k + 2) 5 3 u)
      _ = (k + 2) * (6 * k + 9) * PA *
          (PB * (∑ u ∈ Finset.range 6, (5 + u) * B_term (k + 2) 5 3 u)) := by ring
      _ = (k + 2) * (6 * k + 9) * PA * (SB * B_term (k + 2) 5 3 0) := by rw [hB_sum]
      _ = ((k + 2) * (6 * k + 9) * PA * SB) * B_term (k + 2) 5 3 0 := by ring
  have h_rhs : ((k + 2) * (6 * k + 9) * PA * PB) *
      (∑ u ∈ Finset.range 6, (5 + u) * A_term (k + 2) 5 3 u) =
      ((k + 1) * (6 * k + 15) * PB * SA) * B_term (k + 2) 5 3 0 := by
    calc ((k + 2) * (6 * k + 9) * PA * PB) *
          (∑ u ∈ Finset.range 6, (5 + u) * A_term (k + 2) 5 3 u)
      _ = (k + 2) * (6 * k + 9) * PB *
          (PA * (∑ u ∈ Finset.range 6, (5 + u) * A_term (k + 2) 5 3 u)) := by ring
      _ = (k + 2) * (6 * k + 9) * PB * (SA * A_term (k + 2) 5 3 0) := by rw [hA_sum]
      _ = PB * SA * ((k + 2) * (6 * k + 9) * A_term (k + 2) 5 3 0) := by ring
      _ = PB * SA * ((k + 1) * (6 * k + 15) * B_term (k + 2) 5 3 0) := by rw [h0_rel]
      _ = ((k + 1) * (6 * k + 15) * PB * SA) * B_term (k + 2) 5 3 0 := by ring
  have h_mul : ((k + 2) * (6 * k + 9) * PA * PB) *
      (∑ u ∈ Finset.range 6, (5 + u) * B_term (k + 2) 5 3 u) ≤
      ((k + 2) * (6 * k + 9) * PA * PB) *
      (∑ u ∈ Finset.range 6, (5 + u) * A_term (k + 2) 5 3 u) := by
    rw [h_lhs, h_rhs]
    exact Nat.mul_le_mul_right _ (Nat.le.intro (poly_s5 k))
  have h_pos : 0 < (k + 2) * (6 * k + 9) * PA * PB := by
    have hPA : 0 < PA := by
      dsimp [PA, cA]
      refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) ?_) ?_ <;> omega
    have hPB : 0 < PB := by
      dsimp [PB, cB]
      refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) ?_) ?_ <;> omega
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ?_ ?_) hPA) hPB <;> omega
  exact Nat.le_of_mul_le_mul_left h_mul h_pos

theorem gVal_le_max_of_weighted_AB (n r s L j : ℕ) (_hL : 1 ≤ L) (hLr : L ≤ r)
    (hs : 1 ≤ s) (hn : r * (s + 1) - 1 ≤ n)
    (h_sum : ∀ d, 2 ≤ d →
      ∑ u ∈ Finset.range (s + 1), (s + u) * B_term d s (n - (r * (s + 1) - 1)) u ≤
      ∑ u ∈ Finset.range (s + 1), (s + u) * A_term d s (n - (r * (s + 1) - 1)) u)
    (hj1 : 1 ≤ j) (hjL : j ≤ L) :
    gVal n r (M_val s j) j ≤ max (gVal n r (M_val s 1) 1) (gVal n r (M_val s L) L) := by
  let x := n - (r * (s + 1) - 1)
  have hn_eq : n = r * (s + 1) - 1 + x := by omega
  refine quasi_convex_le_max (fun k ↦ gVal n r (M_val s k) k) L (fun k hk1 hkL hinc ↦ ?_) hj1 hjL
  have hk2 : k + 2 ≤ r := le_trans hkL hLr
  refine gVal_qc_step_of_B_mul_S_le n r s k hk1 hk2 hs hn ?_ hinc
  have hk1_sub : k + 1 - 1 = k := by omega
  have hBS := B_mul_S_le_of_weighted_AB n r s (k + 1) x (by omega) hk2 hs hn_eq ?_
  · rw [hk1_sub] at hBS
    exact hBS
  · rw [hk1_sub]
    have hd : 2 ≤ r - k := by omega
    have h_w := weighted_sum_le_of_single_crossing
      (A_term (r - k) s x) (B_term (r - k) s x)
      (fun u ↦ (M_val s (k + 1) + u).choose (k + 1)) (fun u ↦ s + u)
      (fun u _ ↦ by omega)
      (single_crossing_AB (r - k) s x hd hs)
      (fun u _ ↦ M_val_choose_weight_step s (k + 1) u (by omega) hs)
      (h_sum (r - k) hd)
    exact h_w

/- ### Endpoint Bound at `j = r - 1` via 3rd-Order Pascal Lower Bound -/

lemma choose_add_ge_1 (M m v : ℕ) :
    M.choose (m + 1) + v * M.choose m ≤ (M + v).choose (m + 1) := by
  induction v with
  | zero => simp
  | succ v ih =>
    have h1 : (M + (v + 1)).choose (m + 1) = (M + v).choose m + (M + v).choose (m + 1) := by
      rw [← add_assoc]
      exact Nat.choose_succ_succ (M + v) m
    have h2 : M.choose m ≤ (M + v).choose m := Nat.choose_le_choose m (by omega)
    rw [h1, add_mul, one_mul]
    linarith

lemma choose_add_ge_2 (M m v : ℕ) :
    2 * M.choose (m + 2) + 2 * (v + 1) * M.choose (m + 1) + (v + 1) * v * M.choose m ≤
    2 * (M + v + 1).choose (m + 2) := by
  induction v with
  | zero =>
    have h1 : (M + 0 + 1).choose (m + 2) = M.choose (m + 1) + M.choose (m + 2) := by
      simpa using Nat.choose_succ_succ M (m + 1)
    rw [h1]
    linarith
  | succ v ih =>
    have h1 : (M + (v + 1) + 1).choose (m + 2) =
        (M + v + 1).choose (m + 1) + (M + v + 1).choose (m + 2) := by
      exact Nat.choose_succ_succ (M + v + 1) (m + 1)
    have h2 := choose_add_ge_1 M m (v + 1)
    rw [← add_assoc] at h2
    have h_step : 2 * M.choose (m + 2) + 2 * (v + 1 + 1) * M.choose (m + 1) +
        (v + 1 + 1) * (v + 1) * M.choose m =
        (2 * M.choose (m + 2) + 2 * (v + 1) * M.choose (m + 1) + (v + 1) * v * M.choose m) +
        2 * (M.choose (m + 1) + (v + 1) * M.choose m) := by ring
    rw [h1, h_step]
    linarith

lemma choose_add_ge_3 (M m v : ℕ) :
    6 * M.choose (m + 3) + 6 * (v + 2) * M.choose (m + 2) +
      3 * (v + 2) * (v + 1) * M.choose (m + 1) + (v + 2) * (v + 1) * v * M.choose m ≤
    6 * (M + v + 2).choose (m + 3) := by
  induction v with
  | zero =>
    have h1 : (M + 0 + 2).choose (m + 3) = (M + 1).choose (m + 2) + (M + 1).choose (m + 3) := by
      exact Nat.choose_succ_succ (M + 1) (m + 2)
    have h2 : (M + 1).choose (m + 3) = M.choose (m + 2) + M.choose (m + 3) := by
      exact Nat.choose_succ_succ M (m + 2)
    have h3 : (M + 1).choose (m + 2) = M.choose (m + 1) + M.choose (m + 2) := by
      exact Nat.choose_succ_succ M (m + 1)
    rw [h1, h2, h3]
    linarith
  | succ v ih =>
    have h1 : (M + (v + 1) + 2).choose (m + 3) =
        (M + v + 2).choose (m + 2) + (M + v + 2).choose (m + 3) := by
      have ha : M + (v + 1) + 2 = (M + v + 2) + 1 := by omega
      rw [ha]
      exact Nat.choose_succ_succ (M + v + 2) (m + 2)
    have h2 := choose_add_ge_2 M m (v + 1)
    have ha2 : M + (v + 1) + 1 = M + v + 2 := by omega
    rw [ha2] at h2
    have h_step : 6 * M.choose (m + 3) + 6 * (v + 1 + 2) * M.choose (m + 2) +
        3 * (v + 1 + 2) * (v + 1 + 1) * M.choose (m + 1) +
        (v + 1 + 2) * (v + 1 + 1) * (v + 1) * M.choose m =
        (6 * M.choose (m + 3) + 6 * (v + 2) * M.choose (m + 2) +
          3 * (v + 2) * (v + 1) * M.choose (m + 1) + (v + 2) * (v + 1) * v * M.choose m) +
        3 * (2 * M.choose (m + 2) + 2 * (v + 1 + 1) * M.choose (m + 1) +
          (v + 1 + 1) * (v + 1) * M.choose m) := by ring
    rw [h1, h_step]
    linarith

def step_low (s k y : ℕ) : ℕ :=
  6 * ((k + 2) * s + 1) * ((k + 2) * s + 2) * s +
  6 * ((k + 2) * s + 1) * ((k + 2) * s + 2) * (y + 3) +
  3 * (k + 1) * ((k + 2) * s + 2) * (y + 3) * (y + 2) +
  (k + 1) * k * (y + 3) * (y + 2) * (y + 1)

def T_low (s k y : ℕ) : ℕ :=
  24 * ((k + 2) * s + 1) * ((k + 2) * s + 2) * s * y +
  12 * ((k + 2) * s + 1) * ((k + 2) * s + 2) * (y + 3) * (y + 2) +
  4 * (k + 1) * ((k + 2) * s + 2) * (y + 3) * (y + 2) * (y + 1) +
  (k + 1) * k * (y + 3) * (y + 2) * (y + 1) * y

lemma T_low_succ (s k y : ℕ) :
    T_low s k (y + 1) = T_low s k y + 4 * step_low s k y := by
  unfold T_low step_low
  ring

lemma step_low_mul_choose_le (s k y : ℕ) (_hs : 1 ≤ s) :
    step_low s k y * (M_val s (k + 2)).choose (k + 2) ≤
    6 * ((k + 2) * s + 1) * ((k + 2) * s + 2) * s *
      (M_val s (k + 2) + y + 3).choose (k + 2) := by
  let M := M_val s (k + 2)
  have hM_def : M = (k + 2) * s + k + 1 := by
    dsimp [M, M_val]
    have : (k + 2) * (s + 1) = (k + 2) * s + k + 2 := by ring
    omega
  have h_rel1 : M.choose (k + 2) = s * M.choose (k + 1) := by
    simpa [M, M_val] using choose_mul_succ_sub_one (k + 2) s (by omega)
  have h_rel2 : ((k + 2) * s + 1) * s * M.choose k = (k + 1) * M.choose (k + 2) := by
    have h := Nat.choose_succ_right_eq M k
    have hsub : M - k = (k + 2) * s + 1 := by omega
    rw [hsub] at h
    calc ((k + 2) * s + 1) * s * M.choose k
      _ = s * (M.choose k * ((k + 2) * s + 1)) := by ring
      _ = s * (M.choose (k + 1) * (k + 1)) := by rw [← h]
      _ = (k + 1) * (s * M.choose (k + 1)) := by ring
      _ = (k + 1) * M.choose (k + 2) := by rw [← h_rel1]
  rcases k with _ | k'
  · -- k = 0
    have h_deg2 := choose_add_ge_2 M 0 (y + 2)
    have h_top : M + (y + 2) + 1 = M + y + 3 := by omega
    rw [h_top] at h_deg2
    have h_mul := Nat.mul_le_mul_left (3 * (2 * s + 1) * (2 * s + 2) * s) h_deg2
    have h_lhs : 3 * (2 * s + 1) * (2 * s + 2) * s *
        (2 * M.choose 2 + 2 * (y + 2 + 1) * M.choose 1 + (y + 2 + 1) * (y + 2) * M.choose 0) =
        step_low s 0 y * M.choose 2 := by
      unfold step_low
      have hr1 : M.choose 2 = s * M.choose 1 := h_rel1
      have hr2 : (2 * s + 1) * s * M.choose 0 = M.choose 2 := by simpa using h_rel2
      calc 3 * (2 * s + 1) * (2 * s + 2) * s *
            (2 * M.choose 2 + 2 * (y + 2 + 1) * M.choose 1 + (y + 2 + 1) * (y + 2) * M.choose 0)
        _ = 6 * (2 * s + 1) * (2 * s + 2) * s * M.choose 2 +
            6 * (2 * s + 1) * (2 * s + 2) * (y + 3) * (s * M.choose 1) +
            3 * (2 * s + 2) * (y + 3) * (y + 2) * ((2 * s + 1) * s * M.choose 0) := by ring
        _ = 6 * (2 * s + 1) * (2 * s + 2) * s * M.choose 2 +
            6 * (2 * s + 1) * (2 * s + 2) * (y + 3) * M.choose 2 +
            3 * (2 * s + 2) * (y + 3) * (y + 2) * M.choose 2 := by rw [← hr1, hr2]
        _ = _ := by ring
    have h_rhs : 3 * (2 * s + 1) * (2 * s + 2) * s * (2 * (M + y + 3).choose 2) =
        6 * ((0 + 2) * s + 1) * ((0 + 2) * s + 2) * s * (M + y + 3).choose 2 := by ring
    rw [h_lhs, h_rhs] at h_mul
    exact h_mul
  · -- k = k' + 1
    have h_rel3 : ((k' + 1 + 2) * s + 1) * ((k' + 1 + 2) * s + 2) * s * M.choose k' =
        (k' + 1 + 1) * (k' + 1) * M.choose (k' + 3) := by
      have h := Nat.choose_succ_right_eq M k'
      have hsub : M - k' = (k' + 1 + 2) * s + 2 := by omega
      rw [hsub] at h
      calc ((k' + 1 + 2) * s + 1) * ((k' + 1 + 2) * s + 2) * s * M.choose k'
        _ = ((k' + 1 + 2) * s + 1) * s * (M.choose k' * ((k' + 1 + 2) * s + 2)) := by ring
        _ = ((k' + 1 + 2) * s + 1) * s * (M.choose (k' + 1) * (k' + 1)) := by rw [← h]
        _ = (k' + 1) * (((k' + 1 + 2) * s + 1) * s * M.choose (k' + 1)) := by ring
        _ = (k' + 1) * ((k' + 1 + 1) * M.choose (k' + 1 + 2)) := by rw [h_rel2]
        _ = (k' + 1 + 1) * (k' + 1) * M.choose (k' + 3) := by ring
    have h_deg3 := choose_add_ge_3 M k' (y + 1)
    have h_top : M + (y + 1) + 2 = M + y + 3 := by omega
    rw [h_top] at h_deg3
    let W := ((k' + 1 + 2) * s + 1) * ((k' + 1 + 2) * s + 2) * s
    have h_mul := Nat.mul_le_mul_left W h_deg3
    have h_lhs : W *
        (6 * M.choose (k' + 3) + 6 * (y + 1 + 2) * M.choose (k' + 2) +
          3 * (y + 1 + 2) * (y + 1 + 1) * M.choose (k' + 1) +
          (y + 1 + 2) * (y + 1 + 1) * (y + 1) * M.choose k') =
        step_low s (k' + 1) y * M.choose (k' + 3) := by
      unfold step_low
      dsimp [W]
      calc ((k' + 1 + 2) * s + 1) * ((k' + 1 + 2) * s + 2) * s *
            (6 * M.choose (k' + 3) + 6 * (y + 1 + 2) * M.choose (k' + 2) +
              3 * (y + 1 + 2) * (y + 1 + 1) * M.choose (k' + 1) +
              (y + 1 + 2) * (y + 1 + 1) * (y + 1) * M.choose k')
        _ = 6 * ((k' + 1 + 2) * s + 1) * ((k' + 1 + 2) * s + 2) * s * M.choose (k' + 3) +
            6 * ((k' + 1 + 2) * s + 1) * ((k' + 1 + 2) * s + 2) * (y + 3) * (s * M.choose (k' + 2)) +
            3 * ((k' + 1 + 2) * s + 2) * (y + 3) * (y + 2) *
              (((k' + 1 + 2) * s + 1) * s * M.choose (k' + 1)) +
            (y + 3) * (y + 2) * (y + 1) *
              (((k' + 1 + 2) * s + 1) * ((k' + 1 + 2) * s + 2) * s * M.choose k') := by ring
        _ = 6 * ((k' + 1 + 2) * s + 1) * ((k' + 1 + 2) * s + 2) * s * M.choose (k' + 3) +
            6 * ((k' + 1 + 2) * s + 1) * ((k' + 1 + 2) * s + 2) * (y + 3) * M.choose (k' + 3) +
            3 * ((k' + 1 + 2) * s + 2) * (y + 3) * (y + 2) *
              ((k' + 1 + 1) * M.choose (k' + 3)) +
            (y + 3) * (y + 2) * (y + 1) *
              ((k' + 1 + 1) * (k' + 1) * M.choose (k' + 3)) := by
            rw [← h_rel1, h_rel2, h_rel3]
        _ = _ := by ring
    have h_rhs : W * (6 * (M + y + 3).choose (k' + 3)) =
        6 * ((k' + 1 + 2) * s + 1) * ((k' + 1 + 2) * s + 2) * s * (M + y + 3).choose (k' + 3) := by
      dsimp [W]; ring
    rw [h_lhs, h_rhs] at h_mul
    exact h_mul

lemma T_low_bound (s k y t : ℕ) (hs : 1 ≤ s) :
    24 * ((k + 2) * s + 1) * ((k + 2) * s + 2) * s *
        (M_val s (k + 2) + y + 3).choose (k + 3) +
      T_low s k (y + t) * (M_val s (k + 2)).choose (k + 2) ≤
    24 * ((k + 2) * s + 1) * ((k + 2) * s + 2) * s *
        (M_val s (k + 2) + y + t + 3).choose (k + 3) +
      T_low s k y * (M_val s (k + 2)).choose (k + 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h_step := step_low_mul_choose_le s k (y + t) hs
    have h_T : T_low s k (y + (t + 1)) = T_low s k (y + t) + 4 * step_low s k (y + t) := by
      rw [← add_assoc]
      exact T_low_succ s k (y + t)
    have h_pascal : (M_val s (k + 2) + y + (t + 1) + 3).choose (k + 3) =
        (M_val s (k + 2) + y + t + 3).choose (k + 2) +
        (M_val s (k + 2) + y + t + 3).choose (k + 3) := by
      have ha : M_val s (k + 2) + y + (t + 1) + 3 = (M_val s (k + 2) + y + t + 3) + 1 := by omega
      rw [ha]
      exact Nat.choose_succ_succ (M_val s (k + 2) + y + t + 3) (k + 2)
    have h_step4 : 4 * step_low s k (y + t) * (M_val s (k + 2)).choose (k + 2) ≤
        24 * ((k + 2) * s + 1) * ((k + 2) * s + 2) * s *
          (M_val s (k + 2) + y + t + 3).choose (k + 2) := by
      have h4 := Nat.mul_le_mul_left 4 h_step
      have ha : M_val s (k + 2) + (y + t) + 3 = M_val s (k + 2) + y + t + 3 := by omega
      rw [ha] at h4
      linarith
    rw [h_T, add_mul, h_pascal, mul_add]
    linarith

lemma gVal_top (n r M : ℕ) : gVal n r M r = M.choose r := by
  unfold gVal
  rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.choose_zero_right, mul_one]

lemma gVal_rm1_le_bVal_of_T_low (n s k y : ℕ) (hs : 1 ≤ s)
    (hn : n = M_val s (k + 2) + y + s + 3)
    (h_poly : (k + 3) * T_low s k y +
      24 * ((k + 2) * s + 1) * ((k + 2) * s + 2) * s *
        (((k + 2) * s - 1) + (k + 3) * (s + 3 + y)) ≤
      (k + 3) * T_low s k (y + s)) :
    gVal n (k + 3) (M_val s (k + 2)) (k + 2) ≤ bVal n (k + 3) s := by
  let M := M_val s (k + 2)
  have hM_def : M = (k + 2) * s + k + 1 := by
    dsimp [M, M_val]
    have : (k + 2) * (s + 1) = (k + 2) * s + k + 2 := by ring
    omega
  have hg1 := gVal_step_j n (k + 3) M (k + 2) (by omega)
  have hg2 := gVal_top n (k + 3) M
  have hsub : n - M = s + 3 + y := by omega
  have hsub_k : k + 3 - (k + 2) = 1 := by omega
  have h_choose1 : (s + 3 + y).choose 1 = s + 3 + y := Nat.choose_one_right _
  have hg_eq : gVal n (k + 3) M (k + 2) =
      M.choose (k + 3) + M.choose (k + 2) * (s + 3 + y) := by
    rw [hg1, hg2, hsub, hsub_k, h_choose1]
  have h_rel0 : M.choose (k + 3) * (k + 3) = M.choose (k + 2) * ((k + 2) * s - 1) := by
    have h := Nat.choose_succ_right_eq M (k + 2)
    have hm : M - (k + 2) = (k + 2) * s - 1 := by omega
    rw [hm] at h
    exact h
  have hg_mul : (k + 3) * gVal n (k + 3) M (k + 2) =
      (((k + 2) * s - 1) + (k + 3) * (s + 3 + y)) * M.choose (k + 2) := by
    rw [hg_eq]
    calc (k + 3) * (M.choose (k + 3) + M.choose (k + 2) * (s + 3 + y))
      _ = M.choose (k + 3) * (k + 3) + (k + 3) * (s + 3 + y) * M.choose (k + 2) := by ring
      _ = M.choose (k + 2) * ((k + 2) * s - 1) + (k + 3) * (s + 3 + y) * M.choose (k + 2) := by
          rw [h_rel0]
      _ = (((k + 2) * s - 1) + (k + 3) * (s + 3 + y)) * M.choose (k + 2) := by ring
  have h_T_bound := T_low_bound s k y s hs
  let W := 24 * ((k + 2) * s + 1) * ((k + 2) * s + 2) * s
  have h_W_g : (k + 3) * T_low s k y * M.choose (k + 2) +
      W * ((k + 3) * gVal n (k + 3) M (k + 2)) ≤
      (k + 3) * T_low s k (y + s) * M.choose (k + 2) := by
    rw [hg_mul]
    have h_m := Nat.mul_le_mul_right (M.choose (k + 2)) h_poly
    dsimp [W]
    linarith
  have h_T_mul := Nat.mul_le_mul_left (k + 3) h_T_bound
  have hn_top : M_val s (k + 2) + y + s + 3 = n := by omega
  have hns_top : M_val s (k + 2) + y + 3 = n - s := by omega
  rw [hn_top, hns_top] at h_T_mul
  have h_le_choose : (n - s).choose (k + 3) ≤ n.choose (k + 3) :=
    Nat.choose_le_choose (k + 3) (by omega)
  have hb_eq : (n - s).choose (k + 3) + bVal n (k + 3) s = n.choose (k + 3) := by
    unfold bVal
    omega
  have h_final : (W * (k + 3)) * ((n - s).choose (k + 3) + gVal n (k + 3) M (k + 2)) +
      (k + 3) * T_low s k (y + s) * M.choose (k + 2) ≤
      (W * (k + 3)) * ((n - s).choose (k + 3) + bVal n (k + 3) s) +
      (k + 3) * T_low s k (y + s) * M.choose (k + 2) := by
    rw [hb_eq]
    dsimp [W] at h_W_g ⊢
    dsimp [M] at h_W_g ⊢
    linarith
  have h_cancel1 := Nat.le_of_add_le_add_right h_final
  have h_pos : 0 < W * (k + 3) := by
    dsimp [W]
    positivity
  have h_cancel2 := Nat.le_of_mul_le_mul_left h_cancel1 h_pos
  exact Nat.le_of_add_le_add_left h_cancel2

lemma gVal_rm1_le_bVal_s3 (k : ℕ) :
    gVal ((k + 3) * 4 + 1) (k + 3) (M_val 3 (k + 2)) (k + 2) ≤
    bVal ((k + 3) * 4 + 1) (k + 3) 3 := by
  refine gVal_rm1_le_bVal_of_T_low ((k + 3) * 4 + 1) 3 k 0 (by omega) ?_ ?_
  · dsimp [M_val]; omega
  · have hsub : (k + 2) * 3 - 1 = 3 * k + 5 := by omega
    rw [hsub]
    have h_eq : (k + 3) * T_low 3 k 0 +
        24 * ((k + 2) * 3 + 1) * ((k + 2) * 3 + 2) * 3 *
          ((3 * k + 5) + (k + 3) * (3 + 3 + 0)) +
        (432 * k ^ 3 + 2784 * k ^ 2 + 5232 * k + 2880) =
        (k + 3) * T_low 3 k (0 + 3) := by
      unfold T_low
      ring
    exact Nat.le.intro h_eq

lemma gVal_rm1_le_bVal_s5 (k : ℕ) :
    gVal ((k + 3) * 6 + 2) (k + 3) (M_val 5 (k + 2)) (k + 2) ≤
    bVal ((k + 3) * 6 + 2) (k + 3) 5 := by
  refine gVal_rm1_le_bVal_of_T_low ((k + 3) * 6 + 2) 5 k 1 (by omega) ?_ ?_
  · dsimp [M_val]; omega
  · have hsub : (k + 2) * 5 - 1 = 5 * k + 9 := by omega
    rw [hsub]
    have h_eq : (k + 3) * T_low 5 k 1 +
        24 * ((k + 2) * 5 + 1) * ((k + 2) * 5 + 2) * 5 *
          ((5 * k + 9) + (k + 3) * (5 + 3 + 1)) +
        (3600 * k ^ 3 + 23040 * k ^ 2 + 41040 * k + 21600) =
        (k + 3) * T_low 5 k (1 + 5) := by
      unfold T_low
      ring
    exact Nat.le.intro h_eq

lemma poly_n0_even (k m : ℕ) :
    let s := 2 * m + 4
    let y := m
    (k + 3) * T_low s k y +
      24 * ((k + 2) * s + 1) * ((k + 2) * s + 2) * s *
        ((2 * k * m + 4 * k + 4 * m + 7) + (k + 3) * (s + 3 + y)) +
      (96 * k ^ 3 * m ^ 4 + 620 * k ^ 3 * m ^ 3 + 1392 * k ^ 3 * m ^ 2 +
        1204 * k ^ 3 * m + 264 * k ^ 3 + 608 * k ^ 2 * m ^ 4 +
        4096 * k ^ 2 * m ^ 3 + 9712 * k ^ 2 * m ^ 2 + 9152 * k ^ 2 * m +
        2496 * k ^ 2 + 992 * k * m ^ 4 + 6980 * k * m ^ 3 +
        17344 * k * m ^ 2 + 17260 * k * m + 5112 * k + 480 * m ^ 4 +
        3504 * m ^ 3 + 9024 * m ^ 2 + 9312 * m + 2880) =
    (k + 3) * T_low s k (y + s) := by
  intro s y
  dsimp [s, y, T_low]
  ring

lemma poly_n0_odd (k m : ℕ) :
    let s := 2 * m + 7
    let y := m + 1
    (k + 3) * T_low s k y +
      24 * ((k + 2) * s + 1) * ((k + 2) * s + 2) * s *
        ((2 * k * m + 7 * k + 4 * m + 13) + (k + 3) * (s + 3 + y)) +
      (96 * k ^ 3 * m ^ 4 + 1048 * k ^ 3 * m ^ 3 + 3972 * k ^ 3 * m ^ 2 +
        5756 * k ^ 3 * m + 2016 * k ^ 3 + 608 * k ^ 2 * m ^ 4 +
        6960 * k ^ 2 * m ^ 3 + 28240 * k ^ 2 * m ^ 2 + 46176 * k ^ 2 * m +
        22848 * k ^ 2 + 992 * k * m ^ 4 + 11720 * k * m ^ 3 +
        49276 * k * m ^ 2 + 84292 * k * m + 45024 * k + 480 * m ^ 4 +
        5808 * m ^ 3 + 25008 * m ^ 2 + 43872 * m + 24192) =
    (k + 3) * T_low s k (y + s) := by
  intro s y
  dsimp [s, y, T_low]
  ring

lemma gVal_rm1_le_bVal_n0 (s k : ℕ) (hs4 : 4 ≤ s) (hs5 : s ≠ 5) :
    gVal ((k + 3) * (s + 1) - 1 + s / 2) (k + 3) (M_val s (k + 2)) (k + 2) ≤
    bVal ((k + 3) * (s + 1) - 1 + s / 2) (k + 3) s := by
  rcases Nat.even_or_odd' s with ⟨c, rfl | rfl⟩
  · -- s = 2 * c
    obtain ⟨m, rfl⟩ : ∃ m, c = m + 2 := ⟨c - 2, by omega⟩
    have hs_eq : 2 * (m + 2) = 2 * m + 4 := by ring
    rw [hs_eq]
    refine gVal_rm1_le_bVal_of_T_low ((k + 3) * (2 * m + 4 + 1) - 1 + (2 * m + 4) / 2)
      (2 * m + 4) k m (by omega) ?_ ?_
    · unfold M_val
      have : 1 ≤ (k + 2) * (2 * m + 4 + 1) := Nat.mul_pos (by omega) (by omega)
      have : (k + 3) * (2 * m + 4 + 1) = (k + 2) * (2 * m + 4 + 1) + (2 * m + 4 + 1) := by ring
      omega
    · have hsub : (k + 2) * (2 * m + 4) - 1 = 2 * k * m + 4 * k + 4 * m + 7 := by
        have : (k + 2) * (2 * m + 4) = 2 * k * m + 4 * k + 4 * m + 8 := by ring
        omega
      rw [hsub]
      exact Nat.le.intro (poly_n0_even k m)
  · -- s = 2 * c + 1
    obtain ⟨m, rfl⟩ : ∃ m, c = m + 3 := ⟨c - 3, by omega⟩
    have hs_eq : 2 * (m + 3) + 1 = 2 * m + 7 := by ring
    rw [hs_eq]
    refine gVal_rm1_le_bVal_of_T_low ((k + 3) * (2 * m + 7 + 1) - 1 + (2 * m + 7) / 2)
      (2 * m + 7) k (m + 1) (by omega) ?_ ?_
    · unfold M_val
      have : 1 ≤ (k + 2) * (2 * m + 7 + 1) := Nat.mul_pos (by omega) (by omega)
      have : (k + 3) * (2 * m + 7 + 1) = (k + 2) * (2 * m + 7 + 1) + (2 * m + 7 + 1) := by ring
      omega
    · have hsub : (k + 2) * (2 * m + 7) - 1 = 2 * k * m + 7 * k + 4 * m + 13 := by
        have : (k + 2) * (2 * m + 7) = 2 * k * m + 7 * k + 4 * m + 14 := by ring
        omega
      rw [hsub]
      exact Nat.le.intro (poly_n0_odd k m)

/- ### Global Frankl Family Bound for All `n ≥ r * (s + 1) - 1` -/

theorem gVal_le_bVal_of_ge (n r s j : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hn : r * (s + 1) + s / 2 ≤ n) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    gVal n r (M_val s j) j ≤ bVal n r s := by
  induction r generalizing n j with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
    · -- r = 0, uniformity 1
      have hj_eq : j = 1 := by omega
      subst hj_eq
      have hM1 : M_val s 1 = s := by dsimp [M_val]; omega
      rw [hM1, gVal_one_eq_bVal n 1 s le_rfl (by omega)]
    · -- r ≥ 1, uniformity r + 1 ≥ 2
      let n1 := (r + 1) * (s + 1) + s / 2
      have h_base : ∀ j', 1 ≤ j' → j' ≤ r + 1 →
          gVal n1 (r + 1) (M_val s j') j' ≤ bVal n1 (r + 1) s := by
        intro j' hj1' hjr'
        rcases eq_or_lt_of_le hj1' with h_eq1 | hj2'
        · rw [← h_eq1]
          have hM1 : M_val s 1 = s := by dsimp [M_val]; omega
          have hsn1 : s ≤ n1 := by
            dsimp [n1]
            have : 1 * (s + 1) ≤ (r + 1) * (s + 1) := Nat.mul_le_mul_right (s + 1) (by omega)
            omega
          rw [hM1, gVal_one_eq_bVal n1 (r + 1) s (by omega) hsn1]
        · rcases eq_or_lt_of_le hjr' with h_eqr | hj_lt_r
          · rw [h_eqr]
            have hMtop : M_val s (r + 1) = (r + 1) * (s + 1) - 1 := rfl
            have hn1_ge : (r + 1) * (s + 1) - 1 ≤ n1 := by
              dsimp [n1]
              have : 1 ≤ (r + 1) * (s + 1) := Nat.mul_pos (by omega) (by omega)
              omega
            rw [hMtop, gVal_top_eq_aVal n1 (r + 1) s (by omega) hn1_ge]
            exact aVal_le_bVal_of_ge n1 (r + 1) s (by omega) (by
              dsimp [n1]
              have : 1 ≤ (r + 1) * (s + 1) := Nat.mul_pos (by omega) (by omega)
              omega)
          · -- 2 ≤ j' ≤ r, so r ≥ 2
            obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
            change gVal ((k + 3) * (s + 1) + s / 2) (k + 3) (M_val s j') j' ≤
              bVal ((k + 3) * (s + 1) + s / 2) (k + 3) s
            let n1' := (k + 3) * (s + 1) + s / 2
            change gVal n1' (k + 3) (M_val s j') j' ≤ bVal n1' (k + 3) s
            have hn1_ge : (k + 3) * (s + 1) - 1 ≤ n1' := by
              dsimp [n1']
              have : 1 ≤ (k + 3) * (s + 1) := Nat.mul_pos (by omega) (by omega)
              omega
            have hM1_eq : gVal n1' (k + 3) (M_val s 1) 1 = bVal n1' (k + 3) s := by
              have hM1 : M_val s 1 = s := by dsimp [M_val]; omega
              have hsn1 : s ≤ n1' := by
                dsimp [n1']
                have : 1 * (s + 1) ≤ (k + 3) * (s + 1) := Nat.mul_le_mul_right (s + 1) (by omega)
                omega
              rw [hM1, gVal_one_eq_bVal n1' (k + 3) s (by omega) hsn1]
            rcases eq_or_lt_of_le hs with h_s1 | hs2
            · -- s = 1
              have hs_eq : s = 1 := h_s1.symm
              subst hs_eq
              have hn1_s1 : n1' = 2 * (k + 3) := by dsimp [n1']; omega
              rw [hn1_s1]
              exact gVal_le_bVal_of_S_val_le_B_val (2 * (k + 3)) (k + 3) 1 (by omega) le_rfl
                (by omega) (S_val_le_B_val_s1 (k + 3)) j' hj1' hjr'
            · rcases eq_or_lt_of_le (show 2 ≤ s by omega) with h_s2 | hs3
              · -- s = 2
                have hs_eq : s = 2 := h_s2.symm
                subst hs_eq
                have hn1_s2 : n1' = 3 * (k + 3) + 1 := by dsimp [n1']; omega
                rw [hn1_s2]
                exact gVal_le_bVal_of_S_val_le_B_val (3 * (k + 3) + 1) (k + 3) 2 (by omega)
                  (by omega) (by omega) (S_val_le_B_val_s2 (k + 3)) j' hj1' hjr'
              · rcases eq_or_lt_of_le (show 3 ≤ s by omega) with h_s3 | hs4
                · -- s = 3
                  have hs_eq : s = 3 := h_s3.symm
                  subst hs_eq
                  have hn1_s3 : n1' = (k + 3) * 4 + 1 := by dsimp [n1']
                  have hx_s3 : n1' - ((k + 3) * (3 + 1) - 1) = 2 := by dsimp [n1']; omega
                  have h_qc := gVal_le_max_of_weighted_AB n1' (k + 3) 3 (k + 2) j'
                    (by omega) (by omega) (by omega) hn1_ge
                    (fun d hd ↦ by rw [hx_s3]; exact sum_weighted_AB_s3 d hd)
                    hj1' (by omega)
                  have h_end : gVal n1' (k + 3) (M_val 3 (k + 2)) (k + 2) ≤ bVal n1' (k + 3) 3 := by
                    rw [hn1_s3]
                    exact gVal_rm1_le_bVal_s3 k
                  rw [hM1_eq] at h_qc
                  exact le_trans h_qc (max_le le_rfl h_end)
                · by_cases hs5 : s = 5
                  · -- s = 5
                    subst hs5
                    have hn1_s5 : n1' = (k + 3) * 6 + 2 := by dsimp [n1']
                    have hx_s5 : n1' - ((k + 3) * (5 + 1) - 1) = 3 := by dsimp [n1']; omega
                    have h_qc := gVal_le_max_of_weighted_AB n1' (k + 3) 5 (k + 2) j'
                      (by omega) (by omega) (by omega) hn1_ge
                      (fun d hd ↦ by rw [hx_s5]; exact sum_weighted_AB_s5 d hd)
                      hj1' (by omega)
                    have h_end : gVal n1' (k + 3) (M_val 5 (k + 2)) (k + 2) ≤ bVal n1' (k + 3) 5 := by
                      rw [hn1_s5]
                      exact gVal_rm1_le_bVal_s5 k
                    rw [hM1_eq] at h_qc
                    exact le_trans h_qc (max_le le_rfl h_end)
                  · -- s ≥ 4 and s ≠ 5: use n0 + Pascal + IH on k + 2
                    let n0 := (k + 3) * (s + 1) - 1 + s / 2
                    have hn1_eq : n1' = n0 + 1 := by
                      dsimp [n1', n0]
                      have : 1 ≤ (k + 3) * (s + 1) := Nat.mul_pos (by omega) (by omega)
                      omega
                    have hn0_ge : (k + 3) * (s + 1) - 1 ≤ n0 := by dsimp [n0]; omega
                    have hx0 : 2 * (n0 - ((k + 3) * (s + 1) - 1)) ≤ s := by dsimp [n0]; omega
                    have h_qc0 := gVal_le_max_of_two_mul_le n0 (k + 3) s (k + 2) j'
                      (by omega) (by omega) hs hn0_ge hx0 hj1' (by omega)
                    have hM1_0 : gVal n0 (k + 3) (M_val s 1) 1 = bVal n0 (k + 3) s := by
                      have hM1 : M_val s 1 = s := by dsimp [M_val]; omega
                      have hsn0 : s ≤ n0 := by
                        dsimp [n0]
                        have : 1 * (s + 1) ≤ (k + 3) * (s + 1) :=
                          Nat.mul_le_mul_right (s + 1) (by omega)
                        omega
                      rw [hM1, gVal_one_eq_bVal n0 (k + 3) s (by omega) hsn0]
                    have h_end0 : gVal n0 (k + 3) (M_val s (k + 2)) (k + 2) ≤ bVal n0 (k + 3) s :=
                      gVal_rm1_le_bVal_n0 s k hs4 hs5
                    rw [hM1_0] at h_qc0
                    have hg0_le : gVal n0 (k + 3) (M_val s j') j' ≤ bVal n0 (k + 3) s :=
                      le_trans h_qc0 (max_le le_rfl h_end0)
                    have hn0_prev : (k + 2) * (s + 1) + s / 2 ≤ n0 := by
                      dsimp [n0]
                      have : (k + 3) * (s + 1) = (k + 2) * (s + 1) + (s + 1) := by ring
                      omega
                    have hg0_prev := ih n0 j' hr_pos hn0_prev hj1' (by omega)
                    have hM_lt : M_val s j' < n1' := by
                      dsimp [M_val, n1']
                      have : j' * (s + 1) ≤ (k + 3) * (s + 1) :=
                        Nat.mul_le_mul_right (s + 1) hjr'
                      omega
                    have h_gp := gVal_pascal n1' (k + 3) (M_val s j') j' hj1' hM_lt
                    have h_bp := bVal_pascal n1' (k + 3) s (by omega) (by
                      dsimp [n1']
                      have : 1 * (s + 1) ≤ (k + 3) * (s + 1) :=
                        Nat.mul_le_mul_right (s + 1) (by omega)
                      omega)
                    have hn1_sub : n1' - 1 = n0 := by omega
                    have hk3_sub : k + 3 - 1 = k + 2 := by omega
                    rw [hn1_sub, hk3_sub] at h_gp h_bp
                    linarith
      -- Now induct on d = n - n1
      obtain ⟨d, rfl⟩ : ∃ d, n = n1 + d := ⟨n - n1, by omega⟩
      clear hn
      induction d with
      | zero =>
        rw [Nat.add_zero]
        exact h_base j hj1 hjr
      | succ d ih_d =>
        rcases eq_or_lt_of_le hjr with rfl | hj_lt
        · have hMtop : M_val s (r + 1) = (r + 1) * (s + 1) - 1 := rfl
          have hn_ge : (r + 1) * (s + 1) - 1 ≤ n1 + (d + 1) := by
            dsimp [n1]
            have : 1 ≤ (r + 1) * (s + 1) := Nat.mul_pos (by omega) (by omega)
            omega
          rw [hMtop, gVal_top_eq_aVal (n1 + (d + 1)) (r + 1) s (by omega) hn_ge]
          exact aVal_le_bVal_of_ge (n1 + (d + 1)) (r + 1) s (by omega) (by
            dsimp [n1]
            have : 1 ≤ (r + 1) * (s + 1) := Nat.mul_pos (by omega) (by omega)
            omega)
        · have hM_lt : M_val s j < n1 + (d + 1) := by
            dsimp [M_val, n1]
            have : j * (s + 1) ≤ (r + 1) * (s + 1) := Nat.mul_le_mul_right (s + 1) hjr
            omega
          have h_gp := gVal_pascal (n1 + (d + 1)) (r + 1) (M_val s j) j hj1 hM_lt
          have h_bp := bVal_pascal (n1 + (d + 1)) (r + 1) s (by omega) (by
            dsimp [n1]
            have : 1 * (s + 1) ≤ (r + 1) * (s + 1) := Nat.mul_le_mul_right (s + 1) (by omega)
            omega)
          have h_sub1 : n1 + (d + 1) - 1 = n1 + d := by omega
          have h_sub2 : r + 1 - 1 = r := by omega
          rw [h_sub1, h_sub2] at h_gp h_bp
          have h_prev_ge : r * (s + 1) + s / 2 ≤ n1 + d := by
            dsimp [n1]
            have : (r + 1) * (s + 1) = r * (s + 1) + (s + 1) := by ring
            omega
          have h_ih_r := ih (n1 + d) j hr_pos h_prev_ge hj1 (by omega)
          linarith

theorem gVal_le_max_aVal_bVal (n r s j : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hn : r * (s + 1) - 1 ≤ n) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    gVal n r (M_val s j) j ≤ max (aVal r s) (bVal n r s) := by
  by_cases h_le : n ≤ r * (s + 1) - 1 + s / 2
  · have hx : 2 * (n - (r * (s + 1) - 1)) ≤ s := by omega
    have h_qc := gVal_le_max_of_two_mul_le n r s r j hr le_rfl hs hn hx hj1 hjr
    have hM1 : gVal n r (M_val s 1) 1 = bVal n r s := by
      have h1 : M_val s 1 = s := by dsimp [M_val]; omega
      have hsn : s ≤ n := by
        have : 1 * (s + 1) ≤ r * (s + 1) := Nat.mul_le_mul_right (s + 1) hr
        omega
      rw [h1, gVal_one_eq_bVal n r s hr hsn]
    have hMr : gVal n r (M_val s r) r = aVal r s := gVal_top_eq_aVal n r s hr hn
    rw [hM1, hMr, max_comm] at h_qc
    exact h_qc
  · have hn_ge : r * (s + 1) + s / 2 ≤ n := by
      have : 1 ≤ r * (s + 1) := Nat.mul_pos hr (by omega)
      omega
    have h_b := gVal_le_bVal_of_ge n r s j hr hs hn_ge hj1 hjr
    exact le_trans h_b (le_max_right _ _)

theorem card_A_frankl_le_max (n r s j : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hn : r * (s + 1) - 1 ≤ n) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    (A_frankl n r s j).card ≤ max (aVal r s) (bVal n r s) := by
  have hM : j * (s + 1) - 1 ≤ n := by
    have : j * (s + 1) ≤ r * (s + 1) := Nat.mul_le_mul_right (s + 1) hjr
    omega
  exact le_trans (card_A_frankl_le_gVal n r s j hj1 hM)
    (gVal_le_max_aVal_bVal n r s j hr hs hn hj1 hjr)

end Erdos1020

