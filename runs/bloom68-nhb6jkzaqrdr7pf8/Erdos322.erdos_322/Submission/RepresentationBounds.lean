import Submission.BinaryQuadratic

/-!
# Representation Bounds and Mahler's Theorem

This file establishes unconditional finiteness of `{n : ℕ | n^c < r₄(n)}` for every `c > 1/2`
from the fiber reductions in `Submission.BinaryQuadratic`, as well as Mahler's 1936 theorem
for `k = 3` showing that `{n : ℕ | n^(1/24) < r₃(n)}` is infinite.
-/

namespace Erdos322

/-- Unconditional finiteness of `{n : ℕ | n^c < r₄(n)}` for every `c > 1/2`, deduced from
`card_four_fourth_powers_le_rpow_half_add`. -/
theorem finite_four_fourth_powers_gt_rpow_of_gt_half (c : ℝ) (hc : (1 : ℝ) / 2 < c) :
    {n : ℕ | (n : ℝ) ^ c <
      (((Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter
        (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)).card : ℝ)}.Finite := by
  let ε : ℝ := (c - 1 / 2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  rcases card_four_fourth_powers_le_rpow_half_add ε hε with ⟨B, hB, hB_le⟩
  let N₀ : ℕ := ⌈B ^ (1 / ε)⌉₊ + 1
  refine (Set.finite_Iic N₀).subset fun n hn ↦ ?_
  rw [Set.mem_Iic]
  change (n : ℝ) ^ c <
    (((Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter
      (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)).card : ℝ) at hn
  rcases eq_or_ne n 0 with rfl | hn0
  · omega
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  let S := (Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
  have hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n :=
    fun a ha ↦ (Finset.mem_filter.mp ha).2
  have h_le : (S.card : ℝ) ≤ B * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := hB_le n hn1 S hS
  have h_nc : (n : ℝ) ^ c = (n : ℝ) ^ ((1 : ℝ) / 2 + ε) * (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity)]
    congr 1; dsimp [ε]; ring
  have h_lt_B : (n : ℝ) ^ ε < B := by
    have h_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by positivity
    change (n : ℝ) ^ c < (S.card : ℝ) at hn
    nlinarith
  have h_n_lt : (n : ℝ) < B ^ (1 / ε) := by
    have h_exp : ε * (1 / ε) = 1 := by field_simp
    calc (n : ℝ)
      _ = ((n : ℝ) ^ ε) ^ (1 / ε) := by
          rw [← Real.rpow_mul (by positivity), h_exp, Real.rpow_one]
      _ < B ^ (1 / ε) := Real.rpow_lt_rpow (by positivity) h_lt_B (by positivity)
  have h_le_ceil : n ≤ ⌈B ^ (1 / ε)⌉₊ := by
    exact_mod_cast h_n_lt.le.trans (Nat.le_ceil _)
  omega

/-- Helper lemma for Mahler's 1936 theorem: for `M ≥ 2`, `v = 9 * M^2`, and `n = v^12`,
the number of ordered representations of `n` as a sum of three positive cubes is at least `3 * M^2`. -/
lemma card_three_cubes_mahler_ge (M v n : ℕ)
    (hv : v = 9 * M ^ 2) (hn : n = v ^ 12) :
    3 * M ^ 2 ≤
      (((Finset.univ : Finset (Fin 3 → Fin (n + 1))).filter
        (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 3 = n)).card) := by
  let a0 : ℕ → ℕ := fun u ↦ 9 * u ^ 4
  let a1 : ℕ → ℕ := fun u ↦ 3 * u * v ^ 3 - 9 * u ^ 4
  let a2 : ℕ → ℕ := fun u ↦ v ^ 4 - 9 * u ^ 3 * v
  have h_pos_sum : ∀ u ∈ Finset.Icc 1 (3 * M ^ 2),
      0 < a0 u ∧ 0 < a1 u ∧ 0 < a2 u ∧ a0 u ^ 3 + a1 u ^ 3 + a2 u ^ 3 = n := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    rcases hu with ⟨hu1, hu2⟩
    have hv_ge : 3 * u ≤ v := by omega
    have hu3_le : (3 * u) ^ 3 ≤ v ^ 3 := Nat.pow_le_pow_left hv_ge 3
    have h9u3_lt : 9 * u ^ 3 < v ^ 3 := by
      have h27 : 27 * u ^ 3 = (3 * u) ^ 3 := by ring
      have hu_pos : 0 < u ^ 3 := by positivity
      omega
    have ha0_pos : 0 < a0 u := by dsimp [a0]; positivity
    have h1_lt : 9 * u ^ 4 < 3 * u * v ^ 3 := by
      calc 9 * u ^ 4 = u * (9 * u ^ 3) := by ring
        _ < u * v ^ 3 := Nat.mul_lt_mul_of_pos_left h9u3_lt hu1
        _ = 1 * (u * v ^ 3) := by ring
        _ ≤ 3 * (u * v ^ 3) := Nat.mul_le_mul_right (u * v ^ 3) (by decide)
        _ = 3 * u * v ^ 3 := by ring
    have ha1_pos : 0 < a1 u := by dsimp [a1]; omega
    have hv_pos : 0 < v := by omega
    have h2_lt : 9 * u ^ 3 * v < v ^ 4 := by
      calc 9 * u ^ 3 * v < v ^ 3 * v := Nat.mul_lt_mul_of_pos_right h9u3_lt hv_pos
        _ = v ^ 4 := by ring
    have ha2_pos : 0 < a2 u := by dsimp [a2]; omega
    have h_id_z : (a0 u : ℤ) ^ 3 + (a1 u : ℤ) ^ 3 + (a2 u : ℤ) ^ 3 = (n : ℤ) := by
      have h1_le : 9 * u ^ 4 ≤ 3 * u * v ^ 3 := le_of_lt h1_lt
      have h2_le : 9 * u ^ 3 * v ≤ v ^ 4 := le_of_lt h2_lt
      have ha0_z : (a0 u : ℤ) = 9 * (u : ℤ) ^ 4 := by dsimp [a0]
      have ha1_z : (a1 u : ℤ) = 3 * (u : ℤ) * (v : ℤ) ^ 3 - 9 * (u : ℤ) ^ 4 := by
        dsimp [a1]; rw [Nat.cast_sub h1_le]; push_cast; rfl
      have ha2_z : (a2 u : ℤ) = (v : ℤ) ^ 4 - 9 * (u : ℤ) ^ 3 * (v : ℤ) := by
        dsimp [a2]; rw [Nat.cast_sub h2_le]; push_cast; rfl
      have hn_z : (n : ℤ) = (v : ℤ) ^ 12 := by rw [hn]; norm_cast
      rw [ha0_z, ha1_z, ha2_z, hn_z]
      exact mahler_three_cubes_identity (u : ℤ) (v : ℤ)
    refine ⟨ha0_pos, ha1_pos, ha2_pos, by exact_mod_cast h_id_z⟩
  have h_lt_n1 : ∀ x : ℕ, x ^ 3 ≤ n → x < n + 1 := by
    intro x hx
    have hx_le : x ≤ x ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) x
    omega
  let S := (Finset.univ : Finset (Fin 3 → Fin (n + 1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 3 = n)
  let π0 : (Fin 3 → Fin (n + 1)) → ℕ := fun a ↦ (a 0 : ℕ)
  have h_img_sub : (Finset.Icc 1 (3 * M ^ 2)).image a0 ⊆ S.image π0 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    obtain ⟨h0, h1, h2, hsum⟩ := h_pos_sum u hu
    have h0_lt : a0 u < n + 1 := h_lt_n1 (a0 u) (by omega)
    have h1_lt : a1 u < n + 1 := h_lt_n1 (a1 u) (by omega)
    have h2_lt : a2 u < n + 1 := h_lt_n1 (a2 u) (by omega)
    let f : Fin 3 → Fin (n + 1) :=
      ![⟨a0 u, h0_lt⟩, ⟨a1 u, h1_lt⟩, ⟨a2 u, h2_lt⟩]
    refine Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_, ?_⟩, rfl⟩
    · intro i
      fin_cases i <;> assumption
    · rw [Fin.sum_univ_three]
      exact hsum
  have ha0_inj : Function.Injective a0 := by
    intro u₁ u₂ hu
    dsimp [a0] at hu
    have h4 : u₁ ^ 4 = u₂ ^ 4 := by omega
    exact Nat.pow_left_injective (by decide : 4 ≠ 0) h4
  calc 3 * M ^ 2
    _ = (Finset.Icc 1 (3 * M ^ 2)).card := by simp
    _ = ((Finset.Icc 1 (3 * M ^ 2)).image a0).card :=
        (Finset.card_image_of_injective _ ha0_inj).symm
    _ ≤ (S.image π0).card := Finset.card_le_card h_img_sub
    _ ≤ S.card := Finset.card_image_le

/-- Helper lemma for Mahler's 1936 theorem: for `M ≥ 2`, `v = 9 * M^2`, and `n = v^12`,
we have `n^(1/24) < r₃(n)`. -/
lemma mahler_rpow_lt_card (M v n : ℕ) (hM : 2 ≤ M)
    (hv : v = 9 * M ^ 2) (hn : n = v ^ 12) :
    (n : ℝ) ^ ((1 : ℝ) / 24) <
      (((Finset.univ : Finset (Fin 3 → Fin (n + 1))).filter
        (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 3 = n)).card : ℝ) := by
  have h_card_ge : 3 * M ^ 2 ≤
      (((Finset.univ : Finset (Fin 3 → Fin (n + 1))).filter
        (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 3 = n)).card) :=
    card_three_cubes_mahler_ge M v n hv hn
  have h_rpow : (n : ℝ) ^ ((1 : ℝ) / 24) = (3 * M : ℝ) := by
    have hn_r : (n : ℝ) = ((3 * M : ℝ)) ^ (24 : ℕ) := by
      rw [hn, hv]; push_cast; ring
    rw [hn_r, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : (24 : ℕ) * ((1 : ℝ) / 24) = 1 := by push_cast; ring
    rw [hexp, Real.rpow_one]
  have h_lt_nat : 3 * M < 3 * M ^ 2 := by nlinarith
  have h1 : 3 * M <
      (((Finset.univ : Finset (Fin 3 → Fin (n + 1))).filter
        (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 3 = n)).card) :=
    lt_of_lt_of_le h_lt_nat h_card_ge
  have h_lt_card : (3 * M : ℝ) <
      (((Finset.univ : Finset (Fin 3 → Fin (n + 1))).filter
        (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 3 = n)).card : ℝ) := by
    exact_mod_cast h1
  linarith

/-- Mahler's 1936 theorem for `k = 3`: for `m ≥ 1` and `n = (3 m)^24`, the number of ordered
representations of `n` as a sum of three positive cubes is at least `3 m^2`, so
`{n : ℕ | n^(1/24) < r₃(n)}` is infinite. -/
theorem infinite_three_cubes_gt_rpow :
    ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c <
        (((Finset.univ : Finset (Fin 3 → Fin (n + 1))).filter
          (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 3 = n)).card : ℝ)}.Infinite := by
  refine ⟨1 / 24, by positivity, ?_⟩
  apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ (9 * (m + 2) ^ 2) ^ 12)
  · intro m₁ m₂ hm
    have h1 : 9 * (m₁ + 2) ^ 2 = 9 * (m₂ + 2) ^ 2 :=
      Nat.pow_left_injective (by decide : 12 ≠ 0) hm
    have h2 : (m₁ + 2) ^ 2 = (m₂ + 2) ^ 2 := by omega
    have h3 : m₁ + 2 = m₂ + 2 := Nat.pow_left_injective (by decide : 2 ≠ 0) h2
    omega
  · intro m
    exact mahler_rpow_lt_card (m + 2) (9 * (m + 2) ^ 2) ((9 * (m + 2) ^ 2) ^ 12)
      (by omega) rfl rfl

/-- For any `n ≥ 1`, any finite set `S` of ordered representations of `n` as a sum of two
positive squares has cardinality at most `4 * ((2 * n ^ 1).divisors.card) ^ 3`. -/
theorem card_two_squares_le_divisors (n : ℕ) (hn : 1 ≤ n)
    (S : Finset (Fin 2 → Fin (n + 1)))
    (hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 2 = n) :
    S.card ≤ 4 * ((2 * n ^ 1).divisors.card) ^ 3 := by
  let pairMap : (Fin 2 → Fin (n + 1)) → ℕ × ℕ := fun a ↦ ((a 0 : ℕ), (a 1 : ℕ))
  have h_inj : Set.InjOn pairMap S := by
    intro a₁ _ a₂ _ heq
    simp only [pairMap, Prod.mk.injEq] at heq
    ext i
    fin_cases i
    · exact heq.1
    · exact heq.2
  have h_card : S.card = (S.image pairMap).card := (Finset.card_image_of_injOn h_inj).symm
  have hS_img : ∀ p ∈ S.image pairMap, p.1 ^ 2 + 1 * p.2 ^ 2 = n := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    have hsum := (hS a ha).2
    rw [Fin.sum_univ_two] at hsum
    dsimp [pairMap]
    linarith
  have h_bound := card_binary_quad_le 1 n le_rfl hn (S.image pairMap) hS_img
  have h_div_pos : 1 ≤ ((2 * n).divisors.card) ^ 3 :=
    one_le_pow₀ (one_le_card_divisors_two_mul hn)
  rw [pow_one, h_card]
  omega

/-- Hardy-Littlewood Hypothesis K for `k = 2`: for every `c > 0`, the set
`{n : ℕ | n^c < r₂(n)}` is finite. -/
theorem finite_two_squares_gt_rpow (c : ℝ) (hc : 0 < c) :
    {n : ℕ | (n : ℝ) ^ c <
      (((Finset.univ : Finset (Fin 2 → Fin (n + 1))).filter
        (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 2 = n)).card : ℝ)}.Finite := by
  refine finite_of_le_pow_card_divisors _ 4 2 1 3
    (by decide) (by decide) (by decide) (by decide) (fun n hn ↦ ?_) c hc
  exact card_two_squares_le_divisors n hn _ (fun a ha ↦ (Finset.mem_filter.mp ha).2)

/-- For any `n ≥ 1`, any finite set `S` of ordered representations of `n` as a sum of two
positive fourth powers has cardinality at most `4 * ((2 * n ^ 1).divisors.card) ^ 3`. -/
theorem card_two_fourth_powers_le_divisors (n : ℕ) (hn : 1 ≤ n)
    (S : Finset (Fin 2 → Fin (n + 1)))
    (hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n) :
    S.card ≤ 4 * ((2 * n ^ 1).divisors.card) ^ 3 := by
  let pairMap : (Fin 2 → Fin (n + 1)) → ℕ × ℕ := fun a ↦ ((a 0 : ℕ), (a 1 : ℕ))
  have h_inj : Set.InjOn pairMap S := by
    intro a₁ _ a₂ _ heq
    simp only [pairMap, Prod.mk.injEq] at heq
    ext i
    fin_cases i
    · exact heq.1
    · exact heq.2
  have h_card : S.card = (S.image pairMap).card := (Finset.card_image_of_injOn h_inj).symm
  have hS_img : ∀ p ∈ S.image pairMap, p.1 ^ 4 + p.2 ^ 4 = n := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    have hsum := (hS a ha).2
    rw [Fin.sum_univ_two] at hsum
    exact hsum
  have h_bound := card_biquadrate_pair_le n hn (S.image pairMap) hS_img
  rw [pow_one, h_card]
  exact h_bound

/-- Unconditional finiteness of `{n : ℕ | n^c < r_{4,2}(n)}` for sums of two positive fourth powers
for every `c > 0`. -/
theorem finite_two_fourth_powers_gt_rpow (c : ℝ) (hc : 0 < c) :
    {n : ℕ | (n : ℝ) ^ c <
      (((Finset.univ : Finset (Fin 2 → Fin (n + 1))).filter
        (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)).card : ℝ)}.Finite := by
  refine finite_of_le_pow_card_divisors _ 4 2 1 3
    (by decide) (by decide) (by decide) (by decide) (fun n hn ↦ ?_) c hc
  exact card_two_fourth_powers_le_divisors n hn _ (fun a ha ↦ (Finset.mem_filter.mp ha).2)

/-- Helper lemma: on any finite set `F` of 4-tuples `a : Fin 4 → Fin (n + 1)` with fixed
`W1 a = W1_val` and `W2 a = W2_val` (where `1 ≤ W1_val, W2_val`), the cardinality of `F` is at most
`64 * ((2 * W1_val).divisors.card) ^ 3 * ((2 * W2_val).divisors.card) ^ 3`. -/
lemma card_diff_fourth_w_fiber_le (n W1_val W2_val : ℕ)
    (hW1_pos : 1 ≤ W1_val) (hW2_pos : 1 ≤ W2_val)
    (F : Finset (Fin 4 → Fin (n + 1)))
    (hF_W1 : ∀ a ∈ F, ((a 0 : ℕ) + (a 1 : ℕ)) ^ 2 +
      3 * (Int.natAbs ((a 0 : ℤ) - (a 1 : ℤ))) ^ 2 = W1_val)
    (hF_W2 : ∀ a ∈ F, ((a 2 : ℕ) + (a 3 : ℕ)) ^ 2 +
      3 * (Int.natAbs ((a 2 : ℤ) - (a 3 : ℤ))) ^ 2 = W2_val) :
    F.card ≤ 64 * ((2 * W1_val).divisors.card) ^ 3 * ((2 * W2_val).divisors.card) ^ 3 := by
  let vu1Map : (Fin 4 → Fin (n + 1)) → ℕ × ℕ :=
    fun a ↦ ((a 0 : ℕ) + (a 1 : ℕ), Int.natAbs ((a 0 : ℤ) - (a 1 : ℤ)))
  let vu2Map : (Fin 4 → Fin (n + 1)) → ℕ × ℕ :=
    fun a ↦ ((a 2 : ℕ) + (a 3 : ℕ), Int.natAbs ((a 2 : ℤ) - (a 3 : ℤ)))
  let vuMap : (Fin 4 → Fin (n + 1)) → (ℕ × ℕ) × (ℕ × ℕ) := fun a ↦ (vu1Map a, vu2Map a)
  have h_vu1 : ∀ q ∈ F.image vu1Map, q.1 ^ 2 + 3 * q.2 ^ 2 = W1_val := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    exact hF_W1 a ha
  have h_vu2 : ∀ q ∈ F.image vu2Map, q.1 ^ 2 + 3 * q.2 ^ 2 = W2_val := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    exact hF_W2 a ha
  have h_vu1_card : (F.image vu1Map).card ≤ 4 * ((2 * W1_val).divisors.card) ^ 3 := by
    have h1 := card_binary_quad_le 3 W1_val (by decide) hW1_pos (F.image vu1Map) h_vu1
    have h2 : 1 ≤ ((2 * W1_val).divisors.card) ^ 3 :=
      one_le_pow₀ (one_le_card_divisors_two_mul hW1_pos)
    omega
  have h_vu2_card : (F.image vu2Map).card ≤ 4 * ((2 * W2_val).divisors.card) ^ 3 := by
    have h1 := card_binary_quad_le 3 W2_val (by decide) hW2_pos (F.image vu2Map) h_vu2
    have h2 : 1 ≤ ((2 * W2_val).divisors.card) ^ 3 :=
      one_le_pow₀ (one_le_card_divisors_two_mul hW2_pos)
    omega
  have h_vu_sub : F.image vuMap ⊆ (F.image vu1Map) ×ˢ (F.image vu2Map) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ ha⟩
  have h_fiber_vu : ∀ q ∈ F.image vuMap, (F.filter (fun a ↦ vuMap a = q)).card ≤ 4 := by
    intro q _hq
    let Fq := F.filter (fun a ↦ vuMap a = q)
    let diffMap : (Fin 4 → Fin (n + 1)) → ℤ × ℤ :=
      fun a ↦ ((a 0 : ℤ) - (a 1 : ℤ), (a 2 : ℤ) - (a 3 : ℤ))
    have h_inj : Set.InjOn diffMap Fq := by
      intro a₁ ha₁ a₂ ha₂ heq
      have hq₁ : vuMap a₁ = q := (Finset.mem_filter.mp ha₁).2
      have hq₂ : vuMap a₂ = q := (Finset.mem_filter.mp ha₂).2
      have h_vu_eq : vuMap a₁ = vuMap a₂ := hq₁.trans hq₂.symm
      have hv1_eq : (a₁ 0 : ℕ) + (a₁ 1 : ℕ) = (a₂ 0 : ℕ) + (a₂ 1 : ℕ) :=
        (Prod.mk.inj (Prod.mk.inj h_vu_eq).1).1
      have hv2_eq : (a₁ 2 : ℕ) + (a₁ 3 : ℕ) = (a₂ 2 : ℕ) + (a₂ 3 : ℕ) :=
        (Prod.mk.inj (Prod.mk.inj h_vu_eq).2).1
      have hd1_eq : (a₁ 0 : ℤ) - (a₁ 1 : ℤ) = (a₂ 0 : ℤ) - (a₂ 1 : ℤ) :=
        (Prod.mk.inj heq).1
      have hd2_eq : (a₁ 2 : ℤ) - (a₁ 3 : ℤ) = (a₂ 2 : ℤ) - (a₂ 3 : ℤ) :=
        (Prod.mk.inj heq).2
      have ha0 : (a₁ 0 : ℕ) = (a₂ 0 : ℕ) := by omega
      have ha1 : (a₁ 1 : ℕ) = (a₂ 1 : ℕ) := by omega
      have ha2 : (a₁ 2 : ℕ) = (a₂ 2 : ℕ) := by omega
      have ha3 : (a₁ 3 : ℕ) = (a₂ 3 : ℕ) := by omega
      ext i
      fin_cases i
      · exact ha0
      · exact ha1
      · exact ha2
      · exact ha3
    let s1 : Finset ℤ := {(q.1.2 : ℤ), -(q.1.2 : ℤ)}
    let s2 : Finset ℤ := {(q.2.2 : ℤ), -(q.2.2 : ℤ)}
    have h_img_sub : Fq.image diffMap ⊆ s1 ×ˢ s2 := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
      have hqa : vuMap a = q := (Finset.mem_filter.mp ha).2
      have hu1_eq : Int.natAbs ((a 0 : ℤ) - (a 1 : ℤ)) = q.1.2 :=
        (Prod.mk.inj (Prod.mk.inj hqa).1).2
      have hu2_eq : Int.natAbs ((a 2 : ℤ) - (a 3 : ℤ)) = q.2.2 :=
        (Prod.mk.inj (Prod.mk.inj hqa).2).2
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · simp only [s1, Finset.mem_insert, Finset.mem_singleton]
        rw [← hu1_eq]
        exact Int.natAbs_eq ((a 0 : ℤ) - (a 1 : ℤ))
      · simp only [s2, Finset.mem_insert, Finset.mem_singleton]
        rw [← hu2_eq]
        exact Int.natAbs_eq ((a 2 : ℤ) - (a 3 : ℤ))
    have hs1 : s1.card ≤ 2 := Finset.card_le_two
    have hs2 : s2.card ≤ 2 := Finset.card_le_two
    calc Fq.card = (Fq.image diffMap).card := (Finset.card_image_of_injOn h_inj).symm
      _ ≤ (s1 ×ˢ s2).card := Finset.card_le_card h_img_sub
      _ = s1.card * s2.card := Finset.card_product s1 s2
      _ ≤ 2 * 2 := Nat.mul_le_mul hs1 hs2
      _ = 4 := by ring
  calc F.card
    _ = ∑ q ∈ F.image vuMap, (F.filter (fun a ↦ vuMap a = q)).card :=
        Finset.card_eq_sum_card_image vuMap F
    _ ≤ ∑ _q ∈ F.image vuMap, 4 := Finset.sum_le_sum h_fiber_vu
    _ = 4 * (F.image vuMap).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 4 * ((F.image vu1Map ×ˢ F.image vu2Map).card) :=
        Nat.mul_le_mul_left 4 (Finset.card_le_card h_vu_sub)
    _ = 4 * ((F.image vu1Map).card * (F.image vu2Map).card) := by rw [Finset.card_product]
    _ ≤ 4 * ((4 * ((2 * W1_val).divisors.card) ^ 3) *
        (4 * ((2 * W2_val).divisors.card) ^ 3)) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul h_vu1_card h_vu2_card)
    _ = 64 * ((2 * W1_val).divisors.card) ^ 3 * ((2 * W2_val).divisors.card) ^ 3 := by ring

/-- Helper lemma: for positive integers `x₀, x₁, x₂, x₃ ≥ 1` with `x₀^4 + x₁^4 + x₂^4 + x₃^4 = n`,
the absolute differences `u₁ = |x₀ - x₁|` and `u₂ = |x₂ - x₃|` satisfy `u₁^4 + u₂^4 < n`, and
`W₁ = (x₀ + x₁)^2 + 3 u₁^2`, `W₂ = (x₂ + x₃)^2 + 3 u₂^2` satisfy
`W₁^2 + 1 * W₂^2 = 8 * (n + (u₁^4 + u₂^4))` and `1 ≤ W₁, W₂`. -/
lemma diff_fourth_powers_nat_props (x0 x1 x2 x3 n : ℕ)
    (h0 : 0 < x0) (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3)
    (hsum : x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4 = n) :
    let u1 := Int.natAbs ((x0 : ℤ) - (x1 : ℤ))
    let u2 := Int.natAbs ((x2 : ℤ) - (x3 : ℤ))
    let W1 := (x0 + x1) ^ 2 + 3 * u1 ^ 2
    let W2 := (x2 + x3) ^ 2 + 3 * u2 ^ 2
    u1 ^ 4 + u2 ^ 4 < n ∧
    ((u1 ^ 4 + u2 ^ 4 : ℕ) : ℤ) = ((x0 : ℤ) - (x1 : ℤ)) ^ 4 + ((x2 : ℤ) - (x3 : ℤ)) ^ 4 ∧
    W1 ^ 2 + 1 * W2 ^ 2 = 8 * (n + (u1 ^ 4 + u2 ^ 4)) ∧
    1 ≤ W1 ∧ 1 ≤ W2 := by
  intro u1 u2 W1 W2
  have hu1_sq : ((u1 : ℤ) ^ 2) = ((x0 : ℤ) - (x1 : ℤ)) ^ 2 := Int.natAbs_sq ((x0 : ℤ) - (x1 : ℤ))
  have hu2_sq : ((u2 : ℤ) ^ 2) = ((x2 : ℤ) - (x3 : ℤ)) ^ 2 := Int.natAbs_sq ((x2 : ℤ) - (x3 : ℤ))
  have hu1_pow4 : ((u1 : ℤ) ^ 4) = ((x0 : ℤ) - (x1 : ℤ)) ^ 4 := by
    calc (u1 : ℤ) ^ 4 = ((u1 : ℤ) ^ 2) ^ 2 := by ring
      _ = (((x0 : ℤ) - (x1 : ℤ)) ^ 2) ^ 2 := by rw [hu1_sq]
      _ = ((x0 : ℤ) - (x1 : ℤ)) ^ 4 := by ring
  have hu2_pow4 : ((u2 : ℤ) ^ 4) = ((x2 : ℤ) - (x3 : ℤ)) ^ 4 := by
    calc (u2 : ℤ) ^ 4 = ((u2 : ℤ) ^ 2) ^ 2 := by ring
      _ = (((x2 : ℤ) - (x3 : ℤ)) ^ 2) ^ 2 := by rw [hu2_sq]
      _ = ((x2 : ℤ) - (x3 : ℤ)) ^ 4 := by ring
  have hu1_4_lt : u1 ^ 4 < x0 ^ 4 + x1 ^ 4 := by
    have h_z : ((u1 : ℤ) ^ 4) < (x0 : ℤ) ^ 4 + (x1 : ℤ) ^ 4 := by
      rw [hu1_pow4]
      have h0z : (1 : ℤ) ≤ x0 := by exact_mod_cast h0
      have h1z : (1 : ℤ) ≤ x1 := by exact_mod_cast h1
      have h_prod : (1 : ℤ) ≤ (x0 : ℤ) * (x1 : ℤ) := by nlinarith
      have h_diff : (x0 : ℤ) ^ 4 + (x1 : ℤ) ^ 4 - ((x0 : ℤ) - (x1 : ℤ)) ^ 4 =
          4 * ((x0 : ℤ) * (x1 : ℤ)) * ((x0 : ℤ) - (x1 : ℤ)) ^ 2 +
            2 * ((x0 : ℤ) * (x1 : ℤ)) ^ 2 := by ring
      nlinarith [sq_nonneg ((x0 : ℤ) - (x1 : ℤ))]
    exact_mod_cast h_z
  have hu2_4_lt : u2 ^ 4 < x2 ^ 4 + x3 ^ 4 := by
    have h_z : ((u2 : ℤ) ^ 4) < (x2 : ℤ) ^ 4 + (x3 : ℤ) ^ 4 := by
      rw [hu2_pow4]
      have h2z : (1 : ℤ) ≤ x2 := by exact_mod_cast h2
      have h3z : (1 : ℤ) ≤ x3 := by exact_mod_cast h3
      have h_prod : (1 : ℤ) ≤ (x2 : ℤ) * (x3 : ℤ) := by nlinarith
      have h_diff : (x2 : ℤ) ^ 4 + (x3 : ℤ) ^ 4 - ((x2 : ℤ) - (x3 : ℤ)) ^ 4 =
          4 * ((x2 : ℤ) * (x3 : ℤ)) * ((x2 : ℤ) - (x3 : ℤ)) ^ 2 +
            2 * ((x2 : ℤ) * (x3 : ℤ)) ^ 2 := by ring
      nlinarith [sq_nonneg ((x2 : ℤ) - (x3 : ℤ))]
    exact_mod_cast h_z
  have h_u_lt_n : u1 ^ 4 + u2 ^ 4 < n := by omega
  have h_u_eq : ((u1 ^ 4 + u2 ^ 4 : ℕ) : ℤ) =
      ((x0 : ℤ) - (x1 : ℤ)) ^ 4 + ((x2 : ℤ) - (x3 : ℤ)) ^ 4 := by
    push_cast; rw [hu1_pow4, hu2_pow4]
  have h_id_z : ((W1 : ℤ) ^ 2 + 1 * (W2 : ℤ) ^ 2) =
      8 * ((n : ℤ) + ((u1 : ℤ) ^ 4 + (u2 : ℤ) ^ 4)) := by
    have hW1_z : (W1 : ℤ) = ((x0 : ℤ) + (x1 : ℤ)) ^ 2 + 3 * ((x0 : ℤ) - (x1 : ℤ)) ^ 2 := by
      dsimp [W1]; rw [hu1_sq]
    have hW2_z : (W2 : ℤ) = ((x2 : ℤ) + (x3 : ℤ)) ^ 2 + 3 * ((x2 : ℤ) - (x3 : ℤ)) ^ 2 := by
      dsimp [W2]; rw [hu2_sq]
    have hn_z : (n : ℤ) = (x0 : ℤ) ^ 4 + (x1 : ℤ) ^ 4 + (x2 : ℤ) ^ 4 + (x3 : ℤ) ^ 4 := by
      exact_mod_cast hsum.symm
    rw [hW1_z, hW2_z, hu1_pow4, hu2_pow4, hn_z]
    linear_combination single_diff_fourth_powers_collapse_identity
      (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)
  have hW1_pos : 1 ≤ W1 := by dsimp [W1]; nlinarith
  have hW2_pos : 1 ≤ W2 := by dsimp [W2]; nlinarith
  refine ⟨h_u_lt_n, h_u_eq, by exact_mod_cast h_id_z, hW1_pos, hW2_pos⟩

/-- Helper lemma: on any finite set `Fm` of solutions `a ∈ S₄(n)` with fixed
`((a 0 : ℤ) - (a 1 : ℤ))^4 + ((a 2 : ℤ) - (a 3 : ℤ))^4 = m`, the cardinality of `Fm`
is bounded by `256 * C₀^9 * 32^ε * n^ε`. -/
lemma card_diff_fourth_m_fiber_le (ε C₀ : ℝ) (_hε : 0 < ε) (hC₀ : 0 < C₀)
    (hdiv : ∀ m n : ℕ, 1 ≤ m → m ≤ n → (m.divisors.card : ℝ) ≤ C₀ * (n : ℝ) ^ (ε / 9))
    (n : ℕ) (_hn : 1 ≤ n) (m : ℤ)
    (Fm : Finset (Fin 4 → Fin (n + 1)))
    (hFm_S : ∀ a ∈ Fm, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
    (hFm_m : ∀ a ∈ Fm, ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 + ((a 2 : ℤ) - (a 3 : ℤ)) ^ 4 = m) :
    (Fm.card : ℝ) ≤ 256 * C₀ ^ 9 * (32 : ℝ) ^ ε * (n : ℝ) ^ ε := by
  rcases Fm.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀Fm⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  let u1 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ Int.natAbs ((a 0 : ℤ) - (a 1 : ℤ))
  let u2 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ Int.natAbs ((a 2 : ℤ) - (a 3 : ℤ))
  let v1 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ (a 0 : ℕ) + (a 1 : ℕ)
  let v2 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ (a 2 : ℕ) + (a 3 : ℕ)
  let W1 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ v1 a ^ 2 + 3 * u1 a ^ 2
  let W2 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ v2 a ^ 2 + 3 * u2 a ^ 2
  have h_m_props : ∀ a ∈ Fm,
      u1 a ^ 4 + u2 a ^ 4 < n ∧
      m = ((u1 a ^ 4 + u2 a ^ 4 : ℕ) : ℤ) ∧
      W1 a ^ 2 + 1 * W2 a ^ 2 = 8 * (n + (u1 a ^ 4 + u2 a ^ 4)) ∧
      1 ≤ W1 a ∧ 1 ≤ W2 a := by
    intro a ha
    obtain ⟨hpos, hsum⟩ := hFm_S a ha
    rw [Fin.sum_univ_four] at hsum
    obtain ⟨h_lt, h_eq, h_W, hW1, hW2⟩ :=
      diff_fourth_powers_nat_props (a 0) (a 1) (a 2) (a 3) n
        (hpos 0) (hpos 1) (hpos 2) (hpos 3) hsum
    exact ⟨h_lt, (hFm_m a ha).symm.trans h_eq.symm, h_W, hW1, hW2⟩
  let m_nat : ℕ := u1 a₀ ^ 4 + u2 a₀ ^ 4
  have hm_lt_n : m_nat < n := (h_m_props a₀ ha₀Fm).1
  let M₀ : ℕ := 8 * (n + m_nat)
  have hM₀_pos : 1 ≤ M₀ := by dsimp [M₀]; omega
  have hM₀_le : M₀ ≤ 16 * n := by dsimp [M₀]; omega
  let wMap : (Fin 4 → Fin (n + 1)) → ℕ × ℕ := fun a ↦ (W1 a, W2 a)
  have hW_img : ∀ p ∈ Fm.image wMap, p.1 ^ 2 + 1 * p.2 ^ 2 = M₀ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    obtain ⟨_, hm_a, hW_a, _, _⟩ := h_m_props a ha
    have hm_a₀ := (h_m_props a₀ ha₀Fm).2.1
    have h_eq_m : u1 a ^ 4 + u2 a ^ 4 = m_nat := by
      have : ((u1 a ^ 4 + u2 a ^ 4 : ℕ) : ℤ) = (m_nat : ℤ) := hm_a.symm.trans hm_a₀
      exact_mod_cast this
    dsimp [wMap, M₀]
    rw [← h_eq_m]
    exact hW_a
  have h_W_card : (Fm.image wMap).card ≤ 4 * ((2 * M₀).divisors.card) ^ 3 := by
    have h1 := card_binary_quad_le 1 M₀ le_rfl hM₀_pos (Fm.image wMap) hW_img
    have h2 : 1 ≤ ((2 * M₀).divisors.card) ^ 3 :=
      one_le_pow₀ (one_le_card_divisors_two_mul hM₀_pos)
    omega
  have h_W_rpow : ((Fm.image wMap).card : ℝ) ≤
      4 * C₀ ^ 3 * (32 : ℝ) ^ (ε / 3) * (n : ℝ) ^ (ε / 3) := by
    have h_cast : ((Fm.image wMap).card : ℝ) ≤ 4 * ((2 * M₀).divisors.card : ℝ) ^ 3 := by
      exact_mod_cast h_W_card
    have h_div : ((2 * M₀).divisors.card : ℝ) ≤ C₀ * ((32 * n : ℕ) : ℝ) ^ (ε / 9) :=
      hdiv (2 * M₀) (32 * n) (by omega) (by omega)
    have h_pow : ((2 * M₀).divisors.card : ℝ) ^ 3 ≤ (C₀ * ((32 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h_div 3
    have h_rpow : (((32 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 =
        (32 : ℝ) ^ (ε / 3) * (n : ℝ) ^ (ε / 3) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity),
        mul_pow, ← Real.rpow_natCast ((32 : ℝ) ^ (ε / 9)) 3,
        ← Real.rpow_natCast ((n : ℝ) ^ (ε / 9)) 3,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      have hexp : ε / 9 * (3 : ℕ) = ε / 3 := by push_cast; ring
      rw [hexp]
    calc ((Fm.image wMap).card : ℝ)
      _ ≤ 4 * (C₀ * ((32 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 := by linarith
      _ = 4 * C₀ ^ 3 * (((32 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 := by ring
      _ = 4 * C₀ ^ 3 * (32 : ℝ) ^ (ε / 3) * (n : ℝ) ^ (ε / 3) := by rw [h_rpow]; ring
  have h_sub_W : ∀ p ∈ Fm.image wMap,
      (((Fm.filter (fun a ↦ wMap a = p)).card : ℝ) ≤
        64 * C₀ ^ 6 * (32 : ℝ) ^ (2 * ε / 3) * (n : ℝ) ^ (2 * ε / 3)) := by
    rintro ⟨W1_val, W2_val⟩ hp
    rcases Finset.mem_image.mp hp with ⟨a_p, ha_p, hp_eq⟩
    have hW1_eq : W1 a_p = W1_val := (Prod.mk.inj hp_eq).1
    have hW2_eq : W2 a_p = W2_val := (Prod.mk.inj hp_eq).2
    obtain ⟨_, _, _, hW1_pos_a, hW2_pos_a⟩ := h_m_props a_p ha_p
    have hW_sum : W1_val ^ 2 + 1 * W2_val ^ 2 = M₀ := hW_img (W1_val, W2_val) hp
    have hW1_pos : 1 ≤ W1_val := hW1_eq ▸ hW1_pos_a
    have hW2_pos : 1 ≤ W2_val := hW2_eq ▸ hW2_pos_a
    have hW1_sq : W1_val ≤ W1_val ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) W1_val
    have hW2_sq : W2_val ≤ W2_val ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) W2_val
    have hW1_le : W1_val ≤ 16 * n := by omega
    have hW2_le : W2_val ≤ 16 * n := by omega
    have h_Fp_nat : (Fm.filter (fun a ↦ wMap a = (W1_val, W2_val))).card ≤
        64 * ((2 * W1_val).divisors.card) ^ 3 * ((2 * W2_val).divisors.card) ^ 3 :=
      card_diff_fourth_w_fiber_le n W1_val W2_val hW1_pos hW2_pos _
        (fun a ha ↦ (Prod.mk.inj (Finset.mem_filter.mp ha).2).1)
        (fun a ha ↦ (Prod.mk.inj (Finset.mem_filter.mp ha).2).2)
    have h_Fp_cast : ((Fm.filter (fun a ↦ wMap a = (W1_val, W2_val))).card : ℝ) ≤
        64 * ((2 * W1_val).divisors.card : ℝ) ^ 3 * ((2 * W2_val).divisors.card : ℝ) ^ 3 := by
      exact_mod_cast h_Fp_nat
    have h_div1 : ((2 * W1_val).divisors.card : ℝ) ≤ C₀ * ((32 * n : ℕ) : ℝ) ^ (ε / 9) :=
      hdiv (2 * W1_val) (32 * n) (by omega) (by omega)
    have h_div2 : ((2 * W2_val).divisors.card : ℝ) ≤ C₀ * ((32 * n : ℕ) : ℝ) ^ (ε / 9) :=
      hdiv (2 * W2_val) (32 * n) (by omega) (by omega)
    have h_pow1 : ((2 * W1_val).divisors.card : ℝ) ^ 3 ≤
        (C₀ * ((32 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h_div1 3
    have h_pow2 : ((2 * W2_val).divisors.card : ℝ) ^ 3 ≤
        (C₀ * ((32 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h_div2 3
    have h_prod : ((2 * W1_val).divisors.card : ℝ) ^ 3 * ((2 * W2_val).divisors.card : ℝ) ^ 3 ≤
        (C₀ * ((32 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 * (C₀ * ((32 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 :=
      mul_le_mul h_pow1 h_pow2 (by positivity) (by positivity)
    have h_rpow : (((32 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 6 =
        (32 : ℝ) ^ (2 * ε / 3) * (n : ℝ) ^ (2 * ε / 3) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity),
        mul_pow, ← Real.rpow_natCast ((32 : ℝ) ^ (ε / 9)) 6,
        ← Real.rpow_natCast ((n : ℝ) ^ (ε / 9)) 6,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      have hexp : ε / 9 * (6 : ℕ) = 2 * ε / 3 := by push_cast; ring
      rw [hexp]
    calc ((Fm.filter (fun a ↦ wMap a = (W1_val, W2_val))).card : ℝ)
      _ ≤ 64 * ((C₀ * ((32 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 *
          (C₀ * ((32 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3) := by linarith
      _ = 64 * C₀ ^ 6 * (((32 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 6 := by ring
      _ = 64 * C₀ ^ 6 * (32 : ℝ) ^ (2 * ε / 3) * (n : ℝ) ^ (2 * ε / 3) := by rw [h_rpow]; ring
  have h_Fm_eq : (Fm.card : ℝ) =
      ∑ p ∈ Fm.image wMap, ((Fm.filter (fun a ↦ wMap a = p)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image wMap Fm
  calc (Fm.card : ℝ)
    _ = ∑ p ∈ Fm.image wMap, ((Fm.filter (fun a ↦ wMap a = p)).card : ℝ) := h_Fm_eq
    _ ≤ ∑ _p ∈ Fm.image wMap,
        (64 * C₀ ^ 6 * (32 : ℝ) ^ (2 * ε / 3) * (n : ℝ) ^ (2 * ε / 3)) :=
        Finset.sum_le_sum h_sub_W
    _ = ((Fm.image wMap).card : ℝ) *
        (64 * C₀ ^ 6 * (32 : ℝ) ^ (2 * ε / 3) * (n : ℝ) ^ (2 * ε / 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * C₀ ^ 3 * (32 : ℝ) ^ (ε / 3) * (n : ℝ) ^ (ε / 3)) *
        (64 * C₀ ^ 6 * (32 : ℝ) ^ (2 * ε / 3) * (n : ℝ) ^ (2 * ε / 3)) :=
        mul_le_mul_of_nonneg_right h_W_rpow (by positivity)
    _ = 256 * C₀ ^ 9 * (32 : ℝ) ^ ε * (n : ℝ) ^ ε := by
        have h32 : (32 : ℝ) ^ (ε / 3) * (32 : ℝ) ^ (2 * ε / 3) = (32 : ℝ) ^ ε := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        have hn_add : (n : ℝ) ^ (ε / 3) * (n : ℝ) ^ (2 * ε / 3) = (n : ℝ) ^ ε := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        linear_combination
          256 * C₀ ^ 9 * (n : ℝ) ^ ε * h32 +
          256 * C₀ ^ 9 * (32 : ℝ) ^ (ε / 3) * (32 : ℝ) ^ (2 * ε / 3) * hn_add

/-- Unconditional single difference-of-fourth-powers fiber bound on `S₄(n)`:
For every `ε > 0`, there exists `C > 0` such that for any `n ≥ 1` and any subset `S` of
solutions `(a₀, a₁, a₂, a₃)` to `a₀^4 + a₁^4 + a₂^4 + a₃^4 = n` with `aᵢ > 0`,
`(S.card : ℝ) ≤ C * n^ε * ((S.image f).card : ℝ)` where
`f a = ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 + ((a 2 : ℤ) - (a 3 : ℤ)) ^ 4`. -/
theorem card_four_fourth_powers_le_mul_diff_fourth_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∀ S : Finset (Fin 4 → Fin (n + 1)),
        (∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n) →
        let f : (Fin 4 → Fin (n + 1)) → ℤ :=
          fun a ↦ ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 + ((a 2 : ℤ) - (a 3 : ℤ)) ^ 4
        (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  have hε9 : 0 < ε / 9 := by linarith
  rcases card_divisors_le_rpow_of_le (ε / 9) hε9 with ⟨C₀, hC₀, hdiv⟩
  let C : ℝ := 256 * C₀ ^ 9 * (32 : ℝ) ^ ε
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  have h_fiber : ∀ m ∈ S.image f,
      (((S.filter (fun a ↦ f a = m)).card : ℝ) ≤ C * (n : ℝ) ^ ε) := by
    intro m _hm
    exact card_diff_fourth_m_fiber_le ε C₀ hε hC₀ hdiv n hn m _
      (fun a ha ↦ hS a (Finset.mem_filter.mp ha).1)
      (fun a ha ↦ (Finset.mem_filter.mp ha).2)
  have h_sum_eq : (S.card : ℝ) =
      ∑ m ∈ S.image f, ((S.filter (fun a ↦ f a = m)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image f S
  calc (S.card : ℝ)
    _ = ∑ m ∈ S.image f, ((S.filter (fun a ↦ f a = m)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _m ∈ S.image f, (C * (n : ℝ) ^ ε) := Finset.sum_le_sum h_fiber
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Ferrari resolvent and Euler-Rodrigues Hadamard identity:
For `P₁ = x₀^2 x₁^2 + x₂^2 x₃^2`, `P₂ = x₀^2 x₂^2 + x₁^2 x₃^2`, `P₃ = x₀^2 x₃^2 + x₁^2 x₂^2`,
and `s₄ = x₀^4 + x₁^4 + x₂^4 + x₃^4`:
1. `(x₀^2 + x₁^2)^2 + (x₂^2 + x₃^2)^2 = s₄ + 2 P₁` and `(x₀^2 - x₁^2)^2 + (x₂^2 - x₃^2)^2 = s₄ - 2 P₁`,
2. The Hadamard transform of `(s₄, 2 P₁, 2 P₂, 2 P₃)` equals `(L₀^2, L₁^2, L₂^2, L₃^2)`. -/
theorem ferrari_resolvent_hadamard_identity (x0 x1 x2 x3 : ℤ) :
    let s4 := x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4
    let P1 := x0 ^ 2 * x1 ^ 2 + x2 ^ 2 * x3 ^ 2
    let P2 := x0 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2
    let P3 := x0 ^ 2 * x3 ^ 2 + x1 ^ 2 * x2 ^ 2
    let L0 := x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2
    let L1 := x0 ^ 2 + x1 ^ 2 - x2 ^ 2 - x3 ^ 2
    let L2 := x0 ^ 2 - x1 ^ 2 + x2 ^ 2 - x3 ^ 2
    let L3 := x0 ^ 2 - x1 ^ 2 - x2 ^ 2 + x3 ^ 2
    ((x0 ^ 2 + x1 ^ 2) ^ 2 + (x2 ^ 2 + x3 ^ 2) ^ 2 = s4 + 2 * P1) ∧
    ((x0 ^ 2 - x1 ^ 2) ^ 2 + (x2 ^ 2 - x3 ^ 2) ^ 2 = s4 - 2 * P1) ∧
    (s4 + 2 * P1 + 2 * P2 + 2 * P3 = L0 ^ 2) ∧
    (s4 + 2 * P1 - 2 * P2 - 2 * P3 = L1 ^ 2) ∧
    (s4 - 2 * P1 + 2 * P2 - 2 * P3 = L2 ^ 2) ∧
    (s4 - 2 * P1 - 2 * P2 + 2 * P3 = L3 ^ 2) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Helper lemma: on any finite set `F` of 4-tuples `a : Fin 4 → Fin (n + 1)` with fixed
`A = a₀^2 + a₁^2` and `B = a₂^2 + a₃^2` (where `1 ≤ A, B`), the cardinality of `F` is at most
`16 * ((2 * A).divisors.card) ^ 3 * ((2 * B).divisors.card) ^ 3`. -/
lemma card_sum_sq_pair_fiber_le (n A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (F : Finset (Fin 4 → Fin (n + 1)))
    (hF_A : ∀ a ∈ F, (a 0 : ℕ) ^ 2 + (a 1 : ℕ) ^ 2 = A)
    (hF_B : ∀ a ∈ F, (a 2 : ℕ) ^ 2 + (a 3 : ℕ) ^ 2 = B) :
    F.card ≤ 16 * ((2 * A).divisors.card) ^ 3 * ((2 * B).divisors.card) ^ 3 := by
  let p1 : (Fin 4 → Fin (n + 1)) → ℕ × ℕ := fun a ↦ ((a 0 : ℕ), (a 1 : ℕ))
  let p2 : (Fin 4 → Fin (n + 1)) → ℕ × ℕ := fun a ↦ ((a 2 : ℕ), (a 3 : ℕ))
  let p12 : (Fin 4 → Fin (n + 1)) → (ℕ × ℕ) × (ℕ × ℕ) := fun a ↦ (p1 a, p2 a)
  have h_inj : Set.InjOn p12 F := by
    intro a₁ _ a₂ _ heq
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    ext i
    fin_cases i
    · exact (Prod.mk.inj h1).1
    · exact (Prod.mk.inj h1).2
    · exact (Prod.mk.inj h2).1
    · exact (Prod.mk.inj h2).2
  have h_sub : F.image p12 ⊆ (F.image p1) ×ˢ (F.image p2) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ ha⟩
  have hp1_eq : ∀ q ∈ F.image p1, q.1 ^ 2 + 1 * q.2 ^ 2 = A := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    have h := hF_A a ha
    dsimp [p1]; omega
  have hp2_eq : ∀ q ∈ F.image p2, q.1 ^ 2 + 1 * q.2 ^ 2 = B := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    have h := hF_B a ha
    dsimp [p2]; omega
  have hp1_card : (F.image p1).card ≤ 4 * ((2 * A).divisors.card) ^ 3 := by
    have h1 := card_binary_quad_le 1 A le_rfl hA (F.image p1) hp1_eq
    have h2 : 1 ≤ ((2 * A).divisors.card) ^ 3 := one_le_pow₀ (one_le_card_divisors_two_mul hA)
    omega
  have hp2_card : (F.image p2).card ≤ 4 * ((2 * B).divisors.card) ^ 3 := by
    have h1 := card_binary_quad_le 1 B le_rfl hB (F.image p2) hp2_eq
    have h2 : 1 ≤ ((2 * B).divisors.card) ^ 3 := one_le_pow₀ (one_le_card_divisors_two_mul hB)
    omega
  calc F.card
    _ = (F.image p12).card := (Finset.card_image_of_injOn h_inj).symm
    _ ≤ ((F.image p1) ×ˢ (F.image p2)).card := Finset.card_le_card h_sub
    _ = (F.image p1).card * (F.image p2).card := Finset.card_product _ _
    _ ≤ (4 * ((2 * A).divisors.card) ^ 3) * (4 * ((2 * B).divisors.card) ^ 3) :=
        Nat.mul_le_mul hp1_card hp2_card
    _ = 16 * ((2 * A).divisors.card) ^ 3 * ((2 * B).divisors.card) ^ 3 := by ring

/-- Helper lemma: on any finite set `Fm` of solutions `a ∈ S₄(n)` with fixed Ferrari resolvent root
`(a 0 * a 1)^2 + (a 2 * a 3)^2 = m`, the cardinality of `Fm` is bounded by
`64 * C₀^9 * 4^ε * n^ε`. -/
lemma card_ferrari_resolvent_fiber_le (ε C₀ : ℝ) (_hε : 0 < ε) (hC₀ : 0 < C₀)
    (hdiv : ∀ m n : ℕ, 1 ≤ m → m ≤ n → (m.divisors.card : ℝ) ≤ C₀ * (n : ℝ) ^ (ε / 9))
    (n m : ℕ) (_hn : 1 ≤ n)
    (Fm : Finset (Fin 4 → Fin (n + 1)))
    (hFm_S : ∀ a ∈ Fm, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
    (hFm_m : ∀ a ∈ Fm, ((a 0 : ℕ) * (a 1 : ℕ)) ^ 2 + ((a 2 : ℕ) * (a 3 : ℕ)) ^ 2 = m) :
    (Fm.card : ℝ) ≤ 64 * C₀ ^ 9 * (4 : ℝ) ^ ε * (n : ℝ) ^ ε := by
  rcases Fm.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀Fm⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  let A_fn : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ (a 0 : ℕ) ^ 2 + (a 1 : ℕ) ^ 2
  let B_fn : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ (a 2 : ℕ) ^ 2 + (a 3 : ℕ) ^ 2
  let abMap : (Fin 4 → Fin (n + 1)) → ℕ × ℕ := fun a ↦ (A_fn a, B_fn a)
  let M₀ : ℕ := n + 2 * m
  have h_ab_props : ∀ a ∈ Fm,
      A_fn a ^ 2 + 1 * B_fn a ^ 2 = M₀ ∧ 2 * m ≤ n ∧ 1 ≤ A_fn a ∧ 1 ≤ B_fn a := by
    intro a ha
    obtain ⟨hpos, hsum⟩ := hFm_S a ha
    rw [Fin.sum_univ_four] at hsum
    have hm_a := hFm_m a ha
    have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2; have h3 := hpos 3
    have h_sum_ab : A_fn a ^ 2 + 1 * B_fn a ^ 2 = M₀ := by
      dsimp [A_fn, B_fn, M₀]
      linarith [show ((a 0 : ℕ) ^ 2 + (a 1 : ℕ) ^ 2) ^ 2 +
          1 * ((a 2 : ℕ) ^ 2 + (a 3 : ℕ) ^ 2) ^ 2 =
          ((a 0 : ℕ) ^ 4 + (a 1 : ℕ) ^ 4 + (a 2 : ℕ) ^ 4 + (a 3 : ℕ) ^ 4) +
          2 * (((a 0 : ℕ) * (a 1 : ℕ)) ^ 2 + ((a 2 : ℕ) * (a 3 : ℕ)) ^ 2) by ring]
    have h_2m_le : 2 * m ≤ n := by
      have h_z : 2 * (m : ℤ) ≤ (n : ℤ) := by
        have hm_z : (m : ℤ) = ((a 0 : ℕ) : ℤ) ^ 2 * ((a 1 : ℕ) : ℤ) ^ 2 +
            ((a 2 : ℕ) : ℤ) ^ 2 * ((a 3 : ℕ) : ℤ) ^ 2 := by
          rw [← hm_a]; push_cast; ring
        have hn_z : (n : ℤ) = ((a 0 : ℕ) : ℤ) ^ 4 + ((a 1 : ℕ) : ℤ) ^ 4 +
            ((a 2 : ℕ) : ℤ) ^ 4 + ((a 3 : ℕ) : ℤ) ^ 4 := by
          exact_mod_cast hsum.symm
        have h_diff : (n : ℤ) - 2 * (m : ℤ) =
            (((a 0 : ℕ) : ℤ) ^ 2 - ((a 1 : ℕ) : ℤ) ^ 2) ^ 2 +
            (((a 2 : ℕ) : ℤ) ^ 2 - ((a 3 : ℕ) : ℤ) ^ 2) ^ 2 := by
          rw [hn_z, hm_z]; ring
        nlinarith [sq_nonneg (((a 0 : ℕ) : ℤ) ^ 2 - ((a 1 : ℕ) : ℤ) ^ 2),
          sq_nonneg (((a 2 : ℕ) : ℤ) ^ 2 - ((a 3 : ℕ) : ℤ) ^ 2)]
      exact_mod_cast h_z
    have hA_pos : 1 ≤ A_fn a := by dsimp [A_fn]; nlinarith
    have hB_pos : 1 ≤ B_fn a := by dsimp [B_fn]; nlinarith
    exact ⟨h_sum_ab, h_2m_le, hA_pos, hB_pos⟩
  have h2m_le_n : 2 * m ≤ n := (h_ab_props a₀ ha₀Fm).2.1
  have hM₀_pos : 1 ≤ M₀ := by dsimp [M₀]; omega
  have hM₀_le : M₀ ≤ 2 * n := by dsimp [M₀]; omega
  have hab_img : ∀ p ∈ Fm.image abMap, p.1 ^ 2 + 1 * p.2 ^ 2 = M₀ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    exact (h_ab_props a ha).1
  have h_ab_card : (Fm.image abMap).card ≤ 4 * ((2 * M₀).divisors.card) ^ 3 := by
    have h1 := card_binary_quad_le 1 M₀ le_rfl hM₀_pos (Fm.image abMap) hab_img
    have h2 : 1 ≤ ((2 * M₀).divisors.card) ^ 3 :=
      one_le_pow₀ (one_le_card_divisors_two_mul hM₀_pos)
    omega
  have h_ab_rpow : ((Fm.image abMap).card : ℝ) ≤
      4 * C₀ ^ 3 * (4 : ℝ) ^ (ε / 3) * (n : ℝ) ^ (ε / 3) := by
    have h_cast : ((Fm.image abMap).card : ℝ) ≤ 4 * ((2 * M₀).divisors.card : ℝ) ^ 3 := by
      exact_mod_cast h_ab_card
    have h_div : ((2 * M₀).divisors.card : ℝ) ≤ C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 9) :=
      hdiv (2 * M₀) (4 * n) (by omega) (by omega)
    have h_pow : ((2 * M₀).divisors.card : ℝ) ^ 3 ≤ (C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h_div 3
    have h_rpow : (((4 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 =
        (4 : ℝ) ^ (ε / 3) * (n : ℝ) ^ (ε / 3) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity),
        mul_pow, ← Real.rpow_natCast ((4 : ℝ) ^ (ε / 9)) 3,
        ← Real.rpow_natCast ((n : ℝ) ^ (ε / 9)) 3,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      have hexp : ε / 9 * (3 : ℕ) = ε / 3 := by push_cast; ring
      rw [hexp]
    calc ((Fm.image abMap).card : ℝ)
      _ ≤ 4 * (C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 := by linarith
      _ = 4 * C₀ ^ 3 * (((4 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 := by ring
      _ = 4 * C₀ ^ 3 * (4 : ℝ) ^ (ε / 3) * (n : ℝ) ^ (ε / 3) := by rw [h_rpow]; ring
  have h_sub_ab : ∀ p ∈ Fm.image abMap,
      (((Fm.filter (fun a ↦ abMap a = p)).card : ℝ) ≤
        16 * C₀ ^ 6 * (4 : ℝ) ^ (2 * ε / 3) * (n : ℝ) ^ (2 * ε / 3)) := by
    rintro ⟨A_val, B_val⟩ hp
    rcases Finset.mem_image.mp hp with ⟨a_p, ha_p, hp_eq⟩
    have hA_eq : A_fn a_p = A_val := (Prod.mk.inj hp_eq).1
    have hB_eq : B_fn a_p = B_val := (Prod.mk.inj hp_eq).2
    obtain ⟨_, _, hA_pos_a, hB_pos_a⟩ := h_ab_props a_p ha_p
    have hab_sum : A_val ^ 2 + 1 * B_val ^ 2 = M₀ := hab_img (A_val, B_val) hp
    have hA_pos : 1 ≤ A_val := hA_eq ▸ hA_pos_a
    have hB_pos : 1 ≤ B_val := hB_eq ▸ hB_pos_a
    have hA_sq : A_val ≤ A_val ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) A_val
    have hB_sq : B_val ≤ B_val ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) B_val
    have hA_le : A_val ≤ 2 * n := by omega
    have hB_le : B_val ≤ 2 * n := by omega
    have h_Fp_nat : (Fm.filter (fun a ↦ abMap a = (A_val, B_val))).card ≤
        16 * ((2 * A_val).divisors.card) ^ 3 * ((2 * B_val).divisors.card) ^ 3 :=
      card_sum_sq_pair_fiber_le n A_val B_val hA_pos hB_pos _
        (fun a ha ↦ (Prod.mk.inj (Finset.mem_filter.mp ha).2).1)
        (fun a ha ↦ (Prod.mk.inj (Finset.mem_filter.mp ha).2).2)
    have h_Fp_cast : ((Fm.filter (fun a ↦ abMap a = (A_val, B_val))).card : ℝ) ≤
        16 * ((2 * A_val).divisors.card : ℝ) ^ 3 * ((2 * B_val).divisors.card : ℝ) ^ 3 := by
      exact_mod_cast h_Fp_nat
    have h_div1 : ((2 * A_val).divisors.card : ℝ) ≤ C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 9) :=
      hdiv (2 * A_val) (4 * n) (by omega) (by omega)
    have h_div2 : ((2 * B_val).divisors.card : ℝ) ≤ C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 9) :=
      hdiv (2 * B_val) (4 * n) (by omega) (by omega)
    have h_pow1 : ((2 * A_val).divisors.card : ℝ) ^ 3 ≤
        (C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h_div1 3
    have h_pow2 : ((2 * B_val).divisors.card : ℝ) ^ 3 ≤
        (C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h_div2 3
    have h_prod : ((2 * A_val).divisors.card : ℝ) ^ 3 * ((2 * B_val).divisors.card : ℝ) ^ 3 ≤
        (C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 * (C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 :=
      mul_le_mul h_pow1 h_pow2 (by positivity) (by positivity)
    have h_rpow : (((4 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 6 =
        (4 : ℝ) ^ (2 * ε / 3) * (n : ℝ) ^ (2 * ε / 3) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity),
        mul_pow, ← Real.rpow_natCast ((4 : ℝ) ^ (ε / 9)) 6,
        ← Real.rpow_natCast ((n : ℝ) ^ (ε / 9)) 6,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      have hexp : ε / 9 * (6 : ℕ) = 2 * ε / 3 := by push_cast; ring
      rw [hexp]
    calc ((Fm.filter (fun a ↦ abMap a = (A_val, B_val))).card : ℝ)
      _ ≤ 16 * ((C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3 *
          (C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 3) := by linarith
      _ = 16 * C₀ ^ 6 * (((4 * n : ℕ) : ℝ) ^ (ε / 9)) ^ 6 := by ring
      _ = 16 * C₀ ^ 6 * (4 : ℝ) ^ (2 * ε / 3) * (n : ℝ) ^ (2 * ε / 3) := by rw [h_rpow]; ring
  have h_Fm_eq : (Fm.card : ℝ) =
      ∑ p ∈ Fm.image abMap, ((Fm.filter (fun a ↦ abMap a = p)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image abMap Fm
  calc (Fm.card : ℝ)
    _ = ∑ p ∈ Fm.image abMap, ((Fm.filter (fun a ↦ abMap a = p)).card : ℝ) := h_Fm_eq
    _ ≤ ∑ _p ∈ Fm.image abMap,
        (16 * C₀ ^ 6 * (4 : ℝ) ^ (2 * ε / 3) * (n : ℝ) ^ (2 * ε / 3)) :=
        Finset.sum_le_sum h_sub_ab
    _ = ((Fm.image abMap).card : ℝ) *
        (16 * C₀ ^ 6 * (4 : ℝ) ^ (2 * ε / 3) * (n : ℝ) ^ (2 * ε / 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * C₀ ^ 3 * (4 : ℝ) ^ (ε / 3) * (n : ℝ) ^ (ε / 3)) *
        (16 * C₀ ^ 6 * (4 : ℝ) ^ (2 * ε / 3) * (n : ℝ) ^ (2 * ε / 3)) :=
        mul_le_mul_of_nonneg_right h_ab_rpow (by positivity)
    _ = 64 * C₀ ^ 9 * (4 : ℝ) ^ ε * (n : ℝ) ^ ε := by
        have h4 : (4 : ℝ) ^ (ε / 3) * (4 : ℝ) ^ (2 * ε / 3) = (4 : ℝ) ^ ε := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        have hn_add : (n : ℝ) ^ (ε / 3) * (n : ℝ) ^ (2 * ε / 3) = (n : ℝ) ^ ε := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        linear_combination
          64 * C₀ ^ 9 * (n : ℝ) ^ ε * h4 +
          64 * C₀ ^ 9 * (4 : ℝ) ^ (ε / 3) * (4 : ℝ) ^ (2 * ε / 3) * hn_add

/-- Unconditional Ferrari resolvent fiber bound on `S₄(n)`:
For every `ε > 0`, there exists `C > 0` such that for any `n ≥ 1` and any subset `S` of
solutions `(a₀, a₁, a₂, a₃)` to `a₀^4 + a₁^4 + a₂^4 + a₃^4 = n` with `aᵢ > 0`,
`(S.card : ℝ) ≤ C * n^ε * ((S.image f).card : ℝ)` where
`f a = (a 0 * a 1) ^ 2 + (a 2 * a 3) ^ 2`. -/
theorem card_four_fourth_powers_le_mul_sum_pair_prod_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∀ S : Finset (Fin 4 → Fin (n + 1)),
        (∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n) →
        let f : (Fin 4 → Fin (n + 1)) → ℕ :=
          fun a ↦ ((a 0 : ℕ) * (a 1 : ℕ)) ^ 2 + ((a 2 : ℕ) * (a 3 : ℕ)) ^ 2
        (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  have hε9 : 0 < ε / 9 := by linarith
  rcases card_divisors_le_rpow_of_le (ε / 9) hε9 with ⟨C₀, hC₀, hdiv⟩
  let C : ℝ := 64 * C₀ ^ 9 * (4 : ℝ) ^ ε
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  have h_fiber : ∀ m ∈ S.image f,
      (((S.filter (fun a ↦ f a = m)).card : ℝ) ≤ C * (n : ℝ) ^ ε) := by
    intro m _hm
    exact card_ferrari_resolvent_fiber_le ε C₀ hε hC₀ hdiv n m hn _
      (fun a ha ↦ hS a (Finset.mem_filter.mp ha).1)
      (fun a ha ↦ (Finset.mem_filter.mp ha).2)
  have h_sum_eq : (S.card : ℝ) =
      ∑ m ∈ S.image f, ((S.filter (fun a ↦ f a = m)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image f S
  calc (S.card : ℝ)
    _ = ∑ m ∈ S.image f, ((S.filter (fun a ↦ f a = m)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _m ∈ S.image f, (C * (n : ℝ) ^ ε) := Finset.sum_le_sum h_fiber
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Helper lemma: on any finite set `Fm` of solutions `a ∈ S₄(n)` with fixed difference of
squared pair-products `((a 0 : ℤ) * (a 1 : ℤ))^2 - ((a 2 : ℤ) * (a 3 : ℤ))^2 = m`,
the cardinality of `Fm` is bounded by `64 * C₀^6 * 4^ε * n^ε`. -/
lemma card_diff_pair_prod_sq_fiber_le (ε C₀ : ℝ) (_hε : 0 < ε) (hC₀ : 0 < C₀)
    (hdiv : ∀ m n : ℕ, 1 ≤ m → m ≤ n → (m.divisors.card : ℝ) ≤ C₀ * (n : ℝ) ^ (ε / 6))
    (n : ℕ) (_hn : 1 ≤ n) (m : ℤ)
    (Fm : Finset (Fin 4 → Fin (n + 1)))
    (hFm_S : ∀ a ∈ Fm, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
    (hFm_m : ∀ a ∈ Fm, ((a 0 : ℤ) * (a 1 : ℤ)) ^ 2 - ((a 2 : ℤ) * (a 3 : ℤ)) ^ 2 = m) :
    (Fm.card : ℝ) ≤ 64 * C₀ ^ 6 * (4 : ℝ) ^ ε * (n : ℝ) ^ ε := by
  rcases Fm.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀Fm⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  let s01 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ (a 0 : ℕ) ^ 2 + (a 1 : ℕ) ^ 2
  let s23 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ (a 2 : ℕ) ^ 2 + (a 3 : ℕ) ^ 2
  let d01 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ Int.natAbs ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2)
  let d23 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ Int.natAbs ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
  let M1_fn : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ s01 a ^ 2 + 1 * d23 a ^ 2
  let M2_fn : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ s23 a ^ 2 + 1 * d01 a ^ 2
  have h_props : ∀ a ∈ Fm,
      (M1_fn a : ℤ) = (n : ℤ) + 2 * m ∧
      (M2_fn a : ℤ) = (n : ℤ) - 2 * m ∧
      M1_fn a + M2_fn a = 2 * n ∧
      1 ≤ M1_fn a ∧ 1 ≤ M2_fn a := by
    intro a ha
    obtain ⟨hpos, hsum⟩ := hFm_S a ha
    rw [Fin.sum_univ_four] at hsum
    have hm_a := hFm_m a ha
    have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2; have h3 := hpos 3
    have hd01_sq : ((d01 a : ℤ) ^ 2) = ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 :=
      Int.natAbs_sq ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2)
    have hd23_sq : ((d23 a : ℤ) ^ 2) = ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 :=
      Int.natAbs_sq ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hsum.symm
    have hM1_z : (M1_fn a : ℤ) = (n : ℤ) + 2 * m := by
      dsimp [M1_fn, s01]; rw [hd23_sq, hn_z, ← hm_a]; ring
    have hM2_z : (M2_fn a : ℤ) = (n : ℤ) - 2 * m := by
      dsimp [M2_fn, s23]; rw [hd01_sq, hn_z, ← hm_a]; ring
    have hM_sum : M1_fn a + M2_fn a = 2 * n := by
      have : ((M1_fn a + M2_fn a : ℕ) : ℤ) = ((2 * n : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    have hM1_pos : 0 < M1_fn a := by dsimp [M1_fn, s01]; positivity
    have hM2_pos : 0 < M2_fn a := by dsimp [M2_fn, s23]; positivity
    exact ⟨hM1_z, hM2_z, hM_sum, hM1_pos, hM2_pos⟩
  let M1 : ℕ := M1_fn a₀
  let M2 : ℕ := M2_fn a₀
  obtain ⟨hM1_a₀, hM2_a₀, hM_sum₀, hM1_pos, hM2_pos⟩ := h_props a₀ ha₀Fm
  have hM1_le : M1 ≤ 2 * n := by omega
  have hM2_le : M2 ≤ 2 * n := by omega
  let map1 : (Fin 4 → Fin (n + 1)) → ℕ × ℕ := fun a ↦ (s01 a, d23 a)
  let map2 : (Fin 4 → Fin (n + 1)) → ℕ × ℕ := fun a ↦ (s23 a, d01 a)
  let map12 : (Fin 4 → Fin (n + 1)) → (ℕ × ℕ) × (ℕ × ℕ) := fun a ↦ (map1 a, map2 a)
  have h_img1 : ∀ p ∈ Fm.image map1, p.1 ^ 2 + 1 * p.2 ^ 2 = M1 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    have h_eq_z : (M1_fn a : ℤ) = (M1 : ℤ) := (h_props a ha).1.trans hM1_a₀.symm
    exact_mod_cast h_eq_z
  have h_img2 : ∀ p ∈ Fm.image map2, p.1 ^ 2 + 1 * p.2 ^ 2 = M2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    have h_eq_z : (M2_fn a : ℤ) = (M2 : ℤ) := (h_props a ha).2.1.trans hM2_a₀.symm
    exact_mod_cast h_eq_z
  have h_card1 : (Fm.image map1).card ≤ 4 * ((2 * M1).divisors.card) ^ 3 := by
    have h1 := card_binary_quad_le 1 M1 le_rfl hM1_pos (Fm.image map1) h_img1
    have h2 : 1 ≤ ((2 * M1).divisors.card) ^ 3 := one_le_pow₀ (one_le_card_divisors_two_mul hM1_pos)
    omega
  have h_card2 : (Fm.image map2).card ≤ 4 * ((2 * M2).divisors.card) ^ 3 := by
    have h1 := card_binary_quad_le 1 M2 le_rfl hM2_pos (Fm.image map2) h_img2
    have h2 : 1 ≤ ((2 * M2).divisors.card) ^ 3 := one_le_pow₀ (one_le_card_divisors_two_mul hM2_pos)
    omega
  have h_sub12 : Fm.image map12 ⊆ (Fm.image map1) ×ˢ (Fm.image map2) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ ha⟩
  have h_fiber12 : ∀ q ∈ Fm.image map12, (Fm.filter (fun a ↦ map12 a = q)).card ≤ 4 := by
    intro q _hq
    let Fq := Fm.filter (fun a ↦ map12 a = q)
    let signMap : (Fin 4 → Fin (n + 1)) → ℤ × ℤ :=
      fun a ↦ ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2, (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
    have h_inj : Set.InjOn signMap Fq := by
      intro a₁ ha₁ a₂ ha₂ heq
      have hq₁ : map12 a₁ = q := (Finset.mem_filter.mp ha₁).2
      have hq₂ : map12 a₂ = q := (Finset.mem_filter.mp ha₂).2
      have h_eq : map12 a₁ = map12 a₂ := hq₁.trans hq₂.symm
      have hs01 : (a₁ 0 : ℕ) ^ 2 + (a₁ 1 : ℕ) ^ 2 = (a₂ 0 : ℕ) ^ 2 + (a₂ 1 : ℕ) ^ 2 :=
        (Prod.mk.inj (Prod.mk.inj h_eq).1).1
      have hs23 : (a₁ 2 : ℕ) ^ 2 + (a₁ 3 : ℕ) ^ 2 = (a₂ 2 : ℕ) ^ 2 + (a₂ 3 : ℕ) ^ 2 :=
        (Prod.mk.inj (Prod.mk.inj h_eq).2).1
      have hd1 : (a₁ 0 : ℤ) ^ 2 - (a₁ 1 : ℤ) ^ 2 = (a₂ 0 : ℤ) ^ 2 - (a₂ 1 : ℤ) ^ 2 :=
        (Prod.mk.inj heq).1
      have hd2 : (a₁ 2 : ℤ) ^ 2 - (a₁ 3 : ℤ) ^ 2 = (a₂ 2 : ℤ) ^ 2 - (a₂ 3 : ℤ) ^ 2 :=
        (Prod.mk.inj heq).2
      have hs01_z : (a₁ 0 : ℤ) ^ 2 + (a₁ 1 : ℤ) ^ 2 = (a₂ 0 : ℤ) ^ 2 + (a₂ 1 : ℤ) ^ 2 := by
        exact_mod_cast hs01
      have hs23_z : (a₁ 2 : ℤ) ^ 2 + (a₁ 3 : ℤ) ^ 2 = (a₂ 2 : ℤ) ^ 2 + (a₂ 3 : ℤ) ^ 2 := by
        exact_mod_cast hs23
      have ha0_sq : (a₁ 0 : ℕ) ^ 2 = (a₂ 0 : ℕ) ^ 2 := by
        have : (a₁ 0 : ℤ) ^ 2 = (a₂ 0 : ℤ) ^ 2 := by linarith
        exact_mod_cast this
      have ha1_sq : (a₁ 1 : ℕ) ^ 2 = (a₂ 1 : ℕ) ^ 2 := by
        have : (a₁ 1 : ℤ) ^ 2 = (a₂ 1 : ℤ) ^ 2 := by linarith
        exact_mod_cast this
      have ha2_sq : (a₁ 2 : ℕ) ^ 2 = (a₂ 2 : ℕ) ^ 2 := by
        have : (a₁ 2 : ℤ) ^ 2 = (a₂ 2 : ℤ) ^ 2 := by linarith
        exact_mod_cast this
      have ha3_sq : (a₁ 3 : ℕ) ^ 2 = (a₂ 3 : ℕ) ^ 2 := by
        have : (a₁ 3 : ℤ) ^ 2 = (a₂ 3 : ℤ) ^ 2 := by linarith
        exact_mod_cast this
      ext i
      fin_cases i
      · exact Nat.pow_left_injective (by decide : 2 ≠ 0) ha0_sq
      · exact Nat.pow_left_injective (by decide : 2 ≠ 0) ha1_sq
      · exact Nat.pow_left_injective (by decide : 2 ≠ 0) ha2_sq
      · exact Nat.pow_left_injective (by decide : 2 ≠ 0) ha3_sq
    let s1 : Finset ℤ := {(q.2.2 : ℤ), -(q.2.2 : ℤ)}
    let s2 : Finset ℤ := {(q.1.2 : ℤ), -(q.1.2 : ℤ)}
    have h_img_sub : Fq.image signMap ⊆ s1 ×ˢ s2 := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
      have hqa : map12 a = q := (Finset.mem_filter.mp ha).2
      have hd01_eq : Int.natAbs ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) = q.2.2 :=
        (Prod.mk.inj (Prod.mk.inj hqa).2).2
      have hd23_eq : Int.natAbs ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) = q.1.2 :=
        (Prod.mk.inj (Prod.mk.inj hqa).1).2
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · simp only [s1, Finset.mem_insert, Finset.mem_singleton]
        rw [← hd01_eq]
        exact Int.natAbs_eq ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2)
      · simp only [s2, Finset.mem_insert, Finset.mem_singleton]
        rw [← hd23_eq]
        exact Int.natAbs_eq ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
    have hs1 : s1.card ≤ 2 := Finset.card_le_two
    have hs2 : s2.card ≤ 2 := Finset.card_le_two
    calc Fq.card = (Fq.image signMap).card := (Finset.card_image_of_injOn h_inj).symm
      _ ≤ (s1 ×ˢ s2).card := Finset.card_le_card h_img_sub
      _ = s1.card * s2.card := Finset.card_product s1 s2
      _ ≤ 2 * 2 := Nat.mul_le_mul hs1 hs2
      _ = 4 := by ring
  have h_Fm_nat : Fm.card ≤ 64 * ((2 * M1).divisors.card) ^ 3 * ((2 * M2).divisors.card) ^ 3 := by
    calc Fm.card
      _ = ∑ q ∈ Fm.image map12, (Fm.filter (fun a ↦ map12 a = q)).card :=
          Finset.card_eq_sum_card_image map12 Fm
      _ ≤ ∑ _q ∈ Fm.image map12, 4 := Finset.sum_le_sum h_fiber12
      _ = 4 * (Fm.image map12).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * ((Fm.image map1 ×ˢ Fm.image map2).card) :=
          Nat.mul_le_mul_left 4 (Finset.card_le_card h_sub12)
      _ = 4 * ((Fm.image map1).card * (Fm.image map2).card) := by rw [Finset.card_product]
      _ ≤ 4 * ((4 * ((2 * M1).divisors.card) ^ 3) * (4 * ((2 * M2).divisors.card) ^ 3)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul h_card1 h_card2)
      _ = 64 * ((2 * M1).divisors.card) ^ 3 * ((2 * M2).divisors.card) ^ 3 := by ring
  have h_Fm_cast : (Fm.card : ℝ) ≤
      64 * ((2 * M1).divisors.card : ℝ) ^ 3 * ((2 * M2).divisors.card : ℝ) ^ 3 := by
    exact_mod_cast h_Fm_nat
  have h_div1 : ((2 * M1).divisors.card : ℝ) ≤ C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 6) :=
    hdiv (2 * M1) (4 * n) (by omega) (by omega)
  have h_div2 : ((2 * M2).divisors.card : ℝ) ≤ C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 6) :=
    hdiv (2 * M2) (4 * n) (by omega) (by omega)
  have h_pow1 : ((2 * M1).divisors.card : ℝ) ^ 3 ≤ (C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h_div1 3
  have h_pow2 : ((2 * M2).divisors.card : ℝ) ^ 3 ≤ (C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h_div2 3
  have h_prod : ((2 * M1).divisors.card : ℝ) ^ 3 * ((2 * M2).divisors.card : ℝ) ^ 3 ≤
      (C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 * (C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 :=
    mul_le_mul h_pow1 h_pow2 (by positivity) (by positivity)
  have h_rpow : (((4 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 6 = (4 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity),
      mul_pow, ← Real.rpow_natCast ((4 : ℝ) ^ (ε / 6)) 6,
      ← Real.rpow_natCast ((n : ℝ) ^ (ε / 6)) 6,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have hexp : ε / 6 * (6 : ℕ) = ε := by push_cast; ring
    rw [hexp]
  calc (Fm.card : ℝ)
    _ ≤ 64 * ((C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 *
        (C₀ * ((4 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3) := by linarith
    _ = 64 * C₀ ^ 6 * (((4 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 6 := by ring
    _ = 64 * C₀ ^ 6 * (4 : ℝ) ^ ε * (n : ℝ) ^ ε := by rw [h_rpow]; ring

/-- Unconditional difference-of-squared-pair-products fiber bound on `S₄(n)`:
For every `ε > 0`, there exists `C > 0` such that for any `n ≥ 1` and any subset `S` of
solutions `(a₀, a₁, a₂, a₃)` to `a₀^4 + a₁^4 + a₂^4 + a₃^4 = n` with `aᵢ > 0`,
`(S.card : ℝ) ≤ C * n^ε * ((S.image f).card : ℝ)` where
`f a = ((a 0 : ℤ) * (a 1 : ℤ)) ^ 2 - ((a 2 : ℤ) * (a 3 : ℤ)) ^ 2`. -/
theorem card_four_fourth_powers_le_mul_diff_pair_prod_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∀ S : Finset (Fin 4 → Fin (n + 1)),
        (∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n) →
        let f : (Fin 4 → Fin (n + 1)) → ℤ :=
          fun a ↦ ((a 0 : ℤ) * (a 1 : ℤ)) ^ 2 - ((a 2 : ℤ) * (a 3 : ℤ)) ^ 2
        (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  have hε6 : 0 < ε / 6 := by linarith
  rcases card_divisors_le_rpow_of_le (ε / 6) hε6 with ⟨C₀, hC₀, hdiv⟩
  let C : ℝ := 64 * C₀ ^ 6 * (4 : ℝ) ^ ε
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  have h_fiber : ∀ m ∈ S.image f,
      (((S.filter (fun a ↦ f a = m)).card : ℝ) ≤ C * (n : ℝ) ^ ε) := by
    intro m _hm
    exact card_diff_pair_prod_sq_fiber_le ε C₀ hε hC₀ hdiv n hn m _
      (fun a ha ↦ hS a (Finset.mem_filter.mp ha).1)
      (fun a ha ↦ (Finset.mem_filter.mp ha).2)
  have h_sum_eq : (S.card : ℝ) =
      ∑ m ∈ S.image f, ((S.filter (fun a ↦ f a = m)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image f S
  calc (S.card : ℝ)
    _ = ∑ m ∈ S.image f, ((S.filter (fun a ↦ f a = m)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _m ∈ S.image f, (C * (n : ℝ) ^ ε) := Finset.sum_le_sum h_fiber
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- General fiber-to-global finiteness criterion:
If `f g : ℕ → ℕ` satisfy `(f n : ℝ) ≤ C₁ * n^(ε/2) * (g n : ℝ)` and `(g n : ℝ) ≤ C₂ * n^(ε/2)`
for every `ε > 0`, then `{n : ℕ | n^c < f n}` is finite for every `c > 0`. -/
theorem finite_of_forall_le_mul_rpow (f g : ℕ → ℕ)
    (hfg : ∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (f n : ℝ) ≤ C * (n : ℝ) ^ ε * (g n : ℝ))
    (hg : ∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (g n : ℝ) ≤ C * (n : ℝ) ^ ε)
    (c : ℝ) (hc : 0 < c) :
    {n : ℕ | (n : ℝ) ^ c < (f n : ℝ)}.Finite := by
  refine finite_of_forall_rpow_bound f (fun ε hε ↦ ?_) c hc
  have hε2 : 0 < ε / 2 := by linarith
  rcases hfg (ε / 2) hε2 with ⟨C₁, hC₁, h1⟩
  rcases hg (ε / 2) hε2 with ⟨C₂, hC₂, h2⟩
  refine ⟨C₁ * C₂, by positivity, fun n hn ↦ ?_⟩
  have hf_le := h1 n hn
  have hg_le := h2 n hn
  have h_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (f n : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * (g n : ℝ) := hf_le
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * (C₂ * (n : ℝ) ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left hg_le (by positivity)
    _ = C₁ * C₂ * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
    _ = C₁ * C₂ * (n : ℝ) ^ ε := by rw [h_rpow]

/-- Since Mahler's 1936 theorem (`infinite_three_cubes_gt_rpow`) settles `k = 3`,
the full conjecture `∀ k ≥ 3, ∃ c > 0, {n | n^c < r_k(n)}.Infinite` is unconditionally
equivalent to its restriction to `k ≥ 4`. -/
theorem forall_ge_three_infinite_iff_forall_ge_four :
    (∀ k ≥ 3, ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c <
        (((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
          (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)).card : ℝ)}.Infinite) ↔
    (∀ k ≥ 4, ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c <
        (((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
          (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)).card : ℝ)}.Infinite) := by
  constructor
  · intro h k hk
    exact h k (by omega)
  · intro h k hk
    rcases eq_or_ne k 3 with rfl | hk3
    · exact infinite_three_cubes_gt_rpow
    · exact h k (by omega)

end Erdos322
