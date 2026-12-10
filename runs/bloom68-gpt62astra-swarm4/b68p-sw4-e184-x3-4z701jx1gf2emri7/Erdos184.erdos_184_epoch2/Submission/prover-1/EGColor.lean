import FormalConjecturesUtil

/-!
# A simultaneous four-color splitting lemma

A finite family `F` admits a coloring with at least one eighth of each set in
each of four colors, provided `∑ S ∈ F, 4 * (31/32 : ℝ)^S.card < 1`.
The proof sums elementary product weights over all colorings. In particular it
requires neither probabilistic independence hypotheses nor graph structure.
-/

namespace EGColor

open Finset Filter

universe u

/-- Each member of `F` has at least one eighth of its vertices in each color.
The inequality is in `ℕ` and does not round the required fraction down. -/
abbrev Balanced {V : Type u} (F : Finset (Finset V)) (c : V → Fin 4) : Prop :=
  ∀ S ∈ F, ∀ i : Fin 4, S.card ≤ 8 * (S.filter fun v ↦ c v = i).card

private noncomputable def factor (i j : Fin 4) : ℝ := if j = i then 1 / 2 else 9 / 8

private noncomputable def weight {V : Type u} (S : Finset V) (i : Fin 4) (c : V → Fin 4) : ℝ :=
  ∏ v ∈ S, factor i (c v)

private lemma weight_nonneg {V : Type u} (S : Finset V) (i : Fin 4) (c : V → Fin 4) :
    0 ≤ weight S i c := by
  apply Finset.prod_nonneg
  intro v _
  unfold factor
  split <;> norm_num

private lemma one_le_weight_of_bad {V : Type u} (S : Finset V) (i : Fin 4) (c : V → Fin 4)
    (hbad : 8 * (S.filter fun v ↦ c v = i).card < S.card) : 1 ≤ weight S i c := by
  let h := (S.filter fun v ↦ c v = i).card
  let m := (S.filter fun v ↦ c v ≠ i).card
  have hsplit : h + m = S.card := S.card_filter_add_card_filter_not fun v ↦ c v = i
  have hm : 7 * h ≤ m := by change 8 * h < S.card at hbad; omega
  simp only [weight, factor, Finset.prod_ite, Finset.prod_const]
  change 1 ≤ (1 / 2 : ℝ) ^ h * (9 / 8 : ℝ) ^ m
  calc
    1 ≤ ((1 / 2 : ℝ) * (9 / 8) ^ 7) ^ h := one_le_pow₀ (by norm_num)
    _ = (1 / 2 : ℝ) ^ h * (9 / 8 : ℝ) ^ (7 * h) := by rw [mul_pow, pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hm) (by positivity)

private lemma sum_factor (i : Fin 4) : (∑ j : Fin 4, factor i j) = 31 / 8 := by
  have hf (j : Fin 4) : factor i j = (if j = i then (-5 / 8 : ℝ) else 0) + 9 / 8 := by
    by_cases h : j = i <;> norm_num [factor, h]
  simp only [hf, Finset.sum_add_distrib]
  norm_num

private lemma sum_weight {V : Type u} [Fintype V] [DecidableEq V] (S : Finset V) (i : Fin 4) :
    (∑ c : V → Fin 4, weight S i c) = (4 : ℝ) ^ Fintype.card V * (31 / 32) ^ S.card := by
  classical
  let w (v : V) (j : Fin 4) : ℝ := if v ∈ S then factor i j else 1
  have hw (c : V → Fin 4) : weight S i c = ∏ v, w v (c v) := by
    simp [weight, w]
  have hlocal (v : V) : (∑ j, w v j) = 4 * (if v ∈ S then (31 / 32 : ℝ) else 1) := by
    by_cases hv : v ∈ S <;> norm_num [w, hv, sum_factor]
  calc
    (∑ c : V → Fin 4, weight S i c) = ∑ c : V → Fin 4, ∏ v, w v (c v) := by simp only [hw]
    _ = ∏ v, ∑ j, w v j := (Fintype.prod_sum w).symm
    _ = _ := by
      simp only [hlocal, Finset.prod_mul_distrib, Fintype.prod_ite_mem, Finset.prod_const,
        Finset.card_univ]

/-- Finite splitting criterion, with an individual exponential term for each set. -/
theorem exists_coloring_of_sum_lt_one {V : Type u} [Fintype V] (F : Finset (Finset V))
    (h : (∑ S ∈ F, 4 * (31 / 32 : ℝ) ^ S.card) < 1) :
    ∃ c : V → Fin 4, Balanced F c := by
  classical
  let W (c : V → Fin 4) := ∑ S ∈ F, ∑ i : Fin 4, weight S i c
  have hsum : (∑ c, W c) = (4 : ℝ) ^ Fintype.card V * ∑ S ∈ F, 4 * (31 / 32) ^ S.card := by
    calc
      _ = ∑ S ∈ F, ∑ c : V → Fin 4, ∑ i : Fin 4, weight S i c := Finset.sum_comm
      _ = ∑ S ∈ F, ∑ i : Fin 4, ∑ c : V → Fin 4, weight S i c :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := by simp [sum_weight, Finset.mul_sum, mul_left_comm]
  have hlt : (∑ c : V → Fin 4, W c) < ∑ _c : V → Fin 4, (1 : ℝ) := by
    rw [hsum]
    calc
      _ < (4 : ℝ) ^ Fintype.card V * 1 := mul_lt_mul_of_pos_left h (by positivity)
      _ = _ := by simp
  obtain ⟨c, _, hc⟩ := Finset.exists_lt_of_sum_lt hlt
  refine ⟨c, fun S hS i ↦ ?_⟩
  by_contra! hbad
  have h₁ := one_le_weight_of_bad S i c hbad
  have h₂ : weight S i c ≤ ∑ j : Fin 4, weight S j c :=
    Finset.single_le_sum (fun j _ ↦ weight_nonneg S j c) (mem_univ i)
  have h₃ : (∑ j : Fin 4, weight S j c) ≤ W c :=
    Finset.single_le_sum (fun s _ ↦ Finset.sum_nonneg fun j _ ↦ weight_nonneg s j c) hS
  exact hc.not_ge (h₁.trans (h₂.trans h₃))

/-- A uniform version of the finite criterion using a lower bound `m` for set sizes. -/
theorem exists_coloring_of_card_bound {V : Type u} [Fintype V] (F : Finset (Finset V)) {m : ℕ}
    (hm : ∀ S ∈ F, m ≤ S.card) (h : 4 * (F.card : ℝ) * (31 / 32 : ℝ) ^ m < 1) :
    ∃ c : V → Fin 4, Balanced F c := by
  apply exists_coloring_of_sum_lt_one F
  refine lt_of_le_of_lt ?_ h
  calc
    _ ≤ ∑ _S ∈ F, 4 * (31 / 32 : ℝ) ^ m := by
      apply Finset.sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hm S hS)) (by norm_num)
    _ = _ := by simp [mul_assoc, mul_comm]

/-- For any fixed degree `d`, polynomially many sets of at least `t` vertices
can be simultaneously split, for all sufficiently large `t`. The threshold is
uniform in the underlying finite type. -/
theorem exists_threshold_polynomial (d : ℕ) :
    ∃ M : ℕ, ∀ t ≥ M, ∀ {V : Type u} [Fintype V] (F : Finset (Finset V)),
      F.card ≤ t ^ d → (∀ S ∈ F, t ≤ S.card) → ∃ c : V → Fin 4, Balanced F c := by
  have hp := tendsto_pow_const_mul_const_pow_of_lt_one d
    (by norm_num : 0 ≤ (31 / 32 : ℝ)) (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hp.eventually_lt_const (by norm_num : 0 < (1 / 4 : ℝ)))
  refine ⟨M, ?_⟩
  intro t ht V _ F hF hsize
  apply exists_coloring_of_card_bound F hsize
  have hFr : (F.card : ℝ) ≤ (t : ℝ) ^ d := by exact_mod_cast hF
  calc
    4 * (F.card : ℝ) * (31 / 32 : ℝ) ^ t ≤ 4 * (t : ℝ) ^ d * (31 / 32 : ℝ) ^ t := by gcongr
    _ < 1 := by
      rw [mul_assoc]
      exact (mul_lt_mul_of_pos_left (hM t ht) (by norm_num : (0 : ℝ) < 4)).trans_eq (by norm_num)

/-- Integer-parameter form: `n ≤ T^100`, at most `n^4` sets, each of size at
least `T^90`. Here `n` can in particular be `Fintype.card V`. -/
theorem exists_coloring_large_parameter :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ {V : Type u} [Fintype V] (F : Finset (Finset V)) (n : ℕ),
      n ≤ T ^ 100 → F.card ≤ n ^ 4 → (∀ S ∈ F, T ^ 90 ≤ S.card) →
        ∃ c : V → Fin 4, Balanced F c := by
  obtain ⟨M, hM⟩ := exists_threshold_polynomial.{u} 400
  refine ⟨M, ?_⟩
  intro T hT V _ F n hn hF hsize
  apply hM T hT F
  · calc
      F.card ≤ n ^ 4 := hF
      _ ≤ (T ^ 100) ^ 4 := Nat.pow_le_pow_left hn _
      _ = T ^ 400 := by rw [← pow_mul]
  · exact fun S hS ↦ (Nat.le_self_pow (by decide : 90 ≠ 0) _).trans (hsize S hS)

/-- A large-`n` version using only natural-number inequalities: every set of
size at least `√n` (i.e. `n ≤ S.card^2`) suffices. -/
theorem exists_coloring_large_of_squares :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {V : Type u} [Fintype V] (F : Finset (Finset V)),
      F.card ≤ n ^ 4 → (∀ S ∈ F, n ≤ S.card ^ 2) → ∃ c : V → Fin 4, Balanced F c := by
  classical
  obtain ⟨M, hM⟩ := exists_threshold_polynomial.{u} 8
  refine ⟨M ^ 2, ?_⟩
  intro n hn V _ F hF hsize
  rcases F.eq_empty_or_nonempty with h | h
  · subst F
    exact ⟨fun _ ↦ 0, by simp [Balanced]⟩
  obtain ⟨S, hS, hmin⟩ := F.exists_min_image Finset.card h
  have hsn := hsize S hS
  have hMS : M ≤ S.card := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hn.trans hsn)
  apply hM S.card hMS F _ hmin
  calc
    F.card ≤ n ^ 4 := hF
    _ ≤ (S.card ^ 2) ^ 4 := Nat.pow_le_pow_left hsn _
    _ = S.card ^ 8 := by rw [← pow_mul]

/-- For sufficiently large `n`, at most `n^4` sets of size at least `n^(4/5)`
can be split simultaneously into four colors. In particular take `n = Fintype.card V`.
No equality between `n` and the size of the ambient type is needed. -/
theorem exists_coloring_large :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {V : Type u} [Fintype V] (F : Finset (Finset V)),
      F.card ≤ n ^ 4 → (∀ S ∈ F, (n : ℝ) ^ (4 / 5 : ℝ) ≤ (S.card : ℝ)) →
        ∃ c : V → Fin 4, Balanced F c := by
  obtain ⟨N, hN⟩ := exists_coloring_large_of_squares.{u}
  refine ⟨max N 1, ?_⟩
  intro n hn V _ F hF hsize
  apply hN n ((le_max_left ..).trans hn) F hF
  intro S hS
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (le_max_right N 1).trans hn
  have hroot : Real.sqrt n ≤ (S.card : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 2 : ℝ) ≤ 4 / 5)).trans
      (hsize S hS)
  exact_mod_cast (Real.sqrt_le_iff.mp hroot).2

end EGColor
