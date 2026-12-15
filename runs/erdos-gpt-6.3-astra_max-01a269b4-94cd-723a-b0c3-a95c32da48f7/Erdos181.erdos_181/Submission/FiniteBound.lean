import Submission.Choice

/-!
# Finite dimensional bound by dependent random choice

We count row sets obtained by taking common neighbours of ordered samples of
columns. This gives a bound uniform over colourings, but with dimension-dependent
coefficient, useful e.g. to discharge a bounded range of dimensions.
-/

namespace Erdos181
open Finset

variable {M n : ℕ}

open Classical in
/-- The set of rows common to a tuple of columns. -/
noncomputable def commonRows {X Y : Type*} [Fintype X]
    (R : X → Y → Prop) {d : ℕ} (y : Fin d → Y) : Finset X :=
  {x | ∀ j, R x (y j)}

lemma commonRows_sum (R : Fin (2*M) → Fin (2*M) → Prop)
    (h : Favored R) (d : ℕ) :
    M * M ^ d ≤ ∑ y : Fin d → Fin (2*M), #(commonRows R y) := by
  classical
  let rows (x : Fin (2*M)) : Finset (Fin (2*M)) := {y | R x y}
  let s : Finset (Fin (2*M)) := {x | M ≤ #(rows x)}
  have hs : M ≤ #s := h
  calc
    M * M ^ d ≤ #s * M ^ d := Nat.mul_le_mul_right _ hs
    _ = ∑ _ ∈ s, M ^ d := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ s, #(rows x) ^ d := by
      apply sum_le_sum
      intro x hx
      exact Nat.pow_le_pow_left (mem_filter.mp hx).2 _
    _ ≤ ∑ x, #(rows x) ^ d := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by
      simp only [commonRows, card_filter]
      rw [sum_comm (s := (univ : Finset (Fin d → Fin (2*M))))]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← card_filter]
      have he : (univ.filter fun y : Fin d → Fin (2*M) ↦ ∀ j, R x (y j)) =
          Fintype.piFinset (fun _ ↦ rows x) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, rows]
      rw [he]
      simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

lemma badTuples_sum (R : Fin (2*M) → Fin (2*M) → Prop) (n d : ℕ) :
    (∑ y : Fin d → Fin (2*M), #(badTuples R n (commonRows R y))) ≤
      (2*M) ^ n * (2 ^ n) ^ d := by
  classical
  simp only [badTuples, card_filter]
  rw [sum_comm]
  have hn : (2*M) ^ n * (2 ^ n) ^ d = ∑ _ : Fin n → Fin (2*M), (2 ^ n) ^ d := by simp
  rw [hn]
  refine sum_le_sum (fun x _ ↦ ?_)
  by_cases h : #(cn R x) < 2 ^ n
  · calc
      _ ≤ #(Fintype.piFinset (fun _ : Fin d ↦ cn R x)) := by
        let b := Fintype.piFinset (fun _ : Fin d ↦ cn R x)
        rw [show #b = ∑ y, if y ∈ b then (1:ℕ) else 0 by
          rw [← card_filter, filter_mem_eq_inter, univ_inter]]
        apply sum_le_sum
        intro y _
        split_ifs with h₁ h₂
        · exact le_rfl
        · exact False.elim (h₂ (Fintype.mem_piFinset.mpr fun j ↦
            mem_filter.mpr ⟨mem_univ _, fun i ↦ (mem_filter.mp (h₁.1 i)).2 j⟩))
        all_goals exact Nat.zero_le _
      _ = #(cn R x) ^ d := by simp
      _ ≤ _ := Nat.pow_le_pow_left h.le _
  · simp [h]

/-- First-moment version of the dependent choice criterion. The parameters
`a` and `k` are thresholds on the number of available rows. -/
theorem double_drc (R : Fin (2*M) → Fin (2*M) → Prop) (h : Favored R)
    (a k d : ℕ) (ha : 2 ^ n ≤ a) (hk : k + n ≤ a + 1)
    (hnum : (2*M) ^ d * (a * k ^ n) + 2*M * 2 ^ n * ((2*M) ^ n * (2 ^ n) ^ d)
      < M * M ^ d * k ^ n) : HasDouble n R := by
  classical
  by_contra hnot
  have aux (s : Finset (Fin (2*M))) :
      #s * k ^ n ≤ a * k ^ n + 2*M * 2 ^ n * #(badTuples R n s) := by
    rcases le_total (#s) a with hs | hs
    · exact le_add_right (Nat.mul_le_mul_right _ hs)
    have hh : (#s).descFactorial n ≤ 2 ^ n * #(badTuples R n s) :=
      le_of_not_gt fun hb ↦ hnot (double_of_few_bad R s (ha.trans hs) hb)
    have ht := (Nat.pow_le_pow_left (show k ≤ #s + 1 - n by omega) n).trans
      ((Nat.pow_sub_le_descFactorial _ _).trans hh)
    have hl : #s ≤ 2*M := by simpa using card_le_univ s
    refine le_add_left ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul hl ht
  apply hnum.not_ge
  calc
    _ ≤ (∑ y : Fin d → Fin (2*M), #(commonRows R y)) * k ^ n :=
      Nat.mul_le_mul_right _ (commonRows_sum R h d)
    _ = ∑ y : Fin d → Fin (2*M), #(commonRows R y) * k ^ n := Finset.sum_mul _ _ _
    _ ≤ ∑ y : Fin d → Fin (2*M),
        (a * k ^ n + 2*M * 2 ^ n * #(badTuples R n (commonRows R y))) :=
      sum_le_sum fun y _ ↦ aux _
    _ ≤ _ := by
      rw [sum_add_distrib, ← Finset.mul_sum _ _ (2*M*2^n), sum_const, card_univ, Fintype.card_pi_const,
        Fintype.card_fin, smul_eq_mul]
      exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (badTuples_sum R n d))

private lemma drc_numeric (n : ℕ) (hn : 0 < n) (L M : ℕ) (hl : L = 2^n)
    (hm : M = 256 * L ^ 2) :
    (2*M) ^ n * (128*L * (64*L) ^ n) + 2*M * 2 ^ n * ((2*M) ^ n * (2 ^ n) ^ n)
      < M * M ^ n * (64*L) ^ n := by
  have hL : 2 ≤ L := by rw [hl]; exact Nat.pow_le_pow_right (by decide : 2 > 0) (show 1 ≤ n from hn)
  have h64 : 64 ^ n = L ^ 6 := by
    rw [hl, pow_right_comm 2 n 6]
    rfl
  have hmpos : 0 < M := by rw [hm]; positivity
  have he : 4 * L ^ 2 < L ^ 6 := by
    have h4 : 4 < L ^ 4 := lt_of_lt_of_le (by decide : 4 < (2:ℕ)^4) (Nat.pow_le_pow_left hL 4)
    rw [show (6 : ℕ) = 4 + 2 by decide, pow_add]
    exact Nat.mul_lt_mul_of_pos_right h4 (by positivity)
  rw [mul_pow, mul_pow, h64, ← hl]
  have hal : 2 * M * L ^ 2 < (128 * L ^ 2) * L ^ 6 := by
    rw [hm]
    calc
      _ = 128 * L^2 * (4 * L^2) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left he (by positivity)
  calc
    _ = (128*L^2 * L^6 + 2*M*L^2) * (M^n * L^n) := by ring
    _ < (128*L^2 * L^6 + 128*L^2 * L^6) * (M^n * L^n) := by gcongr
    _ = _ := by rw [hm]; ring

open SimpleGraph in
lemma ramsey_witness (n : ℕ) :
    ∀ G : SimpleGraph (Fin (1024 * 4 ^ n)),
      (hypercube n).IsContained G ∨ (hypercube n).IsContained Gᶜ := by
  let L := 2 ^ n
  have hL : n < L := Nat.lt_two_pow_self
  rw [show 1024 * 4 ^ n = 4 * (256 * L ^ 2) by
    unfold L
    rw [pow_right_comm (2 : ℕ) n 2]
    ring]
  refine property_of_bipartite fun R h ↦ ?_
  by_cases hn : 0 < n
  · exact double_drc R h (128 * L) (64 * L) n (by unfold L; omega)
      (by omega) (drc_numeric n hn L _ rfl rfl)
  · have hc : Fintype.card (Vertex n) ≤ Fintype.card (Fin (2 * (256 * L ^ 2))) := by
      rw [card_vertex, Fintype.card_fin]
      simp only [L, show n = 0 by omega, pow_zero]
      decide
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    exact ⟨f, f, fun _ i ↦ False.elim (by have := i.isLt; omega)⟩

open SimpleGraph in
/-- A uniform non-asymptotic bound for discarding small dimensions. -/
theorem ramsey_finite_bound (n : ℕ) :
    diagonalGraphRamsey (hypercube n) ≤ 1024 * 4 ^ n := by
  exact Nat.sInf_le (ramsey_witness n)

open SimpleGraph in
/-- It suffices to bound the double-cover embedding threshold for sufficiently large `n`.
The double-cover condition can be replaced by a single copy using `HasDouble.copy`. -/
theorem linear_of_eventually_bipartite (a n₀ : ℕ)
    (h : ∀ n ≥ n₀, ∀ R : Fin (2 * (a * 2 ^ n)) → Fin (2 * (a * 2 ^ n)) → Prop,
        Favored R → HasDouble n R) :
    ∃ C > (0 : ℝ), ∀ n : ℕ,
      (diagonalGraphRamsey (hypercube n) : ℝ) ≤ C * 2 ^ n := by
  let C : ℕ := 4*a + 1024 * 2 ^ n₀
  refine ⟨C, by unfold C; positivity, fun n ↦ ?_⟩
  suffices diagonalGraphRamsey (hypercube n) ≤ C * 2 ^ n by exact_mod_cast this
  rcases le_total n₀ n with hn | hn
  · refine le_trans (ramsey_of_bipartite (h n hn)) ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · refine le_trans (ramsey_finite_bound n) ?_
    calc
      1024 * 4 ^ n = 1024 * 2 ^ n * 2 ^ n := by rw [mul_assoc, ← mul_pow]; rfl
      _ ≤ C * 2 ^ n := Nat.mul_le_mul_right _ <| le_add_left <|
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn)

end Erdos181
