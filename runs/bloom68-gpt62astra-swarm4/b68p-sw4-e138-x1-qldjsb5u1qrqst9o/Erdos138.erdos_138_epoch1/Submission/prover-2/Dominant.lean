import Submission.Shapes

/-!
# A dominant coloring on short rows

A fair bit is chosen per letter, not per position of a word. We bound an
exponential potential by factoring its sum over all Boolean colorings.
-/

namespace AP138

noncomputable def shortIndices {k : ℕ} {Z : Type*} (w : Fin k → Z) (L : ℕ) : Finset (Fin k) := by
  classical exact Finset.univ.filter (fun t ↦ (row w (w t)).card < L)

/-- For a row of normalized mass `x ≤ 1`, the mean exponential factor is at most one. -/
private lemma bit_exp_sum_le {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (b : Bool) :
    (∑ d : Bool, Real.exp (3 / 8 * x - if d = b then x else 0)) ≤ 2 := by
  calc
    _ = Real.exp (3 / 8 * x) + Real.exp (3 / 8 * x - x) := by cases b <;> simp [add_comm]
    _ = (Real.exp (x / 2) + Real.exp (-(x / 2))) * Real.exp (-(x / 8)) := by
      rw [add_mul, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> ring
    _ = 2 * Real.cosh (x / 2) * Real.exp (-(x / 8)) := by rw [Real.cosh_eq]; ring
    _ ≤ 2 * Real.exp ((x / 2) ^ 2 / 2) * Real.exp (-(x / 8)) := by
      gcongr
      exact Real.cosh_le_exp_half_sq _
    _ ≤ 2 := by
      rw [mul_assoc, ← Real.exp_add]
      have h : (x / 2) ^ 2 / 2 + -(x / 8) ≤ 0 := by
        nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]
      linarith [Real.exp_le_one_iff.mpr h]

section WeightedBits

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- A word with row masses `a` is penalized when the mass assigned to `b` is small. -/
private noncomputable def potential (a : Z → ℝ) (b : Bool) (c : Z → Bool) : ℝ :=
  Real.exp (3 / 8 * ∑ z, a z - ∑ z ∈ Finset.univ.filter (fun z ↦ c z = b), a z)

/-- Independence of the letters: the sum of the product is the product of the single-bit sums. -/
private lemma sum_potential_le (a : Z → ℝ) (ha : ∀ z, a z ∈ Set.Icc 0 1) (b : Bool) :
    ∑ c : Z → Bool, potential a b c ≤ (Fintype.card (Z → Bool) : ℝ) := by
  classical
  let f (z : Z) (d : Bool) := Real.exp (3 / 8 * a z - if d = b then a z else 0)
  have hf (c : Z → Bool) : potential a b c = ∏ z, f z (c z) := by
    rw [potential, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib, Real.exp_sum]
  calc
    _ = ∑ c : Z → Bool, ∏ z, f z (c z) := Finset.sum_congr rfl fun c _ ↦ hf c
    _ = ∏ z, ∑ d, f z d := (Fintype.prod_sum f).symm
    _ ≤ ∏ _z : Z, (2 : ℝ) := Finset.prod_le_prod
      (fun z _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
      (fun z _ ↦ bit_exp_sum_le (ha z).1 (ha z).2 b)
    _ = _ := by simp

/-- The total potential has mean at most `2 * F.card` (one term per word and color).
Choose a coloring with at most that total, so every nonnegative summand obeys the same bound. -/
private lemma exists_small_potential {I : Type*} (F : Finset I) (a : I → Z → ℝ)
    (ha : ∀ i ∈ F, ∀ z, a i z ∈ Set.Icc 0 1) :
    ∃ c : Z → Bool, ∀ i ∈ F, ∀ b : Bool, potential (a i) b c ≤ 2 * (F.card : ℝ) := by
  classical
  have hsum : (∑ c : Z → Bool, ∑ i ∈ F, ∑ b : Bool, potential (a i) b c) ≤
      ∑ _c : Z → Bool, 2 * (F.card : ℝ) := calc
    _ = ∑ i ∈ F, ∑ c : Z → Bool, ∑ b : Bool, potential (a i) b c := Finset.sum_comm
    _ = ∑ i ∈ F, ∑ b : Bool, ∑ c : Z → Bool, potential (a i) b c :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ ∑ _i ∈ F, ∑ _b : Bool, (Fintype.card (Z → Bool) : ℝ) :=
      Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun b _ ↦ sum_potential_le _ (ha i hi) b
    _ = _ := by simp [nsmul_eq_mul]; ring
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨c, fun i hi b ↦ le_trans ?_ hc⟩
  calc
    _ ≤ ∑ d : Bool, potential (a i) d c :=
      Finset.single_le_sum (fun d _ ↦ Real.exp_nonneg _) (Finset.mem_univ b)
    _ ≤ _ := Finset.single_le_sum (f := fun j ↦ ∑ d : Bool, potential (a j) d c)
      (fun j _ ↦ Finset.sum_nonneg fun d _ ↦ Real.exp_nonneg _) hi

end WeightedBits

section ShortRows

variable {k : ℕ} {Z : Type*} [DecidableEq Z]

/-- Normalized mass of the short positions carrying a particular letter. -/
private noncomputable def shortMass (w : Fin k → Z) (L : ℕ) (z : Z) : ℝ :=
  (((shortIndices w L).filter (fun t ↦ w t = z)).card : ℝ) / L

private lemma shortMass_mem (w : Fin k → Z) {L : ℕ} (hL : 0 < L) (z : Z) :
    shortMass w L z ∈ Set.Icc 0 1 := by
  classical
  have hcard : ((shortIndices w L).filter (fun t ↦ w t = z)).card ≤ L := by
    by_cases hz : (row w z).card < L
    · refine le_trans (Finset.card_le_card ?_) hz.le
      intro t ht
      exact mem_row.mpr (Finset.mem_filter.mp ht).2
    · have hempty : (shortIndices w L).filter (fun t ↦ w t = z) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro t ht he
        exact hz (by simpa [shortIndices, he] using ht)
      simp [hempty]
  constructor
  · unfold shortMass; positivity
  · apply (div_le_one (by exact_mod_cast hL : 0 < (L : ℝ))).2
    exact_mod_cast hcard

private lemma sum_shortMass (w : Fin k → Z) (L : ℕ) (s : Finset Z) :
    ∑ z ∈ s, shortMass w L z = (((shortIndices w L).filter (fun t ↦ w t ∈ s)).card : ℝ) / L := by
  simp only [shortMass, ← Finset.sum_div, ← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]

end ShortRows

/-- There is a single coloring giving each bit at least `k/8` short positions in every
word in `F` with at least `k/2` short positions. -/
theorem exists_dominant {Z : Type*} [Fintype Z] [DecidableEq Z] (k L : ℕ) (hk : 0 < k) (hL : 0 < L)
    (F : Finset (Fin k → Z)) (hsmall : 2 * (F.card : ℝ) * Real.exp (-(k : ℝ) / (64 * (L : ℝ))) < 1) :
    ∃ c : Z → Bool, ∀ w ∈ F, k ≤ 2 * (shortIndices w L).card → ∀ b : Bool,
      k ≤ 8 * ((shortIndices w L).filter (fun t ↦ c (w t) = b)).card := by
  classical
  obtain ⟨c, hc⟩ := exists_small_potential F (fun w ↦ shortMass w L) (fun w _ ↦ shortMass_mem w hL)
  refine ⟨c, ?_⟩
  intro w hw hW b
  have hthreshold : 2 * (F.card : ℝ) < Real.exp ((k : ℝ) / (64 * (L : ℝ))) := by
    rwa [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), one_mul] at hsmall
  have h := (hc w hw b).trans_lt hthreshold
  simp [potential, sum_shortMass] at h
  have hW' : (k : ℝ) ≤ 2 * ((shortIndices w L).card : ℝ) := by exact_mod_cast hW
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hcount : (k : ℝ) ≤ 8 * (((shortIndices w L).filter (fun t ↦ c (w t) = b)).card : ℝ) := by
    field_simp at h
    linarith
  exact_mod_cast hcount

end AP138
