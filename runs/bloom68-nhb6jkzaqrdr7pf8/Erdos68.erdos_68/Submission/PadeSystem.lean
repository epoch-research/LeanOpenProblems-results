import FormalConjecturesUtil
import Submission.SeriesDecomp

/-!
# Synchronized Binomial-Power Padé Linear System and Universal Sum Identity
-/

namespace Erdos68

/-- Minimum `t` index in Block `r`: `0` for `r = 1`, `1` for `r ≥ 2`. -/
def tMin (r : ℕ) : ℕ :=
  if r = 1 then 0 else 1

/-- Maximum `t` index in Block `r`: `4R` for `r = 1`, `3` for `r = R`, `⌊2R/r⌋` for `2 ≤ r < R`. -/
def tMax (R r : ℕ) : ℕ :=
  if r = 1 then 4 * R else if r = R then 3 else (2 * R) / r

/-- The finite set of variables `(r, m, t)` belonging to Block `r`. -/
def blockVars (R r : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range r).biUnion (fun m ↦
    (Finset.Icc (tMin r) (tMax R r)).image (fun t ↦ (r, m, t)))

/-- The full finite set of variables `(r, m, t)` for parameter `R`. -/
def varsFinset (R : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 R).biUnion (blockVars R)

/-- Maximum `s₀ = t + k + 1` index in rows `1 .. 4R` for `(r, m)`. -/
def sMax (R r m : ℕ) : ℕ :=
  if r = 1 then 4 * R else (4 * R + 1 - m) / r

/-- Cutoff index `K(R, v) = sMax(R, r, m) - t` for splitting `f_r(1)` at variable `v = (r, m, t)`. -/
def cutoffK (R : ℕ) (v : ℕ × ℕ × ℕ) : ℕ :=
  sMax R v.1 v.2.1 - v.2.2

/-- Row index `j` corresponding to `(r, m, s₀)`. -/
def rowOf (r m s₀ : ℕ) : ℕ :=
  if r = 1 then s₀ else m + r * s₀ - 1

/-- Row index `j(v, k)` for variable `v = (r, m, t)` and series term index `k`. -/
def rowIdx (v : ℕ × ℕ × ℕ) (k : ℕ) : ℕ :=
  rowOf v.1 v.2.1 (v.2.2 + k + 1)

/-- The `k`-th series term `1 / ((t!)^r * ((k + 6)!)^r)` for variable `v = (r, m, t)`. -/
noncomputable def padeTerm (v : ℕ × ℕ × ℕ) (k : ℕ) : ℝ :=
  1 / (((v.2.2.factorial : ℝ) ^ v.1) * (((k + 6).factorial : ℝ) ^ v.1))

/-- Finite head sum of `padeTerm v k` for `k < cutoffK R v`. -/
noncomputable def varHead (R : ℕ) (v : ℕ × ℕ × ℕ) : ℝ :=
  ∑ k ∈ Finset.range (cutoffK R v), padeTerm v k

/-- Infinite tail sum of `padeTerm v (k + cutoffK R v)` for `k ≥ 0`. -/
noncomputable def varTail (R : ℕ) (v : ℕ × ℕ × ℕ) : ℝ :=
  ∑' k : ℕ, padeTerm v (k + cutoffK R v)

/-- Evaluation `A_r(1)(b) = ∑_{v ∈ blockVars R r} b(v) / (t!)^r` of the `r`-th polynomial at `1`. -/
noncomputable def A_val (R r : ℕ) (b : ℕ × ℕ × ℕ → ℝ) : ℝ :=
  ∑ v ∈ blockVars R r, b v / ((v.2.2.factorial : ℝ) ^ v.1)

/-- Coefficient of variable `v` in Padé row `j`. -/
noncomputable def rowCoeff (R j : ℕ) (v : ℕ × ℕ × ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (cutoffK R v)).filter (fun k ↦ rowIdx v k = j), padeTerm v k

/-- Total value of Padé row `j` on vector `b`. -/
noncomputable def rowSum (R j : ℕ) (b : ℕ × ℕ × ℕ → ℝ) : ℝ :=
  ∑ v ∈ varsFinset R, b v * rowCoeff R j v

/-- Predicate that `b` lies in the kernel of the synchronized Padé linear system `M_R`. -/
structure IsPadeSol (R : ℕ) (b : ℕ × ℕ × ℕ → ℝ) : Prop where
  sync : ∀ r ∈ Finset.Icc 2 R, A_val R r b = A_val R 1 b
  vanish : ∀ j ∈ Finset.Icc 2 (4 * R), rowSum R j b = 0

lemma mem_blockVars {R r : ℕ} {v : ℕ × ℕ × ℕ} :
    v ∈ blockVars R r ↔ v.1 = r ∧ v.2.1 < r ∧ tMin r ≤ v.2.2 ∧ v.2.2 ≤ tMax R r := by
  rcases v with ⟨r', m, t⟩
  simp only [blockVars, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc,
    Prod.mk.injEq]
  constructor
  · rintro ⟨m', hm', t', ⟨ht1, ht2⟩, rfl, rfl, rfl⟩
    exact ⟨rfl, hm', ht1, ht2⟩
  · rintro ⟨rfl, hm, ht1, ht2⟩
    exact ⟨m, hm, t, ⟨ht1, ht2⟩, rfl, rfl, rfl⟩

lemma mem_varsFinset {R : ℕ} {v : ℕ × ℕ × ℕ} :
    v ∈ varsFinset R ↔
      1 ≤ v.1 ∧ v.1 ≤ R ∧ v.2.1 < v.1 ∧ tMin v.1 ≤ v.2.2 ∧ v.2.2 ≤ tMax R v.1 := by
  simp only [varsFinset, Finset.mem_biUnion, Finset.mem_Icc, mem_blockVars]
  constructor
  · rintro ⟨r, ⟨hr1, hr2⟩, rfl, hm, ht1, ht2⟩
    exact ⟨hr1, hr2, hm, ht1, ht2⟩
  · rintro ⟨hr1, hr2, hm, ht1, ht2⟩
    exact ⟨v.1, ⟨hr1, hr2⟩, rfl, hm, ht1, ht2⟩

lemma disjoint_blockVars (R : ℕ) :
    (↑(Finset.Icc 1 R) : Set ℕ).PairwiseDisjoint (blockVars R) := by
  intro r₁ _ r₂ _ hne
  change Disjoint (blockVars R r₁) (blockVars R r₂)
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_blockVars] at hv1 hv2
  exact hne (hv1.1.symm.trans hv2.1)

lemma rowIdx_mem_Icc {R : ℕ} {v : ℕ × ℕ × ℕ} (hv : v ∈ varsFinset R)
    {k : ℕ} (hk : k ∈ Finset.range (cutoffK R v)) :
    rowIdx v k ∈ Finset.Icc 1 (4 * R) := by
  rw [mem_varsFinset] at hv
  rcases v with ⟨r, m, t⟩
  rcases hv with ⟨hr1, hr2, hm, ht1, _⟩
  rw [Finset.mem_range, cutoffK] at hk
  dsimp at hk hm ht1 hr1 hr2
  rw [Finset.mem_Icc, rowIdx, rowOf]
  dsimp
  split_ifs with hr
  · subst hr
    simp only [sMax, ↓reduceIte] at hk
    omega
  · simp only [sMax, if_neg hr] at hk
    simp only [tMin, if_neg hr] at ht1
    have hs0_le : t + k + 1 ≤ (4 * R + 1 - m) / r := by omega
    have h_mul : r * (t + k + 1) ≤ 4 * R + 1 - m := by
      calc r * (t + k + 1) ≤ r * ((4 * R + 1 - m) / r) := Nat.mul_le_mul_left r hs0_le
        _ ≤ 4 * R + 1 - m := Nat.mul_div_le (4 * R + 1 - m) r
    have h_ge : 2 * 2 ≤ r * (t + k + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega

lemma rowIdx_eq_one_iff {R : ℕ} {v : ℕ × ℕ × ℕ} (hv : v ∈ varsFinset R)
    {k : ℕ} (hk : k ∈ Finset.range (cutoffK R v)) :
    rowIdx v k = 1 ↔ v = (1, 0, 0) ∧ k = 0 := by
  rw [mem_varsFinset] at hv
  rcases v with ⟨r, m, t⟩
  rcases hv with ⟨hr1, hr2, hm, ht1, _⟩
  rw [Finset.mem_range, cutoffK] at hk
  dsimp at hk hm ht1 hr1 hr2
  rw [rowIdx, rowOf]
  dsimp
  split_ifs with hr
  · subst hr
    constructor
    · intro h
      have ht0 : t = 0 := by omega
      have hk0 : k = 0 := by omega
      have hm0 : m = 0 := by omega
      subst ht0 hk0 hm0
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, rfl⟩
      injection h1 with _ h2
      injection h2 with hm0 ht0
      omega
  · simp only [tMin, if_neg hr] at ht1
    have h_ge : 2 * 2 ≤ r * (t + k + 1) := Nat.mul_le_mul (by omega) (by omega)
    constructor
    · intro h
      omega
    · rintro ⟨h1, _⟩
      injection h1 with hr' _
      exact False.elim (hr hr')

lemma summable_padeTerm (v : ℕ × ℕ × ℕ) (hr : 1 ≤ v.1) :
    Summable (padeTerm v) := by
  have h_eq : padeTerm v = fun k : ℕ ↦
      (1 / ((v.2.2.factorial : ℝ) ^ v.1)) * (1 / (((k + 6).factorial : ℝ) ^ v.1)) := by
    ext k
    unfold padeTerm
    ring
  rw [h_eq]
  exact (summable_f_val_term v.1 hr).mul_left _

lemma varHead_add_varTail (R : ℕ) (v : ℕ × ℕ × ℕ) (hr : 1 ≤ v.1) :
    varHead R v + varTail R v = (1 / ((v.2.2.factorial : ℝ) ^ v.1)) * f_val v.1 := by
  unfold varHead varTail f_val
  rw [(summable_padeTerm v hr).sum_add_tsum_nat_add (cutoffK R v)]
  have h_eq : padeTerm v = fun k : ℕ ↦
      (1 / ((v.2.2.factorial : ℝ) ^ v.1)) * (1 / (((k + 6).factorial : ℝ) ^ v.1)) := by
    ext k
    unfold padeTerm
    ring
  rw [h_eq, tsum_mul_left]

lemma sum_A_val_mul_f_val (R : ℕ) (b : ℕ × ℕ × ℕ → ℝ) :
    (∑ r ∈ Finset.Icc 1 R, A_val R r b * f_val r) =
      (∑ v ∈ varsFinset R, b v * varHead R v) + (∑ v ∈ varsFinset R, b v * varTail R v) := by
  rw [← Finset.sum_add_distrib]
  unfold varsFinset
  rw [Finset.sum_biUnion (disjoint_blockVars R)]
  refine Finset.sum_congr rfl (fun r hr ↦ ?_)
  rw [Finset.mem_Icc] at hr
  unfold A_val
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun v hv ↦ ?_)
  rw [mem_blockVars] at hv
  have hr_eq : v.1 = r := hv.1
  rw [← hr_eq, ← mul_add, varHead_add_varTail R v (by omega)]
  ring

lemma sum_rowCoeff_eq_varHead (R : ℕ) {v : ℕ × ℕ × ℕ} (hv : v ∈ varsFinset R) :
    (∑ j ∈ Finset.Icc 1 (4 * R), rowCoeff R j v) = varHead R v := by
  unfold rowCoeff varHead
  exact Finset.sum_fiberwise_of_maps_to (fun k hk ↦ rowIdx_mem_Icc hv hk) (padeTerm v)

lemma sum_rowSum_eq_sum_varHead (R : ℕ) (b : ℕ × ℕ × ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 (4 * R), rowSum R j b) = ∑ v ∈ varsFinset R, b v * varHead R v := by
  unfold rowSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v hv ↦ ?_)
  rw [← Finset.mul_sum, sum_rowCoeff_eq_varHead R hv]

lemma rowCoeff_one_eq {R : ℕ} (hR : 1 ≤ R) {v : ℕ × ℕ × ℕ} (hv : v ∈ varsFinset R) :
    rowCoeff R 1 v = if v = (1, 0, 0) then (1 / 720 : ℝ) else 0 := by
  unfold rowCoeff
  split_ifs with hv0
  · subst hv0
    have h_filt : (Finset.range (cutoffK R (1, 0, 0))).filter (fun k ↦ rowIdx (1, 0, 0) k = 1) =
        {0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, h1⟩
        exact ((rowIdx_eq_one_iff hv hk).mp h1).2
      · rintro rfl
        have hk : 0 ∈ Finset.range (cutoffK R (1, 0, 0)) := by
          simp [cutoffK, sMax]
          omega
        exact ⟨hk, (rowIdx_eq_one_iff hv hk).mpr ⟨rfl, rfl⟩⟩
    rw [h_filt, Finset.sum_singleton]
    unfold padeTerm
    have h6 : (6).factorial = 720 := by decide
    simp [h6]
  · refine Finset.sum_eq_zero (fun k hk ↦ ?_)
    rw [Finset.mem_filter] at hk
    have h_eq := (rowIdx_eq_one_iff hv hk.1).mp hk.2
    exact False.elim (hv0 h_eq.1)

lemma rowSum_one_eq {R : ℕ} (hR : 1 ≤ R) (b : ℕ × ℕ × ℕ → ℝ) :
    rowSum R 1 b = b (1, 0, 0) / 720 := by
  unfold rowSum
  have hv0 : (1, 0, 0) ∈ varsFinset R := by
    rw [mem_varsFinset]
    simp [tMin, tMax, hR]
  have h_congr : ∑ v ∈ varsFinset R, b v * rowCoeff R 1 v =
      ∑ v ∈ varsFinset R, if v = (1, 0, 0) then b (1, 0, 0) * (1 / 720 : ℝ) else 0 := by
    refine Finset.sum_congr rfl (fun v hv ↦ ?_)
    rw [rowCoeff_one_eq hR hv]
    split_ifs with h
    · subst h; ring
    · ring
  rw [h_congr, Finset.sum_ite_eq' (varsFinset R) (1, 0, 0), if_pos hv0]
  ring

/-- Universal Sum Identity on `S_le R`: for any `b ∈ ker(M_R)`,
`A_val R 1 b * S_le R - b (1, 0, 0) / 720 = ∑_{v ∈ varsFinset R} b v * varTail R v`. -/
theorem universal_sum_identity_S_le {R : ℕ} (hR : 1 ≤ R) {b : ℕ × ℕ × ℕ → ℝ}
    (hb : IsPadeSol R b) :
    A_val R 1 b * S_le R - b (1, 0, 0) / 720 = ∑ v ∈ varsFinset R, b v * varTail R v := by
  have h_sync : A_val R 1 b * S_le R = ∑ r ∈ Finset.Icc 1 R, A_val R r b * f_val r := by
    unfold S_le
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr ↦ ?_)
    rw [Finset.mem_Icc] at hr
    rcases eq_or_lt_of_le hr.1 with rfl | h_gt
    · rfl
    · rw [hb.sync r (Finset.mem_Icc.mpr ⟨by omega, hr.2⟩)]
  have h_head : (∑ v ∈ varsFinset R, b v * varHead R v) = b (1, 0, 0) / 720 := by
    rw [← sum_rowSum_eq_sum_varHead R b]
    have h_split : Finset.Icc 1 (4 * R) = insert 1 (Finset.Icc 2 (4 * R)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h_split, Finset.sum_insert (by simp), rowSum_one_eq hR b]
    have h_van : ∑ j ∈ Finset.Icc 2 (4 * R), rowSum R j b = 0 :=
      Finset.sum_eq_zero (fun j hj ↦ hb.vanish j hj)
    linarith
  linarith [sum_A_val_mul_f_val R b]

/-- Universal Sum Identity on `S_tail`: for any `b ∈ ker(M_R)`,
`A_val R 1 b * S_tail - b (1, 0, 0) / 720 = A_val R 1 b * tail_gt R + ∑_{v ∈ varsFinset R} b v * varTail R v`. -/
theorem universal_sum_identity_S_tail {R : ℕ} (hR : 1 ≤ R) {b : ℕ × ℕ × ℕ → ℝ}
    (hb : IsPadeSol R b) :
    A_val R 1 b * S_tail - b (1, 0, 0) / 720 =
      A_val R 1 b * tail_gt R + ∑ v ∈ varsFinset R, b v * varTail R v := by
  rw [S_tail_eq_S_le_add_tail_gt R]
  linarith [universal_sum_identity_S_le hR hb]

/-- Exact integer multiplier `Q_int R b = 45 * 2^(R - 1) * A_val R (R - 1) b` for an integer vector `b`. -/
def Q_int (R : ℕ) (b : ℕ × ℕ × ℕ → ℤ) : ℤ :=
  45 * ∑ v ∈ blockVars R (R - 1), b v * ((2 / v.2.2.factorial : ℕ) : ℤ) ^ (R - 1)

/-- Exact integer constant `P_int R b = (45 * 2^(R - 1) / 720) * b (1, 0, 0)` for `R ≥ 5`. -/
def P_int (R : ℕ) (b : ℕ × ℕ × ℕ → ℤ) : ℤ :=
  (2 : ℤ) ^ (R - 5) * b (1, 0, 0)

lemma tMax_sub_one_eq_two {R : ℕ} (hR : 4 ≤ R) :
    tMax R (R - 1) = 2 := by
  have h1 : R - 1 ≠ 1 := by omega
  have h2 : R - 1 ≠ R := by omega
  unfold tMax
  rw [if_neg h1, if_neg h2]
  have h_lt : (2 * R) / (R - 1) < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have h_ge : 2 ≤ (2 * R) / (R - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  omega

lemma Q_int_cast_eq {R : ℕ} (hR : 4 ≤ R) (b : ℕ × ℕ × ℕ → ℤ) :
    (Q_int R b : ℝ) = (45 * (2 : ℝ) ^ (R - 1)) * A_val R (R - 1) (fun v ↦ (b v : ℝ)) := by
  unfold Q_int A_val
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_pow, Int.cast_natCast]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v hv ↦ ?_)
  rw [mem_blockVars] at hv
  rcases hv with ⟨hr_eq, _, ht1, ht2⟩
  have hR1 : R - 1 ≠ 1 := by omega
  rw [tMin, if_neg hR1] at ht1
  rw [tMax_sub_one_eq_two hR] at ht2
  have h_fact_mul : v.2.2.factorial * (2 / v.2.2.factorial) = 2 := by
    have ht_cases : v.2.2 = 1 ∨ v.2.2 = 2 := by omega
    rcases ht_cases with h | h <;> rw [h] <;> decide
  have h_fact_real : (v.2.2.factorial : ℝ) * ((2 / v.2.2.factorial : ℕ) : ℝ) = 2 := by
    exact_mod_cast h_fact_mul
  have h_pow : ((v.2.2.factorial : ℝ) ^ (R - 1)) * (((2 / v.2.2.factorial : ℕ) : ℝ) ^ (R - 1)) =
      (2 : ℝ) ^ (R - 1) := by
    rw [← mul_pow, h_fact_real]
  have h_nz : (v.2.2.factorial : ℝ) ^ (R - 1) ≠ 0 := by positivity
  rw [hr_eq, ← h_pow]
  field_simp [h_nz]

lemma P_int_cast_eq {R : ℕ} (hR : 5 ≤ R) (b : ℕ × ℕ × ℕ → ℤ) :
    (P_int R b : ℝ) = (45 * (2 : ℝ) ^ (R - 1)) * ((b (1, 0, 0) : ℝ) / 720) := by
  unfold P_int
  push_cast
  have h_pow : (2 : ℝ) ^ (R - 1) = (2 : ℝ) ^ 4 * (2 : ℝ) ^ (R - 5) := by
    rw [← pow_add, show 4 + (R - 5) = R - 1 by omega]
  rw [h_pow]
  ring

/-- Scaled Integer Universal Sum Identity on `S_tail` for `R ≥ 5` and `b : ℕ × ℕ × ℕ → ℤ`:
`(Q_int R b) * S_tail - P_int R b = (45 * 2^(R - 1)) * (A_val R 1 b * tail_gt R + ∑_v b v * varTail R v)`. -/
theorem integer_universal_sum_identity {R : ℕ} (hR : 5 ≤ R) {b : ℕ × ℕ × ℕ → ℤ}
    (hb : IsPadeSol R (fun v ↦ (b v : ℝ))) :
    (Q_int R b : ℝ) * S_tail - (P_int R b : ℝ) =
      (45 * (2 : ℝ) ^ (R - 1)) *
        (A_val R 1 (fun v ↦ (b v : ℝ)) * tail_gt R +
          ∑ v ∈ varsFinset R, (b v : ℝ) * varTail R v) := by
  rw [Q_int_cast_eq (by omega) b, P_int_cast_eq hR b]
  rw [hb.sync (R - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  have h_id := universal_sum_identity_S_tail (by omega : 1 ≤ R) hb
  linarith [congrArg (fun x ↦ (45 * (2 : ℝ) ^ (R - 1)) * x) h_id]

lemma factorial_add_ge_pow_two (M k : ℕ) (hM : 1 ≤ M) :
    M.factorial * 2 ^ k ≤ (k + M).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (k + 1 + M).factorial = (k + M + 1) * (k + M).factorial := by
      rw [show k + 1 + M = (k + M) + 1 by omega, Nat.factorial_succ]
    rw [h1, pow_succ]
    calc M.factorial * (2 ^ k * 2) = 2 * (M.factorial * 2 ^ k) := by ring
      _ ≤ (k + M + 1) * (k + M).factorial := Nat.mul_le_mul (by omega) ih

lemma varTail_nonneg (R : ℕ) (v : ℕ × ℕ × ℕ) :
    0 ≤ varTail R v := by
  unfold varTail padeTerm
  exact tsum_nonneg (fun k ↦ by positivity)

/-- Upper bound on `varTail R v`: at most `2 / ((t!)^r * ((cutoffK R v + 6)!)^r)`. -/
theorem varTail_le (R : ℕ) (v : ℕ × ℕ × ℕ) (hr : 1 ≤ v.1) :
    varTail R v ≤
      2 / (((v.2.2.factorial : ℝ) ^ v.1) * (((cutoffK R v + 6).factorial : ℝ) ^ v.1)) := by
  unfold varTail
  set K := cutoffK R v
  set C := ((v.2.2.factorial : ℝ) ^ v.1) * (((K + 6).factorial : ℝ) ^ v.1)
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  have h_geom : Summable (fun k : ℕ ↦ (1 / C) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_two).mul_left (1 / C)
  have h_summable : Summable (fun k : ℕ ↦ padeTerm v (k + K)) :=
    (summable_nat_add_iff K).mpr (summable_padeTerm v hr)
  calc (∑' k : ℕ, padeTerm v (k + K))
    _ ≤ ∑' k : ℕ, (1 / C) * (1 / 2 : ℝ) ^ k := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_) h_summable h_geom
      unfold padeTerm
      have h_fact_nat : (K + 6).factorial * 2 ^ k ≤ (k + K + 6).factorial := by
        rw [show k + K + 6 = k + (K + 6) by omega]
        exact factorial_add_ge_pow_two (K + 6) k (by omega)
      have h_fact : ((K + 6).factorial : ℝ) * (2 : ℝ) ^ k ≤ ((k + K + 6).factorial : ℝ) := by
        exact_mod_cast h_fact_nat
      have h_pow : (((K + 6).factorial : ℝ) * (2 : ℝ) ^ k) ^ v.1 ≤
          ((k + K + 6).factorial : ℝ) ^ v.1 :=
        pow_le_pow_left₀ (by positivity) h_fact v.1
      rw [mul_pow] at h_pow
      have h_two_pow : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ v.1 := by
        have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        simpa using le_self_pow₀ hk1 (by omega : v.1 ≠ 0)
      have h_denom : C * (2 : ℝ) ^ k ≤
          ((v.2.2.factorial : ℝ) ^ v.1) * (((k + K + 6).factorial : ℝ) ^ v.1) := by
        calc C * (2 : ℝ) ^ k
          _ = ((v.2.2.factorial : ℝ) ^ v.1) * (((K + 6).factorial : ℝ) ^ v.1 * (2 : ℝ) ^ k) := by
            dsimp [C]; ring
          _ ≤ ((v.2.2.factorial : ℝ) ^ v.1) * (((K + 6).factorial : ℝ) ^ v.1 * ((2 : ℝ) ^ k) ^ v.1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h_two_pow (by positivity)) (by positivity)
          _ ≤ ((v.2.2.factorial : ℝ) ^ v.1) * (((k + K + 6).factorial : ℝ) ^ v.1) :=
            mul_le_mul_of_nonneg_left h_pow (by positivity)
      rw [one_div_pow]
      calc 1 / (((v.2.2.factorial : ℝ) ^ v.1) * (((k + K + 6).factorial : ℝ) ^ v.1))
        _ ≤ 1 / (C * (2 : ℝ) ^ k) := one_div_le_one_div_of_le (by positivity) h_denom
        _ = (1 / C) * (1 / (2 : ℝ) ^ k) := by ring
    _ = (1 / C) * (∑' k : ℕ, (1 / 2 : ℝ) ^ k) := tsum_mul_left
    _ = 2 / C := by
      rw [tsum_geometric_two]
      ring

/-- Explicit rational upper bound on `varTail R v`. -/
noncomputable def varTailBound (R : ℕ) (v : ℕ × ℕ × ℕ) : ℝ :=
  2 / (((v.2.2.factorial : ℝ) ^ v.1) * (((cutoffK R v + 6).factorial : ℝ) ^ v.1))

lemma abs_sum_mul_varTail_le (R : ℕ) (b : ℕ × ℕ × ℕ → ℤ) :
    |∑ v ∈ varsFinset R, (b v : ℝ) * varTail R v| ≤
      ∑ v ∈ varsFinset R, |(b v : ℝ)| * varTailBound R v := by
  calc |∑ v ∈ varsFinset R, (b v : ℝ) * varTail R v|
    _ ≤ ∑ v ∈ varsFinset R, |(b v : ℝ) * varTail R v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ varsFinset R, |(b v : ℝ)| * varTailBound R v := by
      refine Finset.sum_le_sum (fun v hv ↦ ?_)
      rw [mem_varsFinset] at hv
      rw [abs_mul, abs_of_nonneg (varTail_nonneg R v)]
      exact mul_le_mul_of_nonneg_left (varTail_le R v hv.1) (abs_nonneg _)

/-- Master Analytic-to-Algebraic Reduction Theorem:
Any integer Padé solution `b` whose `varTailBound` sum is strictly dominated by
`A_val R 1 b / (720^R * 719)` satisfies the two-sided linear form inequality for `S_tail`. -/
theorem linear_form_bounds_of_algebraic_bounds {R : ℕ} (hR : 5 ≤ R) {b : ℕ × ℕ × ℕ → ℤ}
    (hb : IsPadeSol R (fun v ↦ (b v : ℝ)))
    (h_dom : (∑ v ∈ varsFinset R, |(b v : ℝ)| * varTailBound R v) <
      A_val R 1 (fun v ↦ (b v : ℝ)) * (1 / ((720 : ℝ) ^ R * 719)))
    (h_up : (45 * (2 : ℝ) ^ (R - 1)) *
      (A_val R 1 (fun v ↦ (b v : ℝ)) * (3 / ((720 : ℝ) ^ R * 719))) ≤ (1 / 2 : ℝ) ^ R) :
    0 < (Q_int R b : ℝ) * S_tail - (P_int R b : ℝ) ∧
      (Q_int R b : ℝ) * S_tail - (P_int R b : ℝ) ≤ (1 / 2 : ℝ) ^ R := by
  rw [integer_universal_sum_identity hR hb]
  have h_abs := abs_sum_mul_varTail_le R b
  have h_rem_lb : -(∑ v ∈ varsFinset R, |(b v : ℝ)| * varTailBound R v) ≤
      ∑ v ∈ varsFinset R, (b v : ℝ) * varTail R v := (abs_le.mp h_abs).1
  have h_rem_ub : (∑ v ∈ varsFinset R, (b v : ℝ) * varTail R v) ≤
      ∑ v ∈ varsFinset R, |(b v : ℝ)| * varTailBound R v := (abs_le.mp h_abs).2
  have h_sum_nonneg : 0 ≤ ∑ v ∈ varsFinset R, |(b v : ℝ)| * varTailBound R v := by
    refine Finset.sum_nonneg (fun v _ ↦ ?_)
    unfold varTailBound
    positivity
  have h_pos_denom : (0 : ℝ) < (720 : ℝ) ^ R * 719 := by positivity
  have h_A_pos : 0 < A_val R 1 (fun v ↦ (b v : ℝ)) := by
    have h1 : 0 < A_val R 1 (fun v ↦ (b v : ℝ)) * (1 / ((720 : ℝ) ^ R * 719)) :=
      lt_of_le_of_lt h_sum_nonneg h_dom
    exact (mul_pos_iff_of_pos_right (by positivity)).mp h1
  have h_tail_lb : A_val R 1 (fun v ↦ (b v : ℝ)) * (1 / ((720 : ℝ) ^ R * 719)) ≤
      A_val R 1 (fun v ↦ (b v : ℝ)) * tail_gt R :=
    mul_le_mul_of_nonneg_left (tail_gt_ge R) (le_of_lt h_A_pos)
  have h_tail_ub : A_val R 1 (fun v ↦ (b v : ℝ)) * tail_gt R ≤
      A_val R 1 (fun v ↦ (b v : ℝ)) * (2 / ((720 : ℝ) ^ R * 719)) :=
    mul_le_mul_of_nonneg_left (tail_gt_le R) (le_of_lt h_A_pos)
  have h_scale_pos : (0 : ℝ) < 45 * (2 : ℝ) ^ (R - 1) := by positivity
  constructor
  · have h_inner_pos : 0 < A_val R 1 (fun v ↦ (b v : ℝ)) * tail_gt R +
        ∑ v ∈ varsFinset R, (b v : ℝ) * varTail R v := by linarith
    exact mul_pos h_scale_pos h_inner_pos
  · have h_add : A_val R 1 (fun v ↦ (b v : ℝ)) * (2 / ((720 : ℝ) ^ R * 719)) +
        A_val R 1 (fun v ↦ (b v : ℝ)) * (1 / ((720 : ℝ) ^ R * 719)) =
        A_val R 1 (fun v ↦ (b v : ℝ)) * (3 / ((720 : ℝ) ^ R * 719)) := by ring
    have h_inner_le : A_val R 1 (fun v ↦ (b v : ℝ)) * tail_gt R +
        ∑ v ∈ varsFinset R, (b v : ℝ) * varTail R v ≤
        A_val R 1 (fun v ↦ (b v : ℝ)) * (3 / ((720 : ℝ) ^ R * 719)) := by linarith
    calc (45 * (2 : ℝ) ^ (R - 1)) * (A_val R 1 (fun v ↦ (b v : ℝ)) * tail_gt R +
          ∑ v ∈ varsFinset R, (b v : ℝ) * varTail R v)
      _ ≤ (45 * (2 : ℝ) ^ (R - 1)) *
          (A_val R 1 (fun v ↦ (b v : ℝ)) * (3 / ((720 : ℝ) ^ R * 719))) :=
        mul_le_mul_of_nonneg_left h_inner_le (le_of_lt h_scale_pos)
      _ ≤ (1 / 2 : ℝ) ^ R := h_up

/-- If for all `R ≥ R₀` (with `5 ≤ R₀`) there exists an integer Padé solution `b` satisfying
the algebraic domination and upper bound hypotheses, then the Erdős 68 series is irrational. -/
theorem irrational_erdos_of_exists_algebraic_pade_sol (R₀ : ℕ) (hR₀ : 5 ≤ R₀)
    (h_exists : ∀ R ≥ R₀, ∃ b : ℕ × ℕ × ℕ → ℤ,
      IsPadeSol R (fun v ↦ (b v : ℝ)) ∧
      (∑ v ∈ varsFinset R, |(b v : ℝ)| * varTailBound R v) <
        A_val R 1 (fun v ↦ (b v : ℝ)) * (1 / ((720 : ℝ) ^ R * 719)) ∧
      (45 * (2 : ℝ) ^ (R - 1)) *
        (A_val R 1 (fun v ↦ (b v : ℝ)) * (3 / ((720 : ℝ) ^ R * 719))) ≤ (1 / 2 : ℝ) ^ R) :
    Irrational (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) := by
  apply irrational_erdos_of_irrational_S_tail
  have h_forms : ∀ R : ℕ, ∃ Q P : ℤ,
      R ≥ R₀ → 0 < (Q : ℝ) * S_tail - (P : ℝ) ∧
        (Q : ℝ) * S_tail - (P : ℝ) ≤ (1 / 2 : ℝ) ^ R := by
    intro R
    by_cases hR : R ≥ R₀
    · obtain ⟨b, hb, h_dom, h_up⟩ := h_exists R hR
      have h_bounds := linear_form_bounds_of_algebraic_bounds (by omega : 5 ≤ R) hb h_dom h_up
      exact ⟨Q_int R b, P_int R b, fun _ ↦ h_bounds⟩
    · exact ⟨0, 0, fun h ↦ False.elim (hR h)⟩
  choose Q P hQP using h_forms
  have h_tendsto : Filter.Tendsto (fun R : ℕ ↦ (1 / 2 : ℝ) ^ R) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact irrational_of_linear_forms S_tail R₀ Q P (fun R ↦ (1 / 2 : ℝ) ^ R)
    (fun R hR ↦ (hQP R hR).1) (fun R hR ↦ (hQP R hR).2) h_tendsto

end Erdos68
