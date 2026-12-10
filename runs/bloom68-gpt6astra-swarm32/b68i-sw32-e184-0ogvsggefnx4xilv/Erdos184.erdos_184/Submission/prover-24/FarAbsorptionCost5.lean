import Submission.OwnedBankScales

/-!
# Finite support and scalar costs for far-bin absorption

This module proves only finite weighted-union and scalar budget inequalities.
It does not construct graph decompositions, pair stars, or operate token stores.
The pool finsets may overlap arbitrarily. No ambient `Fintype` hypothesis is
needed, and all statements allow empty source/pool index sets.
-/

open scoped BigOperators NNReal

namespace FarAbsorptionCost5

section WeightedSupport

variable {ι κ V R : Type*} [DecidableEq V]
variable [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- A weighted finite union bound with unrelated source and pool index types.
Only the source weights need to be nonnegative. The target weight `q k` is
indexed directly by the pool, so no subtraction is built into this theorem. -/
theorem weighted_card_biUnion_le
    (J : Finset ι) (K : Finset κ) (T : ι → Finset V) (U : κ → Finset V)
    (r : ι → κ → Prop) [DecidableRel r] (w : ι → R) (q : κ → R) (C : R)
    (hw : ∀ j ∈ J, 0 ≤ w j)
    (hcover : ∀ j ∈ J, T j ⊆ (K.filter (r j)).biUnion U)
    (hprefix : ∀ k ∈ K, (∑ j ∈ J.filter (fun j => r j k), w j) ≤ C * q k) :
    (∑ j ∈ J, ((T j).card : R) * w j) ≤
      C * ∑ k ∈ K, ((U k).card : R) * q k := by
  have hcard (j : ι) (hj : j ∈ J) :
      (T j).card ≤ ∑ k ∈ K.filter (r j), (U k).card :=
    (Finset.card_le_card (hcover j hj)).trans Finset.card_biUnion_le
  calc
    (∑ j ∈ J, ((T j).card : R) * w j) ≤
        ∑ j ∈ J, (∑ k ∈ K.filter (r j), ((U k).card : R)) * w j := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_right _ (hw j hj)
      simpa only [Nat.cast_sum] using (Nat.mono_cast (α := R) (hcard j hj))
    _ = ∑ k ∈ K, ((U k).card : R) *
        (∑ j ∈ J.filter (fun j => r j k), w j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ ∑ k ∈ K, ((U k).card : R) * (C * q k) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (hprefix k hk) (Nat.cast_nonneg _)
    _ = C * ∑ k ∈ K, ((U k).card : R) * q k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ac_rfl

/-- The nonnegative-real version needs no separate sign assumption. -/
theorem weighted_card_biUnion_le_nnreal
    (J : Finset ι) (K : Finset κ) (T : ι → Finset V) (U : κ → Finset V)
    (r : ι → κ → Prop) [DecidableRel r] (w : ι → ℝ≥0) (q : κ → ℝ≥0) (C : ℝ≥0)
    (hcover : ∀ j ∈ J, T j ⊆ (K.filter (r j)).biUnion U)
    (hprefix : ∀ k ∈ K, (∑ j ∈ J.filter (fun j => r j k), w j) ≤ C * q k) :
    (∑ j ∈ J, ((T j).card : ℝ≥0) * w j) ≤
      C * ∑ k ∈ K, ((U k).card : ℝ≥0) * q k :=
  weighted_card_biUnion_le J K T U r w q C (fun _ _ => zero_le) hcover hprefix

/-- Far-gap version with pool weights indexed directly by `k`. Only bins
`h ≤ k` are charged, and only those bins need the prefix estimate. -/
theorem far_support_weighted_le
    (J K : Finset ℕ) (T U : ℕ → Finset V) (h : ℕ)
    (w q : ℕ → R) (C : R)
    (hw : ∀ j ∈ J, 0 ≤ w j)
    (hcover : ∀ j ∈ J, T j ⊆ (K.filter (fun k => j + h ≤ k)).biUnion U)
    (hprefix : ∀ k ∈ K, h ≤ k →
      (∑ j ∈ J.filter (fun j => j + h ≤ k), w j) ≤ C * q k) :
    (∑ j ∈ J, ((T j).card : R) * w j) ≤
      C * ∑ k ∈ K.filter (fun k => h ≤ k), ((U k).card : R) * q k := by
  have hfilter (j : ℕ) :
      (K.filter (fun k => h ≤ k)).filter (fun k => j + h ≤ k) =
        K.filter (fun k => j + h ≤ k) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro k _
    constructor
    · exact And.right
    · intro hjk
      exact ⟨by omega, hjk⟩
  apply weighted_card_biUnion_le J (K.filter (fun k => h ≤ k)) T U
    (fun j k => j + h ≤ k) w q C hw
  · intro j hj
    simpa only [hfilter] using hcover j hj
  · intro k hk
    exact hprefix k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2

/-- Far-gap support bound with the usual shifted source weight. -/
theorem far_support_shifted_le
    (J K : Finset ℕ) (T U : ℕ → Finset V) (h : ℕ)
    (w : ℕ → R) (C : R)
    (hw : ∀ j ∈ J, 0 ≤ w j)
    (hcover : ∀ j ∈ J, T j ⊆ (K.filter (fun k => j + h ≤ k)).biUnion U)
    (hprefix : ∀ k ∈ K, h ≤ k →
      (∑ j ∈ J.filter (fun j => j + h ≤ k), w j) ≤ C * w (k - h)) :
    (∑ j ∈ J, ((T j).card : R) * w j) ≤
      C * ∑ k ∈ K.filter (fun k => h ≤ k), ((U k).card : R) * w (k - h) :=
  far_support_weighted_le J K T U h w (fun k => w (k - h)) C hw hcover hprefix

/-- Precisely the finite nonnegative-real shifted-weight inequality. -/
theorem far_support_shifted_le_nnreal
    (J K : Finset ℕ) (T U : ℕ → Finset V) (h : ℕ)
    (w : ℕ → ℝ≥0) (C : ℝ≥0)
    (hcover : ∀ j ∈ J, T j ⊆ (K.filter (fun k => j + h ≤ k)).biUnion U)
    (hprefix : ∀ k ∈ K, h ≤ k →
      (∑ j ∈ J.filter (fun j => j + h ≤ k), w j) ≤ C * w (k - h)) :
    (∑ j ∈ J, ((T j).card : ℝ≥0) * w j) ≤
      C * ∑ k ∈ K.filter (fun k => h ≤ k), ((U k).card : ℝ≥0) * w (k - h) :=
  far_support_shifted_le J K T U h w C (fun _ _ => zero_le) hcover hprefix

/-- Squared-scale endpoint support is at most twice the far pool mass.
Instantiate `R` with `ℕ`, `ℝ`, or `ℝ≥0` as appropriate. -/
theorem far_support_D_sq_le
    (J K : Finset ℕ) (T U : ℕ → Finset V)
    (hcover : ∀ j ∈ J, T j ⊆ (K.filter (fun k => j + 6 ≤ k)).biUnion U) :
    (∑ j ∈ J, ((T j).card : R) * (OwnedBankScales.D j : R) ^ 2) ≤
      2 * ∑ k ∈ K.filter (fun k => 6 ≤ k),
        ((U k).card : R) * (OwnedBankScales.D (k - 6) : R) ^ 2 := by
  apply far_support_shifted_le J K T U 6
    (fun j => (OwnedBankScales.D j : R) ^ 2) 2
  · intro j _
    exact pow_nonneg (Nat.cast_nonneg _) _
  · exact hcover
  · intro k _ _
    have hs : (∑ j ∈ J.filter (fun j => j + 6 ≤ k), OwnedBankScales.D j ^ 2) ≤
        2 * OwnedBankScales.D (k - 6) ^ 2 := by
      apply OwnedBankScales.sum_D_sq_subset_le
      intro j hj
      have := (Finset.mem_filter.mp hj).2
      omega
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.mono_cast (α := R) hs)

/-- Membership-form interface to the same endpoint-support estimate. -/
theorem far_support_D_sq_le_of_mem
    (J K : Finset ℕ) (T U : ℕ → Finset V)
    (hcover : ∀ j ∈ J, ∀ v ∈ T j, ∃ k ∈ K, j + 6 ≤ k ∧ v ∈ U k) :
    (∑ j ∈ J, ((T j).card : R) * (OwnedBankScales.D j : R) ^ 2) ≤
      2 * ∑ k ∈ K.filter (fun k => 6 ≤ k),
        ((U k).card : R) * (OwnedBankScales.D (k - 6) : R) ^ 2 := by
  apply far_support_D_sq_le J K T U
  intro j hj v hv
  obtain ⟨k, hk, hjk, hvk⟩ := hcover j hj v hv
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hjk⟩, hvk⟩

end WeightedSupport

section ScalarCosts

variable {ι : Type*}

/-- A bin's token count, divided by its squared scale, costs at most half
its source mass. No nonnegativity of `count` is needed for this upper bound. -/
theorem token_div_sq_le {a d count : ℝ}
    (ha : 0 ≤ a) (hd : 1 ≤ d) (hcount : count ≤ a * d / 2) :
    count / d ^ 2 ≤ a / 2 := by
  have hdpos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hsq : d ≤ d ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq ha
  apply (div_le_iff₀ (pow_pos hdpos 2)).mpr
  nlinarith only [hcount, hmul]

/-- Source credit `1 / (4096 d²)` per token costs at most `a / 8192`. -/
theorem token_credit_le {a d count : ℝ}
    (ha : 0 ≤ a) (hd : 1 ≤ d) (hcount : count ≤ a * d / 2) :
    count / (4096 * d ^ 2) ≤ a / 8192 := by
  calc
    count / (4096 * d ^ 2) = (count / d ^ 2) / 4096 := by
      rw [div_div, mul_comm (d ^ 2)]
    _ ≤ (a / 2) / 4096 :=
      div_le_div_of_nonneg_right (token_div_sq_le ha hd hcount) (by norm_num)
    _ = a / 8192 := by ring

/-- Summed terminal token normalization, valid for any finite bin family. -/
theorem sum_token_div_sq_le
    (J : Finset ι) (a d count : ι → ℝ)
    (ha : ∀ j ∈ J, 0 ≤ a j) (hd : ∀ j ∈ J, 1 ≤ d j)
    (hcount : ∀ j ∈ J, count j ≤ a j * d j / 2) :
    (∑ j ∈ J, count j / d j ^ 2) ≤ (∑ j ∈ J, a j) / 2 := by
  calc
    (∑ j ∈ J, count j / d j ^ 2) ≤ ∑ j ∈ J, a j / 2 := by
      apply Finset.sum_le_sum
      intro j hj
      exact token_div_sq_le (ha j hj) (hd j hj) (hcount j hj)
    _ = (∑ j ∈ J, a j) / 2 := (Finset.sum_div J a 2).symm

/-- Total source credit available to the mixed-age online extraction. -/
theorem sum_token_credit_le
    (J : Finset ι) (a d count : ι → ℝ)
    (ha : ∀ j ∈ J, 0 ≤ a j) (hd : ∀ j ∈ J, 1 ≤ d j)
    (hcount : ∀ j ∈ J, count j ≤ a j * d j / 2) :
    (∑ j ∈ J, count j / (4096 * d j ^ 2)) ≤ (∑ j ∈ J, a j) / 8192 := by
  calc
    (∑ j ∈ J, count j / (4096 * d j ^ 2)) ≤ ∑ j ∈ J, a j / 8192 := by
      apply Finset.sum_le_sum
      intro j hj
      exact token_credit_le (ha j hj) (hd j hj) (hcount j hj)
    _ = (∑ j ∈ J, a j) / 8192 := (Finset.sum_div J a 8192).symm

/-- A charge of at least `1/128` per online cycle gives the sharper `1/64`
coefficient. The credit premise is an input from the token engine. -/
theorem online_cycles_le
    (J : Finset ι) (a d count : ι → ℝ) {online : ℝ}
    (ha : ∀ j ∈ J, 0 ≤ a j) (hd : ∀ j ∈ J, 1 ≤ d j)
    (hcount : ∀ j ∈ J, count j ≤ a j * d j / 2)
    (hcredit : online / 128 ≤ ∑ j ∈ J, count j / (4096 * d j ^ 2)) :
    online ≤ (∑ j ∈ J, a j) / 64 := by
  have hs := sum_token_credit_le J a d count ha hd hcount
  linarith

/-- Pure real final-budget combination. Endpoint support and the online,
terminal, and parity estimates are explicit inputs, not graph assertions. -/
theorem far_cost_of_bounds {n parity online terminal support Bfar : ℝ}
    (hn : 0 ≤ n) (hparity : parity ≤ n) (honline : online ≤ n / 64)
    (hterminal : terminal ≤ n / 2 + 20 * support) (hsupport : support ≤ 2 * Bfar) :
    parity + online + terminal ≤ 3 * n + 40 * Bfar := by
  linarith

/-- Combine per-bin source counts, online source credit, terminal costs,
and a twice-pool support estimate into the far absorption budget. -/
theorem far_cost_le
    (J : Finset ι) (a d count : ι → ℝ) {n parity online terminal support Bfar : ℝ}
    (ha : ∀ j ∈ J, 0 ≤ a j) (hd : ∀ j ∈ J, 1 ≤ d j)
    (hcount : ∀ j ∈ J, count j ≤ a j * d j / 2)
    (hmass : (∑ j ∈ J, a j) ≤ n) (hparity : parity ≤ n)
    (honline : online / 128 ≤ ∑ j ∈ J, count j / (4096 * d j ^ 2))
    (hterminal : terminal ≤ (∑ j ∈ J, count j / d j ^ 2) + 20 * support)
    (hsupport : support ≤ 2 * Bfar) :
    parity + online + terminal ≤ 3 * n + 40 * Bfar := by
  have hn : 0 ≤ n := (Finset.sum_nonneg ha).trans hmass
  have ho := online_cycles_le J a d count ha hd hcount honline
  have ht := sum_token_div_sq_le J a d count ha hd hcount
  apply far_cost_of_bounds hn hparity (by linarith) (by linarith) hsupport

/-- Concrete squared-scale far-cost estimate with the finite pool mass
written explicitly. The graph-level count and credit inputs remain explicit. -/
theorem far_cost_D_sq_le
    {V : Type*} [DecidableEq V]
    (J K : Finset ℕ) (T U : ℕ → Finset V) (a count : ℕ → ℝ)
    {n parity online terminal : ℝ}
    (ha : ∀ j ∈ J, 0 ≤ a j)
    (hcount : ∀ j ∈ J, count j ≤ a j * (OwnedBankScales.D j : ℝ) / 2)
    (hmass : (∑ j ∈ J, a j) ≤ n) (hparity : parity ≤ n)
    (hcover : ∀ j ∈ J, T j ⊆ (K.filter (fun k => j + 6 ≤ k)).biUnion U)
    (honline : online / 128 ≤
      ∑ j ∈ J, count j / (4096 * (OwnedBankScales.D j : ℝ) ^ 2))
    (hterminal : terminal ≤
      (∑ j ∈ J, count j / (OwnedBankScales.D j : ℝ) ^ 2) +
        20 * ∑ j ∈ J, ((T j).card : ℝ) * (OwnedBankScales.D j : ℝ) ^ 2) :
    parity + online + terminal ≤ 3 * n +
      40 * ∑ k ∈ K.filter (fun k => 6 ≤ k),
        ((U k).card : ℝ) * (OwnedBankScales.D (k - 6) : ℝ) ^ 2 := by
  apply far_cost_le J a (fun j => (OwnedBankScales.D j : ℝ)) count ha
    (fun j _ => ?_) hcount hmass hparity honline hterminal
    (far_support_D_sq_le (R := ℝ) J K T U hcover)
  exact_mod_cast (Nat.succ_le_of_lt (OwnedBankScales.D_pos j))

/-- Natural-number count interface. The counting hypothesis is the integral
inequality `2 * count j ≤ a j * D j`; only credit/cleanup premises use real
quotients. The conclusion is again an exact natural-number inequality. -/
theorem far_cost_D_sq_nat_le
    {V : Type*} [DecidableEq V]
    (J K : Finset ℕ) (T U : ℕ → Finset V) (a count : ℕ → ℕ)
    {n parity online terminal : ℕ}
    (hcount : ∀ j ∈ J, 2 * count j ≤ a j * OwnedBankScales.D j)
    (hmass : (∑ j ∈ J, a j) ≤ n) (hparity : parity ≤ n)
    (hcover : ∀ j ∈ J, T j ⊆ (K.filter (fun k => j + 6 ≤ k)).biUnion U)
    (honline : (online : ℝ) / 128 ≤
      ∑ j ∈ J, (count j : ℝ) / (4096 * (OwnedBankScales.D j : ℝ) ^ 2))
    (hterminal : (terminal : ℝ) ≤
      (∑ j ∈ J, (count j : ℝ) / (OwnedBankScales.D j : ℝ) ^ 2) +
        20 * ∑ j ∈ J, ((T j).card : ℝ) * (OwnedBankScales.D j : ℝ) ^ 2) :
    parity + online + terminal ≤ 3 * n +
      40 * ∑ k ∈ K.filter (fun k => 6 ≤ k), (U k).card * OwnedBankScales.D (k - 6) ^ 2 := by
  have hc : ∀ j ∈ J, (count j : ℝ) ≤ (a j : ℝ) * (OwnedBankScales.D j : ℝ) / 2 := by
    intro j hj
    have hh : (2 : ℝ) * (count j : ℝ) ≤ (a j : ℝ) * (OwnedBankScales.D j : ℝ) := by
      exact_mod_cast hcount j hj
    linarith
  have hm : (∑ j ∈ J, (a j : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hmass
  have hp : (parity : ℝ) ≤ (n : ℝ) := by exact_mod_cast hparity
  have hr := far_cost_D_sq_le J K T U (fun j => (a j : ℝ)) (fun j => (count j : ℝ))
    (fun j _ => Nat.cast_nonneg (a j)) hc hm hp hcover honline hterminal
  exact_mod_cast hr

end ScalarCosts

end FarAbsorptionCost5
