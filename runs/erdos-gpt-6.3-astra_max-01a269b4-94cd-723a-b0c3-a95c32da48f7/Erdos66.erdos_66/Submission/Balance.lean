import Submission.CurveBase

/-! # Small signed sums on antidiagonals

For fixed `s`, the pairs with `i < j` and `i + j = s` form a matching.
We compute the second and fourth moments of the sum of sign products on a
matching by flipping one coordinate, then average over all antidiagonals.
-/

namespace Erdos66
open Finset Filter

noncomputable section

variable {k s : ℕ}

private def halfPairs (k s : ℕ) : Finset (Fin k × Fin k) :=
  (adPairs k s).filter fun p ↦ p.1 < p.2

private lemma mem_halfPairs {p : Fin k × Fin k} :
    p ∈ halfPairs k s ↔ p.1.val + p.2.val = s ∧ p.1 < p.2 := by
  simp [halfPairs, adPairs]

private lemma card_halfPairs (k s : ℕ) : #(halfPairs k s) ≤ k := by
  suffices #(halfPairs k s) ≤ #(univ : Finset (Fin k)) by simpa
  refine card_le_card_of_injOn Prod.fst (fun p _ ↦ mem_univ p.1) ?_
  intro p hp q hq h
  have hp' := mem_halfPairs.mp hp
  have hq' := mem_halfPairs.mp hq
  exact Prod.ext h (Fin.ext (by omega))

private def signVec (ω : Fin k → Bool) (i : Fin k) : ℤ := if ω i then 1 else -1

private def flipSign (i : Fin k) : Equiv.Perm (Fin k → Bool) :=
  Equiv.piCongrRight fun j ↦ if j = i then Equiv.boolNot else Equiv.refl Bool

private lemma signVec_flip (i j : Fin k) (ω : Fin k → Bool) :
    signVec (flipSign i ω) j = if j = i then -signVec ω j else signVec ω j := by
  by_cases h : j = i
  · subst i
    cases hv : ω j <;> simp [signVec, flipSign, Pi.map, hv]
  · simp [signVec, flipSign, Pi.map, h]

private def edgeSign (ω : Fin k → Bool) (p : Fin k × Fin k) : ℤ :=
  signVec ω p.1 * signVec ω p.2

private lemma edgeSign_cases (ω : Fin k → Bool) (p : Fin k × Fin k) :
    edgeSign ω p = 1 ∨ edgeSign ω p = -1 := by
  unfold edgeSign signVec
  split <;> split <;> norm_num

private def edgeSum (T : Finset (Fin k × Fin k)) (ω : Fin k → Bool) : ℤ :=
  ∑ p ∈ T, edgeSign ω p

/-- Flipping the first coordinate of a new pair negates its product and leaves
all products on the old pairs unchanged. -/
private lemma edgeSum_flip_insert {T : Finset (Fin k × Fin k)} {p : Fin k × Fin k}
    (hp : p ∈ halfPairs k s) (hT : T ⊆ halfPairs k s) (h : p ∉ T) (ω : Fin k → Bool) :
    edgeSum (insert p T) (flipSign p.1 ω) = -edgeSign ω p + edgeSum T ω := by
  have hp' := mem_halfPairs.mp hp
  unfold edgeSum
  rw [sum_insert h]
  congr 1
  · simp [edgeSign, signVec_flip, hp'.2.ne']
  · refine sum_congr rfl fun q hq ↦ ?_
    have hq' := mem_halfPairs.mp (hT hq)
    have h₁ : q.1 ≠ p.1 := by
      intro he
      have hqp : q = p := Prod.ext he (Fin.ext (by omega))
      exact h (hqp ▸ hq)
    have h₂ : q.2 ≠ p.1 := by omega
    simp [edgeSign, signVec_flip, h₁, h₂]

private lemma symmetrize {Ω : Type} [Fintype Ω] (e : Equiv.Perm Ω)
    (f g : Ω → ℤ) (h : ∀ ω, f ω + f (e ω) = 2 * g ω) :
    ∑ ω, f ω = ∑ ω, g ω := by
  have he : (∑ ω, (f ω + f (e ω))) = ∑ ω, 2 * g ω := sum_congr rfl fun ω _ ↦ h ω
  rw [sum_add_distrib, Equiv.sum_comp e f, ← mul_sum] at he
  omega

/-- Unnormalized moments over all sign assignments. -/
private lemma edge_moments (T : Finset (Fin k × Fin k)) (hT : T ⊆ halfPairs k s) :
    (∑ ω, edgeSum T ω ^ 2) = (Fintype.card (Fin k → Bool) : ℤ) * #T ∧
    (∑ ω, edgeSum T ω ^ 4) = (Fintype.card (Fin k → Bool) : ℤ) *
      (3 * (#T : ℤ) ^ 2 - 2 * #T) := by
  induction T using Finset.induction_on with
  | empty => simp [edgeSum]
  | insert p T h ih =>
    obtain ⟨hp, hT⟩ := insert_subset_iff.mp hT
    obtain ⟨ih₂, ih₄⟩ := ih hT
    have hadd (ω : Fin k → Bool) : edgeSum (insert p T) ω = edgeSign ω p + edgeSum T ω := by
      simp [edgeSum, h]
    have hflip := edgeSum_flip_insert hp hT h
    constructor
    · calc
        _ = ∑ ω, (edgeSum T ω ^ 2 + 1) := by
          refine symmetrize (flipSign p.1) _ _ ?_
          intro ω
          rw [hflip, hadd]
          rcases edgeSign_cases ω p with he | he <;> rw [he] <;> ring
        _ = _ := by
          rw [sum_add_distrib, ih₂, sum_const, card_univ, nsmul_eq_mul,
            card_insert_of_notMem h, Nat.cast_add, Nat.cast_one]
          ring
    · calc
        _ = ∑ ω, (edgeSum T ω ^ 4 + 6 * edgeSum T ω ^ 2 + 1) := by
          refine symmetrize (flipSign p.1) _ _ ?_
          intro ω
          rw [hflip, hadd]
          rcases edgeSign_cases ω p with he | he <;> rw [he] <;> ring
        _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ih₂, ih₄, sum_const, card_univ,
            nsmul_eq_mul, card_insert_of_notMem h, Nat.cast_add, Nat.cast_one]
          ring

private lemma fourth_bound (k s : ℕ) :
    (∑ ω, edgeSum (halfPairs k s) ω ^ 4) ≤ ∑ _ω : Fin k → Bool, 3 * (k : ℤ) ^ 2 := by
  rw [(edge_moments (halfPairs k s) (Subset.refl _)).2, sum_const, card_univ, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sub_le_self _ (by positivity)).trans ?_
  have hc := card_halfPairs k s
  gcongr

/-- Bound the total fourth-power cost by averaging. Each antidiagonal's
cost is nonnegative, and only the first `2 * k` antidiagonals can contribute. -/
private lemma exists_small_cost (k : ℕ) :
    ∃ ω : Fin k → Bool, ∀ s, edgeSum (halfPairs k s) ω ^ 4 ≤ 6 * (k : ℤ) ^ 3 := by
  have ht : (∑ ω, ∑ s ∈ range (2 * k), edgeSum (halfPairs k s) ω ^ 4) ≤
      ∑ _ω : Fin k → Bool, 6 * (k : ℤ) ^ 3 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _s ∈ range (2 * k), ∑ _ω : Fin k → Bool, 3 * (k : ℤ) ^ 2 :=
        sum_le_sum fun s _ ↦ fourth_bound k s
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun _ _ ↦ ?_
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        ring
  obtain ⟨ω, _, hω⟩ := exists_le_of_sum_le univ_nonempty ht
  refine ⟨ω, fun s ↦ ?_⟩
  by_cases hs : s < 2 * k
  · exact (single_le_sum (f := fun t ↦ edgeSum (halfPairs k t) ω ^ 4)
      (fun _ _ ↦ by positivity) (mem_range.mpr hs)).trans hω
  · have hempty : halfPairs k s = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
      have := mem_halfPairs.mp hp
      omega
    rw [hempty]
    simp only [edgeSum, sum_empty, zero_pow (by decide : 4 ≠ 0)]
    positivity

/-- Returning to ordered pairs doubles the sum, apart from at most one diagonal term. -/
private lemma discrepancy (ω : Fin k → Bool) (s : ℕ) :
    |∑ p ∈ adPairs k s, signVec ω p.1 * signVec ω p.2| ≤
      2 * |edgeSum (halfPairs k s) ω| + 1 := by
  let Q := (adPairs k s).filter fun p ↦ p.2 < p.1
  let D := (adPairs k s).filter fun p ↦ p.1 = p.2
  change |∑ p ∈ adPairs k s, edgeSign ω p| ≤ _
  have hsplit : ∑ p ∈ adPairs k s, edgeSign ω p =
      edgeSum (halfPairs k s) ω + (∑ p ∈ Q, edgeSign ω p) + ∑ p ∈ D, edgeSign ω p := by
    simp only [edgeSum, halfPairs, Q, D, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne']
  have hswap : ∑ p ∈ Q, edgeSign ω p = edgeSum (halfPairs k s) ω := by
    unfold edgeSum
    refine sum_equiv (Equiv.prodComm _ _) (fun p ↦ ?_) (fun p _ ↦ ?_)
    · simp [Q, halfPairs, adPairs, add_comm]
    · exact mul_comm _ _
  have hdiag : |∑ p ∈ D, edgeSign ω p| ≤ 1 := by
    have hd : #D ≤ 1 := by
      refine card_le_one.mpr fun p hp q hq ↦ ?_
      simp [D, adPairs] at hp hq
      apply Prod.ext <;> omega
    calc
      _ ≤ ∑ p ∈ D, |edgeSign ω p| := abs_sum_le_sum_abs _ _
      _ = (#D : ℤ) := by
        have h (p : Fin k × Fin k) : |edgeSign ω p| = 1 := by
          rcases edgeSign_cases ω p with h | h <;> simp [h]
        simp [h]
      _ ≤ 1 := by exact_mod_cast hd
  rw [hsplit, hswap, ← two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ hdiag)
  rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]

private lemma eventually_small (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ z : ℤ, z ^ 4 ≤ 6 * (k : ℤ) ^ 3 →
      2 * |z| + 1 ≤ (⌊δ * k⌋₊ : ℤ) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_ge_atTop (6 / (δ / 4) ^ 4)),
    ht.eventually (eventually_ge_atTop (2 / δ))] with k hk hk'
  intro z hz
  have h₆ : 6 ≤ (k : ℝ) * (δ / 4) ^ 4 := (div_le_iff₀ (by positivity)).mp hk
  have h₂ : 2 ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp hk'
  have hbound : |(z : ℝ)| ≤ δ / 4 * k := by
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
    calc
      _ = (z : ℝ) ^ 4 := Even.pow_abs (by decide : Even (4 : ℕ)) _
      _ ≤ 6 * (k : ℝ) ^ 3 := by exact_mod_cast hz
      _ ≤ k * (δ / 4) ^ 4 * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h₆ (by positivity)
      _ = (δ / 4 * k) ^ 4 := by ring
  rw [Int.natCast_floor_eq_floor (by positivity), Int.le_floor]
  push_cast
  linarith only [hbound, h₂]

/-- For all sufficiently large lengths, choose signs so that every convolution
coefficient is bounded in absolute value by `δ * k`. -/
theorem balanced_signs (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∃ (σ : Fin k → ℤ) (e : ℕ),
      (∀ i, σ i = 1 ∨ σ i = -1) ∧ Balanced σ e ∧ (e : ℝ) ≤ δ * k := by
  filter_upwards [eventually_small δ hδ] with k hk
  obtain ⟨ω, hω⟩ := exists_small_cost k
  refine ⟨signVec ω, ⌊δ * k⌋₊, ?_, ?_, Nat.floor_le (by positivity)⟩
  · intro i
    unfold signVec
    split <;> simp
  · intro s
    exact (discrepancy ω s).trans (hk _ (hω s))

end
end Erdos66
