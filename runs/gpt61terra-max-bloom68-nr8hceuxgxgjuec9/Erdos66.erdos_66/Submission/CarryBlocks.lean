import Submission.DigitProducts

/-!
# Non-independent adjacent blocks

Exact representation identities at block ends, for an arbitrary set.  This
file does not assume or prove the Erdős 66 conjecture.
-/

namespace Erdos66

open Filter AdditiveCombinatorics
open scoped Topology BigOperators

/-- The `i`th block of an arbitrary set, translated back to `[0,M)`. -/
def ordinaryBlock (A : Set ℕ) (M i : ℕ) : Set ℕ :=
  {x | x < M ∧ i * M + x ∈ A}

/-- Ordered cross-representations at a specified integer. -/
noncomputable def crossRepresentations (B C : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.HasAntidiagonal.antidiagonal n).filter (fun p ↦ p.1 ∈ B ∧ p.2 ∈ C)

@[simp] theorem mem_crossRepresentations (B C : Set ℕ) (n : ℕ) (p : ℕ × ℕ) :
    p ∈ crossRepresentations B C n ↔ p.1 + p.2 = n ∧ p.1 ∈ B ∧ p.2 ∈ C := by
  classical
  simp [crossRepresentations]

/-- At the last digit of the zeroth block, all representations are internal. -/
theorem sumRep_first_block_end (A : Set ℕ) (M : ℕ) (hM : 0 < M) :
    sumRep A (M - 1) =
      (crossRepresentations (ordinaryBlock A M 0) (ordinaryBlock A M 0) (M - 1)).card := by
  rw [← card_representations]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_representations, mem_crossRepresentations, ordinaryBlock, Set.mem_ofPred_eq,
    Nat.zero_mul, Nat.zero_add]
  constructor
  · rintro ⟨hab, ha, hb⟩
    exact ⟨hab, ⟨by omega, ha⟩, ⟨by omega, hb⟩⟩
  · rintro ⟨hab, ha, hb⟩
    exact ⟨hab, ha.2, hb.2⟩

/-- At the last digit of the first block, one summand lies in each of
blocks zero and one.  The two possible orders contribute equally. -/
theorem sumRep_second_block_end (A : Set ℕ) (M : ℕ) (hM : 0 < M) :
    sumRep A (2 * M - 1) =
      2 * (crossRepresentations (ordinaryBlock A M 0) (ordinaryBlock A M 1) (M - 1)).card := by
  classical
  let s := representations A (2 * M - 1)
  let t := crossRepresentations (ordinaryBlock A M 0) (ordinaryBlock A M 1) (M - 1)
  have hcard : s.card = (t.product (Finset.univ : Finset Bool)).card := by
    apply Finset.card_nbij'
      (fun p : ℕ × ℕ ↦
        if p.1 < M then ((p.1, p.2 - M), false) else ((p.2, p.1 - M), true))
      (fun q : (ℕ × ℕ) × Bool ↦
        if q.2 then (M + q.1.2, q.1.1) else (q.1.1, M + q.1.2))
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_coe, s, mem_representations] at hp
      simp only [Finset.mem_coe, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_univ,
        and_true]
      by_cases ha : a < M
      · simp only [if_pos ha, t, mem_crossRepresentations, ordinaryBlock, Set.mem_ofPred_eq,
          Nat.zero_mul, Nat.zero_add, Nat.one_mul]
        have hbM : M ≤ b := by omega
        refine ⟨by omega, ⟨ha, hp.2.1⟩, ⟨by omega, ?_⟩⟩
        simpa [Nat.add_sub_of_le hbM] using hp.2.2
      · simp only [if_neg ha, t, mem_crossRepresentations, ordinaryBlock, Set.mem_ofPred_eq,
          Nat.zero_mul, Nat.zero_add, Nat.one_mul]
        have haM : M ≤ a := by omega
        refine ⟨by omega, ⟨by omega, hp.2.2⟩, ⟨by omega, ?_⟩⟩
        simpa [Nat.add_sub_of_le haM] using hp.2.1
    · intro ⟨⟨a, b⟩, z⟩ hq
      simp only [Finset.mem_coe, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_univ,
        and_true, t, mem_crossRepresentations, ordinaryBlock, Set.mem_ofPred_eq,
        Nat.zero_mul, Nat.zero_add, Nat.one_mul] at hq
      simp only [Finset.mem_coe, s, mem_representations]
      cases z <;> simp_all <;> omega
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_coe, s, mem_representations] at hp
      by_cases ha : a < M
      · simp only [if_pos ha, Bool.false_eq_true, if_false]
        have hbM : M ≤ b := by omega
        simp [Nat.add_sub_of_le hbM]
      · simp only [if_neg ha, if_true]
        have haM : M ≤ a := by omega
        simp [Nat.add_sub_of_le haM]
    · intro ⟨⟨a, b⟩, z⟩ hq
      simp only [Finset.mem_coe, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_univ,
        and_true, t, mem_crossRepresentations, ordinaryBlock, Set.mem_ofPred_eq,
        Nat.zero_mul, Nat.zero_add, Nat.one_mul] at hq
      cases z <;> simp_all
  rw [← card_representations]
  change s.card = 2 * t.card
  simpa [Finset.card_product, Nat.mul_comm] using hcard

/-- If the two adjacent blocks have identical templates, the second block-end
representation count is exactly twice the first. -/
theorem sumRep_second_block_end_of_equal_blocks (A : Set ℕ) (M : ℕ)
    (hM : 0 < M) (heq : ordinaryBlock A M 0 = ordinaryBlock A M 1) :
    sumRep A (2 * M - 1) = 2 * sumRep A (M - 1) := by
  rw [sumRep_second_block_end A M hM, ← heq, ← sumRep_first_block_end A M hM]

open scoped Classical in
/-- A change in the second set can destroy at most one cross-representation
per removed element. -/
theorem cross_count_le_add_removed (B C : Set ℕ) (n : ℕ) :
    (crossRepresentations B B n).card ≤
      (crossRepresentations B C n).card +
        ((Finset.range (n + 1)).filter (fun b ↦ b ∈ B ∧ b ∉ C)).card := by
  classical
  let t := crossRepresentations B B n
  let u := crossRepresentations B C n
  let v := (Finset.range (n + 1)).filter (fun b ↦ b ∈ B ∧ b ∉ C)
  have hkeep : (t.filter (fun p ↦ p.2 ∈ C)).card ≤ u.card := by
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, t, u, mem_crossRepresentations] at hp ⊢
    exact ⟨hp.1.1, hp.1.2.1, hp.2⟩
  have hremove : (t.filter (fun p ↦ p.2 ∉ C)).card ≤ v.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, t, mem_crossRepresentations] at hp
      simp only [Finset.mem_coe, v, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hp.1.2.2, hp.2⟩
    · intro ⟨a, b⟩ hp ⟨x, y⟩ hq heq
      simp only [Finset.mem_coe, Finset.mem_filter, t, mem_crossRepresentations] at hp hq
      apply Prod.ext <;> simp only at heq ⊢ <;> omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := t) (fun p ↦ p.2 ∈ C)
  change t.card ≤ u.card + v.card
  omega

/-- The lower digits present in block zero but not in block one. -/
noncomputable def removedFirstBlockDigits (A : Set ℕ) (M : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range M).filter
    (fun b ↦ b ∈ ordinaryBlock A M 0 ∧ b ∉ ordinaryBlock A M 1)

/-- A quantitative obstruction to reusing a first-block template: the
missing reflection partners have to account for the difference between the
two exact representation counts. -/
theorem sumRep_block_end_le_cross_and_removed (A : Set ℕ) (M : ℕ) (hM : 0 < M) :
    2 * sumRep A (M - 1) ≤
      sumRep A (2 * M - 1) + 2 * (removedFirstBlockDigits A M).card := by
  have h := cross_count_le_add_removed (ordinaryBlock A M 0) (ordinaryBlock A M 1) (M - 1)
  have hpred : M - 1 + 1 = M := by omega
  rw [hpred] at h
  change (crossRepresentations (ordinaryBlock A M 0) (ordinaryBlock A M 0) (M - 1)).card ≤
      (crossRepresentations (ordinaryBlock A M 0) (ordinaryBlock A M 1) (M - 1)).card +
        (removedFirstBlockDigits A M).card at h
  rw [sumRep_first_block_end A M hM, sumRep_second_block_end A M hM]
  omega

/-- Under a nonzero Erdős 66 limit, the first two blocks must differ by at
least a positive logarithmic number of deletions.  This applies even when the
set is not an independent block product. -/
theorem removedFirstBlockDigits_eventually_ge (A : Set ℕ) (c : ℝ)
    (hc : c ≠ 0)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∀ᶠ M : ℕ in atTop, (c / 5) * Real.log M ≤ (removedFirstBlockDigits A M).card := by
  have hcpos : 0 < c := sumRep_limit_pos A c hc h
  have hlow : 9 * c / 10 < c := by linarith
  have hhigh : c < 11 * c / 10 := by linarith
  have hbounds : ∀ᶠ n : ℕ in atTop,
      (9 * c / 10) * Real.log n ≤ (sumRep A n : ℝ) ∧
        (sumRep A n : ℝ) ≤ (11 * c / 10) * Real.log n := by
    filter_upwards [h.eventually (Ioo_mem_nhds hlow hhigh),
      eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    exact ⟨(le_div_iff₀ hlog).mp hn.1.le, (div_le_iff₀ hlog).mp hn.2.le⟩
  obtain ⟨N, hN⟩ := hbounds.exists_forall_of_atTop
  have hloggrow : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := (hloggrow.eventually_ge_atTop (5 * Real.log 3)).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (N + K + 4)] with M hM
  have hMpos : 0 < M := by omega
  have hargpos : (0 : ℝ) < ((2 * M - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * M - 1 by omega)
  have hargle : ((2 * M - 1 : ℕ) : ℝ) ≤ ((3 * (M - 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * M - 1 ≤ 3 * (M - 1) by omega)
  have hmne : ((M - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show M - 1 ≠ 0 by omega)
  have hlogle := Real.log_le_log hargpos hargle
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hmne] at hlogle
  have hlarge := hK (M - 1) (by omega)
  have hratio : Real.log ((2 * M - 1 : ℕ) : ℝ) ≤
      (6 / 5 : ℝ) * Real.log ((M - 1 : ℕ) : ℝ) := by linarith
  have hlogM : Real.log (M : ℝ) ≤ (6 / 5 : ℝ) * Real.log ((M - 1 : ℕ) : ℝ) := by
    have hcomp := Real.log_le_log (show (0 : ℝ) < M by exact_mod_cast hMpos)
      (show (M : ℝ) ≤ ((2 * M - 1 : ℕ) : ℝ) by
        exact_mod_cast (show M ≤ 2 * M - 1 by omega))
    exact hcomp.trans hratio
  have hmul := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 11 * c / 10 by positivity)
  have hmulM := mul_le_mul_of_nonneg_left hlogM (show 0 ≤ c / 5 by positivity)
  have hfirst := (hN (M - 1) (by omega)).1
  have hsecond := (hN (2 * M - 1) (by omega)).2
  have hnat := sumRep_block_end_le_cross_and_removed A M hMpos
  have hreal : 2 * (sumRep A (M - 1) : ℝ) ≤
      (sumRep A (2 * M - 1) : ℝ) + 2 * (removedFirstBlockDigits A M).card := by
    exact_mod_cast hnat
  nlinarith

/-- At the start of block `i+1`, every cross-representation of `M` by a
first-block digit and an `i`th-block digit gives two distinct ordinary
representations.  This is the frozen-prefix reflection test. -/
theorem sumRep_block_start_ge_twice_cross (A : Set ℕ) (M i : ℕ)
    (hi : 0 < i) :
    2 * (crossRepresentations (ordinaryBlock A M 0) (ordinaryBlock A M i) M).card ≤
      sumRep A ((i + 1) * M) := by
  classical
  let s := representations A ((i + 1) * M)
  let t := crossRepresentations (ordinaryBlock A M 0) (ordinaryBlock A M i) M
  let P := t.product (Finset.univ : Finset Bool)
  have him : M ≤ i * M := by
    simpa using Nat.mul_le_mul_right M hi
  have hcard : P.card ≤ s.card := by
    apply Finset.card_le_card_of_injOn
      (fun q : (ℕ × ℕ) × Bool ↦
        if q.2 then (i * M + q.1.2, q.1.1) else (q.1.1, i * M + q.1.2))
    · rintro ⟨⟨a, b⟩, z⟩ hq
      simp only [Finset.mem_coe, P, Finset.product_eq_sprod, Finset.mem_product,
        Finset.mem_univ, and_true, t, mem_crossRepresentations, ordinaryBlock,
        Set.mem_ofPred_eq, Nat.zero_mul, Nat.zero_add] at hq
      simp only [Finset.mem_coe, s, mem_representations]
      rcases hq with ⟨hab, ⟨haM, ha⟩, ⟨hbM, hb⟩⟩
      cases z
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ha, hb⟩
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      · simp only [↓reduceIte]
        refine ⟨?_, hb, ha⟩
        simp only [Nat.add_mul, Nat.one_mul]
        omega
    · rintro ⟨⟨a, b⟩, z⟩ hq ⟨⟨d, e⟩, w⟩ hr heq
      simp only [Finset.mem_coe, P, Finset.product_eq_sprod, Finset.mem_product,
        Finset.mem_univ, and_true, t, mem_crossRepresentations, ordinaryBlock,
        Set.mem_ofPred_eq, Nat.zero_mul, Nat.zero_add] at hq hr
      rcases hq with ⟨hab, ⟨haM, ha⟩, ⟨hbM, hb⟩⟩
      rcases hr with ⟨hde, ⟨hdM, hd⟩, ⟨heM, he⟩⟩
      cases z <;> cases w <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true] at heq ⊢
      · constructor <;> omega
      · omega
      · omega
      · constructor <;> omega
  have hf : P.card = 2 * t.card := by simp [P, Finset.card_product, Nat.mul_comm]
  have hs : s.card = sumRep A ((i + 1) * M) := card_representations A _
  rw [hf, hs] at hcard
  exact hcard

/-- The prefix below a modulus, as a finite set. -/
noncomputable def prefixDigits (A : Set ℕ) (M : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range M).filter (fun a ↦ a ∈ A)

@[simp] theorem mem_prefixDigits (A : Set ℕ) (M a : ℕ) :
    a ∈ prefixDigits A M ↔ a < M ∧ a ∈ A := by
  classical
  simp [prefixDigits]

/-- Ordered sums in the cyclic group with the indicated modulus. -/
noncomputable def cyclicRepresentations (B : Finset ℕ) (M t : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (B.product B).filter (fun p ↦ (p.1 + p.2) % M = t)

/-- Summing all cyclic representation counts counts every ordered pair once. -/
theorem sum_card_cyclicRepresentations (B : Finset ℕ) (M : ℕ) (hM : 0 < M) :
    (∑ t ∈ Finset.range M, (cyclicRepresentations B M t).card) = B.card ^ 2 := by
  classical
  let P := B.product B
  calc
    (∑ t ∈ Finset.range M, (cyclicRepresentations B M t).card) =
        (P.filter (fun p ↦ (p.1 + p.2) % M ∈ Finset.range M)).card := by
          simpa only [P, cyclicRepresentations] using
            (Finset.sum_card_fiberwise_eq_card_filter P (Finset.range M)
              (fun p : ℕ × ℕ ↦ (p.1 + p.2) % M))
    _ = P.card := by
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      exact and_iff_left (Nat.mod_lt _ hM)
    _ = B.card ^ 2 := by simp [P, Finset.card_product, pow_two]

/-- At the final residue there can be no wrap around from two prefix digits. -/
theorem cyclic_prefix_last_eq_sumRep (A : Set ℕ) (M : ℕ) (hM : 0 < M) :
    (cyclicRepresentations (prefixDigits A M) M (M - 1)).card = sumRep A (M - 1) := by
  classical
  rw [← card_representations]
  congr 1
  ext ⟨a, b⟩
  simp only [cyclicRepresentations, Finset.mem_filter, Finset.product_eq_sprod,
    Finset.mem_product, mem_prefixDigits, mem_representations]
  constructor
  · rintro ⟨⟨⟨haM, ha⟩, hbM, hb⟩, hmod⟩
    have hsum : a + b = M - 1 := by
      by_cases hlt : a + b < M
      · simpa only [Nat.mod_eq_of_lt hlt] using hmod
      · have hge : M ≤ a + b := by omega
        have hlt' : a + b - M < M := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt'] at hmod
        omega
    exact ⟨hsum, ha, hb⟩
  · rintro ⟨hsum, ha, hb⟩
    refine ⟨⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩, ?_⟩
    rw [hsum, Nat.mod_eq_of_lt (show M - 1 < M by omega)]

end Erdos66
