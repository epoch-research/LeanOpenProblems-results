import Submission.Proof.BrunDefs

/-! # Bonferroni bounds for a block of primes

Exchanging the subset sum with the sum over interval points leaves, at each point,
a truncated alternating sum over the subsets of the primes hitting that point.
-/

namespace Erdos970.Research.Brun

open Finset

private def hits (P : Finset ℕ) (x : ℤ) : Finset ℕ := P.filter (· ∣ x.natAbs)

private noncomputable def cutWeight (H : Finset ℕ) (u : ℕ) : ℝ :=
  ∑ A ∈ cut H u, (-1 : ℝ) ^ A.card

/-- For a nonempty hit list the truncated sum is a single signed binomial coefficient. -/
private theorem cutWeight_succ {H : Finset ℕ} {n : ℕ} (hH : H.card = n + 1) (u : ℕ) :
    cutWeight H u = (-1 : ℝ) ^ u * n.choose u := by
  calc
    cutWeight H u = ∑ k ∈ range (u + 1), (-1 : ℝ) ^ k * (n + 1).choose k := by
      simpa only [cutWeight, cut, mem_range_succ_iff, ← powersetCard_eq_filter,
        sum_const, card_powersetCard, nsmul_eq_mul', hH] using
        (sum_fiberwise_eq_sum_filter' H.powerset (range (u + 1)) card (fun k => (-1 : ℝ) ^ k)).symm
    _ = _ := by exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := u))

private theorem cutWeight_bracket (H : Finset ℕ) (t : ℕ) :
    cutWeight H (2*t+1) ≤ (if H = ∅ then 1 else 0) ∧
      (if H = ∅ then 1 else 0) ≤ cutWeight H (2*t) := by
  cases h : H.card with
  | zero => simp [card_eq_zero.mp h, cutWeight, cut, sum_filter]
  | succ n =>
    have hne : H ≠ ∅ := fun he => by simp [he] at h
    rw [if_neg hne, cutWeight_succ h, cutWeight_succ h, pow_succ, (even_two_mul t).neg_one_pow]
    simp

/-- On the `d`-row surviving `s`, membership in the `d * denom A`-row means that
all the primes of `A` hit. The reverse inclusion uses both kinds of coprimality. -/
private theorem liv_mul_denom {s P A : Finset ℕ} {d : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hdP : ∀ p ∈ P, d.Coprime p) (hA : A ⊆ P) (a : ℤ) (m : ℕ) :
    liv s (d * denom A) a m = (liv s d a m).filter (fun x => A ⊆ hits P x) := by
  ext x
  simp only [liv, mem_filter]
  constructor
  · rintro ⟨hx, hm, hs⟩
    have hprod : denom A ∣ x.natAbs := (dvd_mul_left _ _).trans hm
    exact ⟨⟨hx, (dvd_mul_right _ _).trans hm, hs⟩, fun p hp =>
      mem_filter.mpr ⟨hA hp, (dvd_prod_of_mem id hp).trans hprod⟩⟩
  · rintro ⟨⟨hx, hdx, hs⟩, hh⟩
    have hc : d.Coprime (denom A) := Nat.Coprime.prod_right (fun p hp => hdP p (hA hp))
    refine ⟨hx, hc.mul_dvd_of_dvd_of_dvd hdx ?_, hs⟩
    exact prod_primes_dvd x.natAbs (fun p hp => (hP p (hA hp)).prime)
      (fun p hp => (mem_filter.mp (hh hp)).2)

private theorem filter_cut_hits (P : Finset ℕ) (u : ℕ) (x : ℤ) :
    (cut P u).filter (fun A => A ⊆ hits P x) = cut (hits P x) u := by
  ext A
  simp only [cut, mem_filter, mem_powerset]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun ⟨h, hc⟩ => ⟨⟨h.trans (filter_subset _ _), hc⟩, h⟩⟩

private theorem altCount_eq_sum {P : Finset ℕ} {d : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hdP : ∀ p ∈ P, d.Coprime p) (s : Finset ℕ) (u : ℕ) (a : ℤ) (m : ℕ) :
    altCount s P u d a m = ∑ x ∈ liv s d a m, cutWeight (hits P x) u := by
  classical
  unfold altCount
  calc
    _ = ∑ A ∈ cut P u, ∑ x ∈ liv s d a m, if A ⊆ hits P x then (-1 : ℝ) ^ A.card else 0 := by
      refine sum_congr rfl fun A hA => ?_
      have hAP := mem_powerset.mp (mem_filter.mp hA).1
      rw [liv_mul_denom hP hdP hAP, natCast_card_filter, mul_sum]
      simp only [mul_ite, mul_one, mul_zero]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [cutWeight, ← filter_cut_hits, sum_filter]

private theorem liv_union_card (s P : Finset ℕ) (d : ℕ) (a : ℤ) (m : ℕ) :
    ((liv (s ∪ P) d a m).card : ℝ) = ∑ x ∈ liv s d a m, if hits P x = ∅ then 1 else 0 := by
  have h : liv (s ∪ P) d a m = (liv s d a m).filter (fun x => hits P x = ∅) := by
    ext x
    simp only [liv, mem_filter, forall_mem_union, hits, filter_eq_empty_iff, and_assoc]
  rw [h, natCast_card_filter]

-- Disjointness and positivity are part of the block interface; the pointwise proof
-- in fact only needs primality and the row's coprimality to the block.
set_option linter.unusedVariables false in
/-- Odd truncation gives a lower bound, and even truncation an upper bound, for the
number of surviving points after sieving by `P`. -/
theorem block_bracket {s P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hdis : Disjoint s P)
    (d t : ℕ) (hd : 0 < d) (hdP : ∀ p ∈ P, d.Coprime p) (a : ℤ) (m : ℕ) :
    altCount s P (2*t+1) d a m ≤ ((liv (s ∪ P) d a m).card : ℝ) ∧
      ((liv (s ∪ P) d a m).card : ℝ) ≤ altCount s P (2*t) d a m := by
  simp only [altCount_eq_sum hP hdP, liv_union_card]
  exact ⟨sum_le_sum fun x _ => (cutWeight_bracket (hits P x) t).1,
    sum_le_sum fun x _ => (cutWeight_bracket (hits P x) t).2⟩

/-- Before sieving, counting multiples costs at most one point of boundary error. -/
theorem approx_empty : Approx ∅ 0 1 := by
  intro d hd _ a m
  suffices h : |((liv ∅ d a m).card : ℚ) - m / (d : ℚ)| ≤ 1 by
    simpa [vol] using (Rat.cast_le (K := ℝ)).mpr h
  have hset : liv ∅ d a m = (Ico a (a + m)).filter (fun x => (d : ℤ) ∣ x) := by
    ext x
    simp [liv, ← Int.natAbs_dvd_natAbs]
  rw [hset]
  have hcard := Int.Ico_filter_dvd_card a (a + m) (r := (d : ℤ)) (by exact_mod_cast hd)
  have hn : (a : ℚ) / d ≤ ((a + m : ℤ) : ℚ) / d := by push_cast; gcongr; simp
  simp only [Int.cast_natCast] at hcard
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono hn))] at hcard
  have hc := congrArg (fun z : ℤ => (z : ℚ)) hcard
  push_cast at hc
  rw [hc, abs_le]
  have h1 := Int.le_ceil ((a : ℚ) / d)
  have h2 := Int.ceil_lt_add_one ((a : ℚ) / d)
  have h3 := Int.le_ceil (((a : ℚ) + m) / d)
  have h4 := Int.ceil_lt_add_one (((a : ℚ) + m) / d)
  constructor <;> linarith [add_div (a : ℚ) m d]

/-- A sieve by `s.card` distinct primes retains volume at least `1 / (s.card + 1)`. -/
theorem vol_card_lower (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    1 / (s.card + 1 : ℝ) ≤ vol s := by
  induction s using Finset.induction_on_max with
  | empty => simp [vol]
  | insert p s hlt ih =>
    have hp : p.Prime := hs _ (mem_insert_self ..)
    have hps : p ∉ s := fun h => (lt_irrefl _) (hlt p h)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs _ (mem_insert_of_mem hq)
    -- All earlier primes lie in [2,p), so p is at least s.card + 2.
    have hsub : s ⊆ Ico 2 p := fun q hq => mem_Ico.mpr ⟨(hs' _ hq).two_le, hlt _ hq⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have hcard' : (s.card : ℝ) + 2 ≤ p := by
      exact_mod_cast (show s.card + 2 ≤ p by have := hp.two_le; omega)
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hfac : (s.card + 1 : ℝ) / (s.card + 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
      have hsc : (0 : ℝ) < s.card + 2 := by positivity
      rw [← one_div, le_sub_iff_add_le, div_add_div _ _ hsc.ne' hpR.ne',
        div_le_iff₀ (mul_pos hsc hpR)]
      linarith
    rw [show vol (insert p s) = (1 - (p : ℝ)⁻¹) * vol s from prod_insert hps,
      card_insert_of_notMem hps, Nat.cast_add_one]
    calc
      1 / ((s.card : ℝ) + 1 + 1) = ((s.card + 1 : ℝ) / (s.card + 2 : ℝ)) *
          (1 / (s.card + 1 : ℝ)) := by field_simp; ring
      _ ≤ _ := mul_le_mul hfac (ih hs') (by positivity) ((by positivity : (0 : ℝ) ≤
        (s.card + 1 : ℝ) / (s.card + 2 : ℝ)).trans hfac)

end Erdos970.Research.Brun
