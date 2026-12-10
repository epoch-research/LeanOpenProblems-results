import Submission.Order

/-! The distribution of the set preceding a marker in a uniform random order. -/

namespace ES548

open Finset

/-- Probability that a particular `k`-element subset of an `n`-element set precedes
    the marker: order the two sides of the marker independently. -/
private def markerWeight (n k : ℕ) : ℚ :=
  (k.factorial : ℚ) * ((n - k).factorial : ℚ) / ((n + 1).factorial : ℚ)

private lemma markerWeight_symm {n k : ℕ} (hk : k ≤ n) :
    markerWeight n (n - k) = markerWeight n k := by
  simp only [markerWeight, Nat.sub_sub_self hk, mul_comm]

private lemma markerWeight_top (n : ℕ) :
    ((n : ℚ) + 1) * markerWeight n n = 1 := by
  simp only [markerWeight, Nat.sub_self, Nat.factorial_zero, mul_one,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private lemma markerWeight_step {n k : ℕ} (hk : k < n) :
    ((n : ℚ) + 1) * markerWeight n k = ((n - k : ℕ) : ℚ) * markerWeight (n - 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hd : m + 1 - k = (m - k) + 1 := by omega
  simp only [markerWeight, Nat.succ_eq_add_one, Nat.add_sub_cancel, hd, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

variable {V : Type*}

private def markerAvg (X : Finset V) (f : Finset V → ℚ) : ℚ :=
  ∑ I ∈ X.powerset, markerWeight X.card I.card * f I

variable [DecidableEq V]

/-- An inner index `I` occurs once for each choice of erased element in `X \ I`. -/
private lemma sum_erased_powersets (X : Finset V) (g : Finset V → ℚ) :
    ∑ v ∈ X, ∑ I ∈ (X.erase v).powerset, g I =
      ∑ I ∈ X.powerset, ((X.card - I.card : ℕ) : ℚ) * g I := by
  have hf (v : V) : (X.erase v).powerset = X.powerset.filter (fun I => v ∉ I) := by
    ext I
    simp only [mem_powerset, subset_erase, mem_filter]
  simp_rw [hf, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro I hI
  rw [← sum_filter, ← sdiff_eq_filter, sum_const, nsmul_eq_mul,
    card_sdiff_of_subset (mem_powerset.mp hI)]

private lemma markerAvg_last (X : Finset V) (f : Finset V → ℚ) :
    ((X.card : ℚ) + 1) * markerAvg X f = f X + ∑ v ∈ X, markerAvg (X.erase v) f := by
  have he (v : V) (hv : v ∈ X) : markerAvg (X.erase v) f =
      ∑ I ∈ (X.erase v).powerset, markerWeight (X.card - 1) I.card * f I := by
    rw [markerAvg, card_erase_of_mem hv]
  rw [sum_congr rfl he, sum_erased_powersets]
  calc
    _ = ∑ I ∈ X.powerset, ((if I = X then f I else 0) +
        ((X.card - I.card : ℕ) : ℚ) * (markerWeight (X.card - 1) I.card * f I)) := by
      rw [markerAvg, mul_sum]
      apply sum_congr rfl
      intro I hI
      by_cases h : I = X
      · subst I
        simp [← mul_assoc, markerWeight_top]
      · have hlt : I.card < X.card :=
          card_lt_card (ssubset_of_subset_of_ne (mem_powerset.mp hI) h)
        rw [if_neg h, zero_add, ← mul_assoc, markerWeight_step hlt, mul_assoc]
    _ = _ := by rw [sum_add_distrib, sum_ite_eq', if_pos (mem_powerset_self X)]

private lemma markerAvg_const (X : Finset V) (c : ℚ) : markerAvg X (fun _ => c) = c := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    have h := markerAvg_last X (fun _ => c)
    have he (v : V) (hv : v ∈ X) : markerAvg (X.erase v) (fun _ => c) = c :=
      ih _ (erase_ssubset hv)
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul] at h
    exact mul_left_cancel₀ (by positivity : (X.card : ℚ) + 1 ≠ 0) (h.trans (by ring))

private lemma markerAvg_reverse (X : Finset V) (f : Finset V → ℚ) :
    markerAvg X (fun I => f (X \ I)) = markerAvg X f := by
  have hm (I : Finset V) (_ : I ∈ X.powerset) : X \ I ∈ X.powerset :=
    mem_powerset.mpr sdiff_subset
  have hi (I : Finset V) (hI : I ∈ X.powerset) : X \ (X \ I) = I :=
    Finset.sdiff_sdiff_eq_self (mem_powerset.mp hI)
  unfold markerAvg
  refine sum_nbij' (X \ ·) (X \ ·) hm hm hi hi ?_
  intro I hI
  have hsub := mem_powerset.mp hI
  simp only [card_sdiff_of_subset hsub, markerWeight_symm (card_le_card hsub)]

/-- Average a function on the predecessors of a distinguished marker in an order of `X`
    together with the marker. -/
noncomputable def markerMean (V : Type*) [DecidableEq V] : OrderMean V where
  avg := markerAvg
  mono X f g h := by
    apply sum_le_sum
    intro I hI
    exact mul_le_mul_of_nonneg_left (h I (mem_powerset.mp hI)) (by unfold markerWeight; positivity)
  const := markerAvg_const
  add X f g := by simp only [markerAvg, mul_add, sum_add_distrib]
  reverse := markerAvg_reverse
  last := markerAvg_last

end ES548
