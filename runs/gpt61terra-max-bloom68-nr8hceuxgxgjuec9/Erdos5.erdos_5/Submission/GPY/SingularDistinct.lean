import Submission.GPY.SingularBoxes

/-!
# Removing repeated coordinates from a fixed-period mean

For a fixed tuple length, the proportion of non-injective tuples in an
`H`-box tends to zero.  Consequently any fixed periodic real-valued function
has the same asymptotic mean when averaged over distinct tuples.  In
particular, a fixed finite singular-series product has mean 1 over distinct
tuples.

This still leaves the infinite-prime tail in Gallagher's theorem.
-/

open Finset Filter Asymptotics
open scoped BigOperators Topology

namespace GPY.SingularDistinct

open GPY.SingularBoxes

/-- Ordered tuples of pairwise distinct elements in `[0,H)`. -/
noncomputable def distinctTuples (H k : ℕ) : Finset (Fin k → Fin H) :=
  Finset.univ.filter Function.Injective

/-- The complementary tuples with a repeated coordinate. -/
noncomputable def repeatedTuples (H k : ℕ) : Finset (Fin k → Fin H) :=
  Finset.univ.filter (fun x => ¬ Function.Injective x)

/-- There are exactly `H` falling factorial `k` distinct ordered tuples. -/
theorem card_distinctTuples (H k : ℕ) :
    (distinctTuples H k).card = H.descFactorial k := by
  classical
  have he := Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin H))
  simpa [distinctTuples, Fintype.card_subtype] using he

/-- Distinct and repeated tuples partition the box. -/
theorem card_partition (H k : ℕ) :
    (distinctTuples H k).card + (repeatedTuples H k).card = H ^ k := by
  classical
  simpa [distinctTuples, repeatedTuples, Fintype.card_fun] using
    (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k → Fin H))) Function.Injective)

/-- The proportion of injective tuples tends to one. -/
theorem tendsto_distinct_fraction (k : ℕ) :
    Tendsto (fun H : ℕ => ((distinctTuples H k).card : ℝ) / (H : ℝ) ^ k)
      atTop (𝓝 1) := by
  have hz : ∀ᶠ H : ℕ in atTop, (H : ℝ) ^ k ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with H hH
    exact pow_ne_zero k (by exact_mod_cast (show H ≠ 0 by omega))
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hz).mp (isEquivalent_descFactorial k)
  change Tendsto (fun H : ℕ => (H.descFactorial k : ℝ) / (H : ℝ) ^ k) atTop (𝓝 1) at h
  simpa only [card_distinctTuples] using h

/-- The proportion of tuples with a repeated coordinate tends to zero. -/
theorem tendsto_repeated_fraction (k : ℕ) :
    Tendsto (fun H : ℕ => ((repeatedTuples H k).card : ℝ) / (H : ℝ) ^ k)
      atTop (𝓝 0) := by
  have hd := tendsto_distinct_fraction k
  have hlim : Tendsto (fun H : ℕ =>
      1 - ((distinctTuples H k).card : ℝ) / (H : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hd)
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with H hH
  have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have hp : (H : ℝ) ^ k ≠ 0 := pow_ne_zero k hH0
  have hc : ((distinctTuples H k).card : ℝ) + ((repeatedTuples H k).card : ℝ) =
      (H : ℝ) ^ k := by exact_mod_cast (card_partition H k)
  field_simp
  linarith

/-- The normalized contribution from repeated tuples tends to zero for any
fixed function of residues.  The function is bounded automatically because
its residue domain is finite. -/
theorem tendsto_repeated_contribution {q : ℕ} (hq : 0 < q) (k : ℕ)
    (F : (Fin k → Fin q) → ℝ) :
    Tendsto (fun H : ℕ =>
      (∑ x ∈ repeatedTuples H k, F (reduceTuple hq x)) / (H : ℝ) ^ k)
      atTop (𝓝 0) := by
  classical
  let C : ℝ := ∑ y : Fin k → Fin q, |F y|
  have hF (y : Fin k → Fin q) : |F y| ≤ C := by
    exact Finset.single_le_sum (f := fun y : Fin k → Fin q => |F y|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
  have hs (H : ℕ) :
      |∑ x ∈ repeatedTuples H k, F (reduceTuple hq x)| ≤
        ((repeatedTuples H k).card : ℝ) * C := by
    calc
      _ ≤ ∑ x ∈ repeatedTuples H k, |F (reduceTuple hq x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ repeatedTuples H k, C := Finset.sum_le_sum (fun x _ => hF _)
      _ = _ := by simp
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  apply squeeze_zero (fun H => abs_nonneg _)
    (fun H => ?_) (by simpa using (tendsto_repeated_fraction k).const_mul C)
  have hp : |(H : ℝ) ^ k| = (H : ℝ) ^ k :=
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg H) k)
  rw [abs_div, hp]
  have hb := div_le_div_of_nonneg_right (hs H) (pow_nonneg (Nat.cast_nonneg H) k)
  simpa [mul_div_assoc, mul_comm] using hb

/-- Removing repeated coordinates does not change the limiting mean of any
fixed function of residues. -/
theorem tendsto_distinct_mean_box {q : ℕ} (hq : 0 < q) (k : ℕ)
    (F : (Fin k → Fin q) → ℝ) :
    Tendsto (fun H : ℕ =>
      (∑ x ∈ distinctTuples H k, F (reduceTuple hq x)) / (H : ℝ) ^ k)
        atTop (𝓝 ((∑ y : Fin k → Fin q, F y) / (q : ℝ) ^ k)) := by
  classical
  have hall := tendsto_mean_box hq k F
  have hbad := tendsto_repeated_contribution hq k F
  have hlim := hall.sub hbad
  simp only [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [] with H
  have hsplit :
      (∑ x ∈ distinctTuples H k, F (reduceTuple hq x)) +
        (∑ x ∈ repeatedTuples H k, F (reduceTuple hq x)) =
          ∑ x : Fin k → Fin H, F (reduceTuple hq x) := by
    simpa [distinctTuples, repeatedTuples] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective
        (fun x : Fin k → Fin H => F (reduceTuple hq x)))
  rw [← hsplit, add_div]
  ring

/-- The Gallagher finite-prime-cutoff mean, now over distinct tuples in
arbitrary growing boxes.  This is still not the full infinite singular series. -/
theorem tendsto_distinct_finiteEulerProduct_mean
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j))) (k : ℕ) :
    Tendsto (fun H : ℕ =>
      (∑ x ∈ distinctTuples H k, finiteEulerProduct q hq k H x) / (H : ℝ) ^ k)
        atTop (𝓝 1) := by
  classical
  let Q : ℕ := ∏ i, q i
  have hQ : 0 < Q := Finset.prod_pos (by intro i hi; have := hq i; omega)
  let F : (Fin k → Fin Q) → ℝ := finiteEulerProduct q hq k Q
  have hmean : (∑ y : Fin k → Fin Q, F y) / (Q : ℝ) ^ k = 1 := by
    simpa [Q, F, finiteEulerProduct] using
      GPY.SingularCRT.complete_period_factor_mean q hq hpair k
  have hlim := tendsto_distinct_mean_box hQ k F
  rw [hmean] at hlim
  apply hlim.congr'
  filter_upwards [] with H
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  exact (finiteEulerProduct_reduce q hq k H x).symm

#print axioms card_distinctTuples
#print axioms card_partition
#print axioms tendsto_distinct_fraction
#print axioms tendsto_repeated_fraction
#print axioms tendsto_repeated_contribution
#print axioms tendsto_distinct_mean_box
#print axioms tendsto_distinct_finiteEulerProduct_mean

end GPY.SingularDistinct
