import Submission.GPY.CollisionDivisors

/-!
# Uniform counting of pairwise congruences in growing boxes

For two different coordinates of a `k`-tuple in `[0,H)`, the proportion
whose difference is divisible by `m` is at most `1/m + 1/H`.  The proof is
finite and does not invoke any prime distribution theorem.
-/

open Filter Real Finset
open scoped Topology BigOperators

namespace GPY.CollisionCounting

open GPY.SingularBoxes GPY.SingularCollision

/-- One residue class occurs at most `H/m + 1` times in `[0,H)`. -/
theorem residueCount_le (H m a : ℕ) (hm : 0 < m) :
    (residueCount H m a : ℝ) ≤ (H : ℝ) / (m : ℝ) + 1 := by
  have hn : residueCount H m a ≤ H / m + 1 := by
    rw [residueCount_eq H hm a]
    split_ifs <;> omega
  have hr : (residueCount H m a : ℝ) ≤ ((H / m : ℕ) : ℝ) + 1 := by exact_mod_cast hn
  have hd : ((H / m : ℕ) : ℝ) ≤ (H : ℝ) / (m : ℝ) := Nat.cast_div_le
  linarith

/-- For a fixed coordinate, the number of possible partners congruent to it
is at most `H/m + 1`. -/
theorem pair_count_for_one_le (H m : ℕ) (hm : 0 < m) (a : Fin H) :
    (∑ b : Fin H, if m ∣ Nat.dist a.val b.val then (1 : ℝ) else 0) ≤
      (H : ℝ) / (m : ℝ) + 1 := by
  classical
  have heq : (∑ b : Fin H, if m ∣ Nat.dist a.val b.val then (1 : ℝ) else 0) =
      (residueCount H m ((reduce hm a).val) : ℝ) := by
    rw [← sum_indicator_reduce H hm (reduce hm a)]
    apply Finset.sum_congr rfl
    intro b hb
    have hiff : m ∣ Nat.dist a.val b.val ↔ reduce hm b = reduce hm a := by
      rw [← modEq_iff_dvd_dist]
      simp [Nat.ModEq, reduce, Fin.ext_iff, eq_comm]
    simp only [hiff]
  rw [heq]
  exact residueCount_le H m _ hm

/-- The total ordered-pair congruence count has the expected elementary
upper bound, uniformly in the modulus. -/
theorem pair_count_le (H m : ℕ) (hm : 0 < m) :
    (∑ a : Fin H, ∑ b : Fin H,
      if m ∣ Nat.dist a.val b.val then (1 : ℝ) else 0) ≤
      (H : ℝ) * ((H : ℝ) / (m : ℝ) + 1) := by
  classical
  calc
    _ ≤ ∑ _a : Fin H, ((H : ℝ) / (m : ℝ) + 1) :=
      Finset.sum_le_sum (fun a ha => pair_count_for_one_le H m hm a)
    _ = _ := by simp; ring

/-- Splitting off two different tuple coordinates factors any double sum
into an ordinary pair sum times the number of choices for the remaining
coordinates. -/
theorem tuple_pair_sum_le (H k m : ℕ) (i j : Fin k) (hij : i ≠ j) (hm : 0 < m) :
    (∑ x : Fin k → Fin H,
      if m ∣ Nat.dist (x i).val (x j).val then (1 : ℝ) else 0) ≤
      (H : ℝ) ^ k * (1 / (m : ℝ) + 1 / (H : ℝ)) := by
  classical
  by_cases hH : H = 0
  · subst H
    have hk : 0 < k := by have := i.isLt; omega
    have hpow : (0 : ℝ) ^ k = 0 := zero_pow hk.ne'
    have hs : (∑ x : Fin k → Fin 0,
        if m ∣ Nat.dist (x i).val (x j).val then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      exact Fin.elim0 (x i)
    simp [hs, hpow]
  · have hHp : (0 : ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero hH
    let I := {t : Fin k // t ≠ i}
    let j' : I := ⟨j, Ne.symm hij⟩
    let J := {t : I // t ≠ j'}
    let R := J → Fin H
    let e1 := Equiv.piSplitAt i (fun _ : Fin k => Fin H)
    let e2 := Equiv.piSplitAt j' (fun _ : I => Fin H)
    let e : (Fin k → Fin H) ≃ (Fin H × (Fin H × R)) :=
      e1.trans (Equiv.prodCongr (Equiv.refl (Fin H)) e2)
    let F : (Fin H × (Fin H × R)) → ℝ := fun z =>
      if m ∣ Nat.dist z.1.val z.2.1.val then 1 else 0
    have hsum : (∑ x : Fin k → Fin H,
        if m ∣ Nat.dist (x i).val (x j).val then (1 : ℝ) else 0) =
        (∑ a : Fin H, ∑ b : Fin H,
          if m ∣ Nat.dist a.val b.val then (1 : ℝ) else 0) * (Fintype.card R : ℝ) := by
      calc
        _ = ∑ z : Fin H × (Fin H × R), F z := by
          calc
            _ = ∑ x : Fin k → Fin H, F (e x) := by
              apply Finset.sum_congr rfl
              intro x hx
              rfl
            _ = _ := e.sum_comp F
        _ = _ := by
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type]
          dsimp [F]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro b hb
          by_cases h : m ∣ Nat.dist a.val b.val <;> simp [h]
    have hc : H ^ k = H * (H * Fintype.card R) := by
      have he := Fintype.card_congr e
      simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod] using he
    have hcR : (H : ℝ) ^ k = (H : ℝ) * ((H : ℝ) * (Fintype.card R : ℝ)) := by
      exact_mod_cast hc
    have hcnt : (0 : ℝ) ≤ Fintype.card R := Nat.cast_nonneg _
    have hb := mul_le_mul_of_nonneg_right (pair_count_le H m hm) hcnt
    rw [hsum]
    calc
      _ ≤ ((H : ℝ) * ((H : ℝ) / (m : ℝ) + 1)) * (Fintype.card R : ℝ) := hb
      _ = (H : ℝ) ^ k * (1 / (m : ℝ) + 1 / (H : ℝ)) := by
        rw [hcR]
        field_simp
        <;> ring

/-- Normalized form of the pair-congruence bound. -/
theorem tuple_pair_fraction_le (H k m : ℕ) (i j : Fin k) (hij : i ≠ j)
    (hm : 0 < m) (hH : 0 < H) :
    (∑ x : Fin k → Fin H,
      if m ∣ Nat.dist (x i).val (x j).val then (1 : ℝ) else 0) / (H : ℝ) ^ k ≤
      1 / (m : ℝ) + 1 / (H : ℝ) := by
  have hp : (0 : ℝ) < (H : ℝ) ^ k := pow_pos (by exact_mod_cast hH) _
  apply (div_le_iff₀ hp).2
  simpa [mul_comm] using tuple_pair_sum_le H k m i j hij hm

#print axioms residueCount_le
#print axioms pair_count_for_one_le
#print axioms pair_count_le
#print axioms tuple_pair_sum_le
#print axioms tuple_pair_fraction_le

end GPY.CollisionCounting
