import Submission.VW.Defs

/-!
# The fair-bit tail estimate for a word

There is one independent sign per *cell*, not per visit. We factor a finite
sum over bit assignments, and use `cosh u ≤ exp (u²/2)` on each factor.
-/

namespace VW.Guard

open Finset

/-- Unnormalized exponential Markov bound for independent fair signs. -/
private theorem sign_tail {V : Type*} [Fintype V] [DecidableEq V] (a : V → ℝ) (z : Bool) (d : ℝ) :
    ((univ.filter fun f : V → Bool ↦
      d ≤ ∑ v, if f v = z then -a v else a v).card : ℝ) ≤
    Real.exp ((∑ v, (a v)^2/2) - d) * Fintype.card (V → Bool) := by
  let S (f : V → Bool) := ∑ v, if f v = z then -a v else a v
  let B := univ.filter fun f ↦ d ≤ S f
  have hfactor (v : V) : (∑ b : Bool, Real.exp (if b = z then -a v else a v)) ≤
      2 * Real.exp ((a v)^2/2) := by
    have h := Real.cosh_le_exp_half_sq (a v)
    rw [Real.cosh_eq] at h
    cases z <;> simp only [Fintype.sum_bool, reduceCtorEq, if_false, if_true] <;> linarith
  have hmgf : (∑ f, Real.exp (S f)) ≤ Real.exp (∑ v, (a v)^2/2) * Fintype.card (V → Bool) := calc
    _ = ∑ f : V → Bool, ∏ v, Real.exp (if f v = z then -a v else a v) := by simp [S, Real.exp_sum]
    _ = ∏ v, ∑ b : Bool, Real.exp (if b = z then -a v else a v) :=
      (Fintype.prod_sum (fun (v : V) (b : Bool) ↦ Real.exp (if b = z then -a v else a v))).symm
    _ ≤ ∏ v, (2 * Real.exp ((a v)^2/2)) :=
      prod_le_prod (fun _ _ ↦ sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun v _ ↦ hfactor v
    _ = _ := by simp [prod_mul_distrib, Real.exp_sum, mul_comm]
  change (B.card : ℝ) ≤ _
  rw [Real.exp_sub, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]
  calc
    (B.card : ℝ) * Real.exp d = ∑ _f ∈ B, Real.exp d := by simp
    _ ≤ ∑ f ∈ B, Real.exp (S f) := sum_le_sum fun f hf ↦ Real.exp_le_exp.mpr (mem_filter.mp hf).2
    _ ≤ ∑ f, Real.exp (S f) := sum_le_univ_sum_of_nonneg fun f ↦ (Real.exp_pos _).le
    _ ≤ _ := hmgf

/-- Number of visits to a cell in an injective word. -/
theorem occ_le_one_of_injective {V : Type*} {k : ℕ} {w : Fin k → V}
    (hinj : Function.Injective w) (x : V) : occ w x ≤ 1 := by
  classical
  unfold occ
  exact card_le_one.mpr fun _ ht _ hu ↦ hinj ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)

/-- A one-sided bad event: `z` has fewer than a third of the visits. -/
noncomputable def badBit {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (w : Fin k → V) (z : Bool) :
    Finset (V → Bool) :=
  univ.filter fun f ↦ 3 * (univ.filter fun t ↦ f (w t) = z).card < k

/-- One-sided weighted Hoeffding estimate. The sum-of-squares bound here is
`∑ a² ≤ (max a) * ∑ a`, applied after scaling the occurrence counts by `m/(8k)`. -/
theorem card_badBit_le {V : Type*} [Fintype V] [DecidableEq V] {k m : ℕ} (hk : 0 < k) (w : Fin k → V)
    (hocc : ∀ x, m * occ w x ≤ 2*k) (z : Bool) :
    ((badBit w z).card : ℝ) ≤ Real.exp (-(m : ℝ)/128) * Fintype.card (V → Bool) := by
  let c : ℝ := m / (8 * (k : ℝ))
  let a (x : V) := c * (occ w x : ℝ)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hck : c * k = (m : ℝ)/8 := by dsimp [c]; field_simp
  have hsum_occ (D : Finset V) : (∑ x ∈ D, (occ w x : ℝ)) =
      ((univ.filter fun t ↦ w t ∈ D).card : ℝ) := by
    exact_mod_cast (show (∑ x ∈ D, occ w x) = _ by
      unfold occ
      convert! sum_card_fiberwise_eq_card_filter univ D w)
  have hsum : (∑ x, a x) = (m : ℝ)/8 := by
    simpa [a, ← mul_sum, hsum_occ] using hck
  have ha (x : V) : a x ≤ 1/4 := by
    have h : (m : ℝ) * occ w x ≤ 2*k := by exact_mod_cast hocc x
    dsimp [a, c]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hsq : (∑ x, (a x)^2/2) ≤ (m : ℝ)/64 := calc
    _ ≤ ∑ x, (1/8 : ℝ) * a x := by
      apply sum_le_sum
      intro x _
      have hn : 0 ≤ a x := mul_nonneg hc (Nat.cast_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right (ha x) hn]
    _ = _ := by rw [← mul_sum, hsum]; ring
  let d := (m : ℝ)/32
  have hsub : badBit w z ⊆ univ.filter (fun f : V → Bool ↦
      d ≤ ∑ x, if f x = z then -a x else a x) := by
    intro f hf
    let n := (univ.filter fun t ↦ f (w t) = z).card
    have hn : 3*n < k := (mem_filter.mp hf).2
    have hn' : 3*(n : ℝ) ≤ k := by exact_mod_cast hn.le
    have hcolored : (∑ x ∈ univ.filter (fun x ↦ f x = z), a x) = c * n := by
      simp [a, ← mul_sum, hsum_occ, n]
    have heq : (∑ x, if f x = z then -a x else a x) = (m : ℝ)/8 - 2*(c*n) := calc
      _ = ∑ x, (a x - 2*(if f x = z then a x else 0)) := by
        apply sum_congr rfl
        intro x _
        split_ifs <;> ring
      _ = _ := by rw [sum_sub_distrib, hsum, ← mul_sum, ← sum_filter, hcolored]
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [heq]
    dsimp [d]
    nlinarith only [mul_le_mul_of_nonneg_left hn' hc, hck, Nat.cast_nonneg (α := ℝ) m]
  calc
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ _ := sign_tail a z d
    _ ≤ _ := by
      gcongr
      dsimp [d]
      linarith [Nat.cast_nonneg (α := ℝ) m]

/-- The bad event for a word takes the union over the two deficient colors. -/
noncomputable def badColorings {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (w : Fin k → V) :
    Finset (V → Bool) := univ.biUnion (badBit w)

theorem mem_badColorings {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {w : Fin k → V} {f : V → Bool} :
    f ∈ badColorings w ↔ ∃ z : Bool, 3 * (univ.filter fun t ↦ f (w t) = z).card < k := by
  simp only [badColorings, mem_biUnion, mem_univ, true_and, badBit, mem_filter]

theorem card_badColorings_le {V : Type*} [Fintype V] [DecidableEq V] {k m : ℕ} (hk : 0 < k) (w : Fin k → V)
    (hocc : ∀ x, m * occ w x ≤ 2*k) :
    ((badColorings w).card : ℝ) ≤ 2 * Real.exp (-(m : ℝ)/128) * Fintype.card (V → Bool) := calc
  _ ≤ ∑ z : Bool, ((badBit w z).card : ℝ) := by exact_mod_cast card_biUnion_le (s := univ) (t := badBit w)
  _ ≤ ∑ _z : Bool, (Real.exp (-(m : ℝ)/128) * Fintype.card (V → Bool)) :=
    sum_le_sum fun z _ ↦ card_badBit_le hk w hocc z
  _ = _ := by simp [mul_assoc]

/-- For an injective word the effective parameter is the full length `k`. -/
theorem card_badColorings_le_of_injective {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 0 < k) (w : Fin k → V) (hw : Function.Injective w) :
    ((badColorings w).card : ℝ) ≤ 2 * Real.exp (-(k : ℝ)/128) * Fintype.card (V → Bool) := by
  apply card_badColorings_le hk
  intro x
  calc
    k * occ w x ≤ k * 1 := Nat.mul_le_mul_left _ (occ_le_one_of_injective hw x)
    _ ≤ 2*k := by omega

end VW.Guard
