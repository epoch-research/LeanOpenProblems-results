import Submission.GPY.SingularCRT

/-!
# Fixed-period averages over growing boxes

For any fixed modulus, residue classes become equidistributed in a growing
interval.  We prove the corresponding result for tuples and arbitrary real
periodic functions.  Applied to the finite Euler product, this extends the
exact complete-CRT-period mean to arbitrary box sizes.

This file treats a *fixed finite* set of local factors.  Gallagher's full
singular-series theorem also needs control of the infinite-prime tail; that is
not asserted here.
-/

open Finset Filter
open scoped BigOperators Topology

namespace GPY.SingularBoxes

/-- The number of integers below `H` in a given congruence class modulo `q`. -/
def residueCount (H q a : ℕ) : ℕ :=
  Nat.count (fun n => n ≡ a [MOD q]) H

/-- Relative frequency of a congruence class in `[0,H)`. -/
noncomputable def residueFrequency (H q a : ℕ) : ℝ :=
  (residueCount H q a : ℝ) / (H : ℝ)

/-- The exact quotient-and-remainder formula for a residue count. -/
theorem residueCount_eq (H : ℕ) {q : ℕ} (hq : 0 < q) (a : ℕ) :
    residueCount H q a = H / q + if a % q < H % q then 1 else 0 :=
  Nat.count_modEq_card H hq a

/-- Each fixed residue class has asymptotic frequency `1/q`. -/
theorem tendsto_residueFrequency {q : ℕ} (hq : 0 < q) (a : ℕ) :
    Tendsto (fun H : ℕ => residueFrequency H q a) atTop (𝓝 (1 / (q : ℝ))) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmod := tendsto_mod_div_atTop_nhds_zero_nat hq
  let b : ℕ → ℝ := fun H => if a % q < H % q then 1 else 0
  have hb0 : ∀ H, 0 ≤ b H := by intro H; dsimp [b]; split_ifs <;> norm_num
  have hb1 : ∀ H, b H ≤ 1 := by intro H; dsimp [b]; split_ifs <;> norm_num
  have hbdiv : Tendsto (fun H : ℕ => b H / (H : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (fun H => div_nonneg (hb0 H) (Nat.cast_nonneg H))
      (fun H => div_le_div_of_nonneg_right (hb1 H) (Nat.cast_nonneg H))
    exact tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hmain : Tendsto (fun H : ℕ => (1 / (q : ℝ)) *
      (1 - ((H % q : ℕ) : ℝ) / (H : ℝ))) atTop (𝓝 (1 / (q : ℝ))) := by
    convert (tendsto_const_nhds.mul (tendsto_const_nhds.sub hmod)) using 1 <;> simp
  have htotal := hmain.add hbdiv
  have heq : (fun H : ℕ => residueFrequency H q a) =ᶠ[atTop]
      (fun H : ℕ => (1 / (q : ℝ)) * (1 - ((H % q : ℕ) : ℝ) / (H : ℝ)) +
        b H / (H : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with H hH
    have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
    have hdecomp : (q : ℝ) * (H / q : ℕ) + (H % q : ℕ) = H := by
      exact_mod_cast Nat.div_add_mod H q
    rw [residueFrequency, residueCount_eq H hq a, Nat.cast_add]
    dsimp [b]
    split_ifs <;> norm_num <;> field_simp <;> nlinarith
  simpa using htotal.congr' heq.symm

/-- Reduce a value in a finite initial segment to a fixed positive modulus. -/
def reduce {q H : ℕ} (hq : 0 < q) (x : Fin H) : Fin q :=
  ⟨x.val % q, Nat.mod_lt _ hq⟩

/-- Reducing every coordinate of a box tuple. -/
def reduceTuple {q H : ℕ} (hq : 0 < q) {k : ℕ} (x : Fin k → Fin H) : Fin k → Fin q :=
  fun i => reduce hq (x i)

/-- The indicator sum of a residue class is its exact count. -/
theorem sum_indicator_reduce (H : ℕ) {q : ℕ} (hq : 0 < q) (a : Fin q) :
    (∑ x : Fin H, if reduce hq x = a then (1 : ℝ) else 0) =
      (residueCount H q a.val : ℝ) := by
  classical
  rw [Finset.sum_fin_eq_sum_range]
  rw [residueCount, Nat.count_eq_card_filter_range, Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have ha := a.isLt
  simp [hn', reduce, Fin.ext_iff, Nat.ModEq, Nat.mod_eq_of_lt ha]

/-- Averaging a function of the coordinate residues is a finite weighted
sum over all residue tuples, with independent coordinate counts. -/
theorem sum_box_by_residues {q : ℕ} (hq : 0 < q) (H k : ℕ)
    (F : (Fin k → Fin q) → ℝ) :
    (∑ x : Fin k → Fin H, F (reduceTuple hq x)) =
      ∑ y : Fin k → Fin q, F y * ∏ i, (residueCount H q (y i).val : ℝ) := by
  classical
  calc
    _ = ∑ x : Fin k → Fin H, ∑ y : Fin k → Fin q,
        if reduceTuple hq x = y then F y else 0 := by simp
    _ = ∑ y : Fin k → Fin q, ∑ x : Fin k → Fin H,
        if reduceTuple hq x = y then F y else 0 := by rw [Finset.sum_comm]
    _ = ∑ y : Fin k → Fin q, F y *
        ∑ x : Fin k → Fin H, ∏ i, (if reduce hq (x i) = y i then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Fintype.prod_boole]
      have heq : (∀ i, reduce hq (x i) = y i) ↔ reduceTuple hq x = y := by
        simp [reduceTuple, funext_iff]
      by_cases hxy : reduceTuple hq x = y
      · have hall := heq.mpr hxy
        simp [hxy, hall]
      · have hall := mt heq.mp hxy
        simp [hxy, hall]
    _ = ∑ y : Fin k → Fin q, F y *
        ∏ i, ∑ x : Fin H, (if reduce hq x = y i then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Fintype.prod_sum]
    _ = _ := by simp_rw [sum_indicator_reduce]

/-- Normalized version of `sum_box_by_residues`. -/
theorem mean_box_by_residues {q : ℕ} (hq : 0 < q) (H k : ℕ)
    (F : (Fin k → Fin q) → ℝ) :
    (∑ x : Fin k → Fin H, F (reduceTuple hq x)) / (H : ℝ) ^ k =
      ∑ y : Fin k → Fin q, F y * ∏ i, residueFrequency H q (y i).val := by
  classical
  rw [sum_box_by_residues hq H k F, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [residueFrequency, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

/-- Any fixed periodic function of a tuple has the uniform residue mean over
arbitrary growing boxes (not only boxes whose length is a multiple of `q`). -/
theorem tendsto_mean_box {q : ℕ} (hq : 0 < q) (k : ℕ)
    (F : (Fin k → Fin q) → ℝ) :
    Tendsto (fun H : ℕ =>
      (∑ x : Fin k → Fin H, F (reduceTuple hq x)) / (H : ℝ) ^ k) atTop
      (𝓝 ((∑ y : Fin k → Fin q, F y) / (q : ℝ) ^ k)) := by
  classical
  have hp (y : Fin k → Fin q) : Tendsto
      (fun H : ℕ => ∏ i, residueFrequency H q (y i).val) atTop
      (𝓝 ((1 / (q : ℝ)) ^ k)) := by
    simpa using (tendsto_finset_prod Finset.univ (fun i _ =>
      tendsto_residueFrequency hq (y i).val))
  have hs := tendsto_finset_sum Finset.univ (fun y _ => (hp y).const_mul (F y))
  have hlim : (∑ y : Fin k → Fin q, F y * (1 / (q : ℝ)) ^ k) =
      (∑ y : Fin k → Fin q, F y) / (q : ℝ) ^ k := by
    simp [← Finset.sum_mul, div_eq_mul_inv, mul_pow]
  rw [hlim] at hs
  exact hs.congr' (Filter.Eventually.of_forall fun H => (mean_box_by_residues hq H k F).symm)

section EulerProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite product of normalized local singular-series factors over a box. -/
noncomputable def finiteEulerProduct (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i)
    (k H : ℕ) (x : Fin k → Fin H) : ℝ :=
  ∏ i, GPY.SingularLocal.localFactor k (fun j =>
    (⟨(x j).val % q i, Nat.mod_lt _ (by have := hq i; omega)⟩ : Fin (q i)))

/-- The finite product only depends on the box coordinates modulo the product
of the local moduli.  No coprimality is required for this periodicity. -/
theorem finiteEulerProduct_reduce (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i)
    (k H : ℕ) (x : Fin k → Fin H) :
    finiteEulerProduct q hq k H x =
      finiteEulerProduct q hq k (∏ i, q i)
        (reduceTuple (Finset.prod_pos (by intro i hi; have := hq i; omega)) x) := by
  classical
  unfold finiteEulerProduct
  apply Finset.prod_congr rfl
  intro i hi
  congr 1
  funext j
  apply Fin.ext
  change (x j).val % q i = (x j).val % (∏ i, q i) % q i
  exact (Nat.mod_mod_of_dvd _ (Finset.dvd_prod_of_mem q (Finset.mem_univ i))).symm

/-- For any fixed finite family of pairwise coprime moduli, the finite
singular-series product has mean tending to 1 over arbitrary growing boxes.
Tuples may repeat coordinates; removing collisions is a separate step. -/
theorem tendsto_finiteEulerProduct_mean (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j))) (k : ℕ) :
    Tendsto (fun H : ℕ =>
      (∑ x : Fin k → Fin H, finiteEulerProduct q hq k H x) / (H : ℝ) ^ k)
        atTop (𝓝 1) := by
  classical
  let Q : ℕ := ∏ i, q i
  have hQ : 0 < Q := Finset.prod_pos (by intro i hi; have := hq i; omega)
  let F : (Fin k → Fin Q) → ℝ := finiteEulerProduct q hq k Q
  have hmean : (∑ y : Fin k → Fin Q, F y) / (Q : ℝ) ^ k = 1 := by
    simpa [Q, F, finiteEulerProduct] using
      GPY.SingularCRT.complete_period_factor_mean q hq hpair k
  have hlim := tendsto_mean_box hQ k F
  rw [hmean] at hlim
  apply hlim.congr'
  filter_upwards [] with H
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  exact (finiteEulerProduct_reduce q hq k H x).symm

end EulerProduct

#print axioms finiteEulerProduct_reduce
#print axioms tendsto_finiteEulerProduct_mean


#print axioms residueCount_eq
#print axioms tendsto_residueFrequency
#print axioms sum_indicator_reduce
#print axioms sum_box_by_residues
#print axioms mean_box_by_residues
#print axioms tendsto_mean_box

end GPY.SingularBoxes
