import FormalConjecturesUtil

/-!
# A padded period with small character coordinates

Round `2^r + C` up to the next strict multiple of `W`.  The additive error
is bounded independently of `r`, so the product of the normalized affine
factors and the scaled character coordinates have explicit limits.
-/

open Filter
open scoped BigOperators Topology

namespace E1Counter

private theorem dyadic_atTop : Tendsto (fun r : ℕ => (2 : ℝ)^r) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

private theorem padded_multiples (W C : ℕ) (hW : 0 < W) :
    ∃ t : ℕ → ℕ, (∀ r, W ∣ t r ∧ 2^r + C < t r) ∧
      Tendsto (fun r => (t r : ℝ) / (2 : ℝ)^r) atTop (𝓝 1) := by
  let t (r : ℕ) := W * ((2^r + C) / W + 1)
  have ht (r : ℕ) : 2^r + C < t r ∧ t r ≤ 2^r + (C + W) := by
    have hm := Nat.mod_lt (2^r + C) hW
    have he := Nat.mod_add_div (2^r + C) W
    simp only [t, Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨t, fun r => ⟨dvd_mul_right _ _, (ht r).1⟩, ?_⟩
  have hupper : Tendsto (fun r : ℕ => 1 + ((C + W : ℕ) : ℝ) / (2 : ℝ)^r) atTop (𝓝 1) := by
    simpa using (dyadic_atTop.const_div_atTop ((C + W : ℕ) : ℝ)).const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro r
    apply (one_le_div (by positivity : 0 < (2 : ℝ)^r)).mpr
    exact_mod_cast (Nat.le_add_right (2^r) C).trans (ht r).1.le
  · intro r
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^r)).mpr
    have h : (t r : ℝ) ≤ (2 : ℝ)^r + ((C + W : ℕ) : ℝ) := by exact_mod_cast (ht r).2
    simpa [add_mul, (by positivity : (2 : ℝ)^r ≠ 0)] using h

/-- At a multiple of `W` above the padded dyadic cutoff, the period fits in
three quarters of the target range and every integral character coordinate
lies in `[0, p/L)`.  No coprimality assumption is needed. -/
theorem exists_period_limit {L : ℕ} (hL : 0 < L) (d b : Fin L → ℕ)
    (hd : ∀ i, 0 < d i) (hb : ∀ i, 0 < b i) (k : Fin L → ℤ)
    (U : Matrix (Fin L) (Fin L) ℤ)
    (hbeta : ∀ j, 0 < ∑ i, ((k i : ℝ) / (d i : ℝ)) * (U i j : ℝ))
    (hdensity : 8 * (∏ i, d i) ≤ 5 * 2^L) (W C : ℕ) (hW : 0 < W) :
    ∃ r t : ℕ, W ∣ t ∧ 2^r + C < t ∧
      let q := fun i => t * d i + b i
      let p := ∏ i, q i
      let w := fun j => ∑ i, k i * U i j * ((∏ h ∈ Finset.univ.erase i, q h : ℕ) : ℤ)
      4 * p ≤ 3 * 2^((r+1)*L) ∧ ∀ j, 0 ≤ w j ∧ (L : ℤ) * w j < p := by
  classical
  obtain ⟨t, ht, htlim⟩ := padded_multiples W C hW
  let q (r : ℕ) (i : Fin L) := t r * d i + b i
  let p (r : ℕ) := ∏ i, q r i
  let w (r : ℕ) (j : Fin L) :=
    ∑ i, k i * U i j * ((∏ h ∈ Finset.univ.erase i, q r h : ℕ) : ℤ)
  have hqpos (r i) : 0 < q r i := Nat.add_pos_right _ (hb i)
  have hppos (r) : (0 : ℝ) < p r := by
    exact_mod_cast Finset.prod_pos (s := Finset.univ) (fun i _ => hqpos r i)
  have hqlim (i : Fin L) : Tendsto (fun r => (q r i : ℝ) / (2 : ℝ)^r) atTop (𝓝 (d i : ℝ)) := by
    simpa only [q, Nat.cast_add, Nat.cast_mul, add_div, div_mul_eq_mul_div, one_mul, add_zero]
      using (htlim.mul_const (d i : ℝ)).add (dyadic_atTop.const_div_atTop (b i : ℝ))
  -- The density hypothesis leaves a strict gap below the target constant.
  have hsize : ∀ᶠ r in atTop, 4 * p r ≤ 3 * 2^((r+1)*L) := by
    have hprod : Tendsto (fun r => (p r : ℝ) / ((2 : ℝ)^r)^L) atTop (𝓝 (∏ i, (d i : ℝ))) := by
      simpa only [p, Nat.cast_prod, Finset.prod_div_distrib, Fin.prod_const] using
        tendsto_finsetProd Finset.univ (fun i _ => hqlim i)
    have hdata : (8 : ℝ) * (∏ i, (d i : ℝ)) ≤ 5 * (2 : ℝ)^L := by exact_mod_cast hdensity
    have hgap : (∏ i, (d i : ℝ)) < 3 * (2 : ℝ)^L / 4 := by
      linarith [show (0 : ℝ) < 2^L by positivity]
    filter_upwards [hprod.eventually_lt_const hgap] with r hr
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < ((2 : ℝ)^r)^L)).mp hr
    have h' : (4 : ℝ) * p r ≤ 3 * (2 : ℝ)^((r+1)*L) := by
      rw [pow_mul, pow_succ, mul_pow]
      linarith only [h]
    exact_mod_cast h'
  -- A is the real character row scaled by `2^r`; its limit is `beta`.
  let A (r : ℕ) (j : Fin L) :=
    ∑ i, ((k i : ℝ) / ((q r i : ℝ) / (2 : ℝ)^r)) * (U i j : ℝ)
  have hA (j : Fin L) : Tendsto (fun r => A r j) atTop
      (𝓝 (∑ i, ((k i : ℝ) / (d i : ℝ)) * (U i j : ℝ))) :=
    tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_const_nhds.div (hqlim i) (by exact_mod_cast (hd i).ne')).mul_const _
  have hscale (r j) : (w r j : ℝ) * (2 : ℝ)^r = (p r : ℝ) * A r j := by
    simp only [w, A, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : (p r : ℝ) = ((∏ h ∈ Finset.univ.erase i, q r h : ℕ) : ℝ) * (q r i : ℝ) := by
      exact_mod_cast (Finset.prod_erase_mul Finset.univ (q r) (Finset.mem_univ i)).symm
    have hn : (q r i : ℝ) ≠ 0 := by exact_mod_cast (hqpos r i).ne'
    rw [hsplit]
    field_simp [hn]
  have hrow (j : Fin L) : ∀ᶠ r in atTop, 0 ≤ w r j ∧ (L : ℤ) * w r j < (p r : ℤ) := by
    have hLR : (0 : ℝ) < L := by exact_mod_cast hL
    have htiny := ((hA j).div_atTop dyadic_atTop).eventually_lt_const (one_div_pos.mpr hLR)
    filter_upwards [(hA j).eventually_const_lt (hbeta j), htiny] with r ha htiny_r
    have hpow : 0 < (2 : ℝ)^r := by positivity
    have hsmall : (L : ℝ) * A r j < (2 : ℝ)^r := by
      simpa [mul_comm] using (div_lt_div_iff₀ hpow hLR).mp htiny_r
    have hwpos : (0 : ℝ) < w r j := by
      apply pos_of_mul_pos_left (b := (2 : ℝ)^r) _ hpow.le
      rw [hscale]
      exact mul_pos (hppos r) ha
    have hwlt : (L : ℝ) * (w r j : ℝ) < (p r : ℝ) := by
      apply (mul_lt_mul_iff_left₀ hpow).mp
      calc
        (L : ℝ) * (w r j : ℝ) * 2^r = (p r : ℝ) * ((L : ℝ) * A r j) := by
          rw [mul_assoc, hscale]
          ring
        _ < (p r : ℝ) * 2^r := mul_lt_mul_of_pos_left hsmall (hppos r)
    exact ⟨by exact_mod_cast hwpos.le, by exact_mod_cast hwlt⟩
  obtain ⟨r, hr, hj⟩ := (hsize.and (eventually_all.mpr hrow)).exists
  exact ⟨r, t r, (ht r).1, (ht r).2, hr, hj⟩

end E1Counter
