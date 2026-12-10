import Mathlib

/-!
# Covariance of two residue-class counts

The sampling residue ranges over a complete common period. Two indices can
contribute together exactly when they agree modulo the gcd of the moduli.
-/

namespace Erdos970.Radial

open Finset

/-- The number of indices in `[0,N)` congruent to `a` modulo `d`. -/
def hits (N d a : ℕ) : ℕ := ((Finset.range N).filter fun j => j ≡ a [MOD d]).card

private theorem hits_eq_div_add (N d a : ℕ) (hd : 0 < d) :
    hits N d a = N / d + if a % d < N % d then 1 else 0 := by
  simpa only [hits, Nat.count_eq_card_filter_range] using Nat.count_modEq_card N hd a

private def ind (d j a : ℕ) : ℝ := if j ≡ a [MOD d] then 1 else 0

private theorem hits_eq_sum (N d a : ℕ) :
    (hits N d a : ℝ) = ∑ j ∈ range N, ind d j a := by
  simp [hits, ind]

private theorem sum_ind (T d j : ℕ) (hd : 0 < d) (hdT : d ∣ T) :
    ∑ a ∈ range T, ind d j a = (T : ℝ) / d := by
  calc
    ∑ a ∈ range T, ind d j a = (hits T d j : ℝ) := by
      simp [hits, ind, Nat.ModEq.comm (a := j)]
    _ = (T : ℝ) / d := by
      rw [hits_eq_div_add _ _ _ hd, Nat.mod_eq_zero_of_dvd hdT]
      simp [Nat.cast_div_charZero hdT]

/-- Sum of the hit count over a complete number of periods. -/
theorem sum_hits (N T d : ℕ) (_hT : 0 < T) (hd : 0 < d) (hdT : d ∣ T) :
    ∑ a ∈ Finset.range T, (hits N d a : ℝ) = (T : ℝ) * N / d := by
  simp_rw [hits_eq_sum]
  rw [Finset.sum_comm]
  simp [sum_ind _ _ _ hd hdT, mul_div_assoc', mul_comm]

/-- A compatible pair picks out one residue class modulo the lcm; an
incompatible pair picks out none. -/
private theorem sum_ind_mul_ind (T d e j k : ℕ) (hd : 0 < d) (he : 0 < e)
    (hdT : d ∣ T) (heT : e ∣ T) :
    ∑ a ∈ range T, ind d j a * ind e k a =
      ind (d.gcd e) k j * ((T : ℝ) / d.lcm e) := by
  by_cases h : k ≡ j [MOD d.gcd e]
  · obtain ⟨b, hbj, hbk⟩ := Nat.chineseRemainder' h.symm
    have hb (a : ℕ) : (j ≡ a [MOD d] ∧ k ≡ a [MOD e]) ↔ b ≡ a [MOD d.lcm e] :=
      ⟨fun ⟨hj, hk⟩ => Nat.mod_lcm (hbj.trans hj) (hbk.trans hk),
       fun ha => ⟨hbj.symm.trans (ha.of_dvd (Nat.dvd_lcm_left d e)),
         hbk.symm.trans (ha.of_dvd (Nat.dvd_lcm_right d e))⟩⟩
    calc
      _ = ∑ a ∈ range T, ind (d.lcm e) b a := by
        apply sum_congr rfl
        intro a _
        simp only [ind, ite_zero_mul_ite_zero, hb, one_mul]
      _ = _ := by rw [sum_ind _ _ _ (Nat.lcm_pos hd he) (Nat.lcm_dvd hdT heT)]; simp [ind, h]
  · have hh (a : ℕ) : ¬ (j ≡ a [MOD d] ∧ k ≡ a [MOD e]) := fun ⟨hj, hk⟩ =>
      h ((hk.of_dvd (Nat.gcd_dvd_right d e)).trans (hj.of_dvd (Nat.gcd_dvd_left d e)).symm)
    simp only [ind, ite_zero_mul_ite_zero, hh, h, if_false, sum_const_zero, zero_mul]

private theorem sum_hits_mul (N T d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (hdT : d ∣ T) (heT : e ∣ T) :
    ∑ a ∈ range T, (hits N d a : ℝ) * hits N e a =
      (∑ j ∈ range N, (hits N (d.gcd e) j : ℝ)) * ((T : ℝ) / d.lcm e) := by
  calc
    _ = ∑ j ∈ range N, ∑ k ∈ range N, ∑ a ∈ range T, ind d j a * ind e k a := by
      simp_rw [hits_eq_sum, sum_mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = _ := by simp_rw [sum_ind_mul_ind _ _ _ _ _ hd he hdT heT, ← sum_mul, ← hits_eq_sum]

/-- Count the pairs `(j,k)` in `[0,N)²` agreeing modulo `g`, by squaring
and summing the sizes of the fibers. -/
private theorem gcd_pair_count (N g : ℕ) (hg : 0 < g) :
    (g : ℝ) * (∑ j ∈ range N, (hits N g j : ℝ)) =
      (N : ℝ)^2 + (N % g : ℕ) * ((g : ℝ) - (N % g : ℕ)) := by
  let q := N / g
  let r := N % g
  have hr : r < g := Nat.mod_lt N hg
  have hfib : (∑ j ∈ range N, (hits N g j : ℝ)) = ∑ a ∈ range g, (hits N g a : ℝ)^2 := by
    have hm : ∀ j ∈ range N, j % g ∈ range g := fun j _ => mem_range.mpr (Nat.mod_lt j hg)
    calc
      _ = ∑ j ∈ range N, (hits N g (j % g) : ℝ) := by
        apply sum_congr rfl
        intro j _
        rw [hits_eq_div_add N g j hg, hits_eq_div_add N g (j % g) hg, Nat.mod_mod]
      _ = ∑ a ∈ range g, ∑ _j ∈ (range N).filter (fun j => j % g = a), (hits N g a : ℝ) :=
        (sum_fiberwise_of_maps_to' hm (fun a => (hits N g a : ℝ))).symm
      _ = _ := by
        apply sum_congr rfl
        intro a ha
        simp [hits, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp ha), sq]
  have hc : (range g).filter (· < r) = range r := by
    ext a
    simp only [mem_filter, mem_range]
    omega
  have hterm (a : ℕ) (ha : a ∈ range g) : (hits N g a : ℝ)^2 =
      (q : ℝ)^2 + (2 * (q : ℝ) + 1) * (if a < r then 1 else 0) := by
    rw [hits_eq_div_add _ _ _ hg, Nat.mod_eq_of_lt (mem_range.mp ha)]
    change ((q + (if a < r then 1 else 0) : ℕ) : ℝ)^2 = _
    split_ifs <;> push_cast <;> ring
  have hN : (g : ℝ) * q + r = N := by exact_mod_cast Nat.div_add_mod N g
  change (g : ℝ) * _ = (N : ℝ)^2 + (r : ℝ) * (g - r)
  rw [hfib, sum_congr rfl hterm, sum_add_distrib, ← mul_sum, sum_boole, hc]
  simp only [sum_const, card_range, nsmul_eq_mul]
  rw [← hN]
  ring

private theorem sum_centered_mul (T : ℕ) (f h : ℕ → ℝ) (u v : ℝ)
    (hf : ∑ a ∈ range T, f a = T * u) (hh : ∑ a ∈ range T, h a = T * v) :
    ∑ a ∈ range T, (f a - u) * (h a - v) = (∑ a ∈ range T, f a * h a) - T * u * v := by
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, hf, hh, sum_const,
    card_range, nsmul_eq_mul]
  ring

/-- Exact population covariance for two hit counts with the same sampling residue. -/
theorem cov_hits (N T d e : ℕ) (hT : 0 < T) (hd : 0 < d) (he : 0 < e)
    (hdT : d ∣ T) (heT : e ∣ T) :
    (∑ a ∈ Finset.range T, ((hits N d a : ℝ) - (N : ℝ) / d) *
      ((hits N e a : ℝ) - (N : ℝ) / e)) / (T : ℝ) =
      let g := d.gcd e
      let r := N % g
      (r : ℝ) * ((g : ℝ) - r) / ((d : ℝ) * e) := by
  let g := d.gcd e
  let r := N % g
  let l := d.lcm e
  let S : ℝ := ∑ j ∈ range N, (hits N g j : ℝ)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hl : 0 < l := Nat.lcm_pos hd he
  have hgl : (g : ℝ) * l = (d : ℝ) * e := by exact_mod_cast Nat.gcd_mul_lcm d e
  have hc : S / l = ((N : ℝ)^2 + (r : ℝ) * ((g : ℝ) - r)) / ((d : ℝ) * e) := by
    rw [← hgl, ← gcd_pair_count N g hg]
    exact (mul_div_mul_left S (l : ℝ) (by positivity : (g : ℝ) ≠ 0)).symm
  have hm (m : ℕ) (hm : 0 < m) (hmT : m ∣ T) :
      ∑ a ∈ range T, (hits N m a : ℝ) = (T : ℝ) * ((N : ℝ) / m) := by
    simpa only [mul_div_assoc] using sum_hits N T m hT hm hmT
  calc
    _ = S / l - (N : ℝ)^2 / ((d : ℝ) * e) := by
      rw [sum_centered_mul T _ _ _ _ (hm d hd hdT) (hm e he heT),
        sum_hits_mul N T d e hd he hdT heT]
      change (S * ((T : ℝ) / l) - T * ((N : ℝ) / d) * ((N : ℝ) / e)) / T = _
      field_simp
    _ = _ := by rw [hc, ← sub_div]; ring

/-- Absolute covariance bound uniform in the length of the common period. -/
theorem abs_cov_hits_le (N T d e : ℕ) (hT : 0 < T) (hd : 0 < d) (he : 0 < e)
    (hdT : d ∣ T) (heT : e ∣ T) :
    |(∑ a ∈ Finset.range T, ((hits N d a : ℝ) - (N : ℝ) / d) *
      ((hits N e a : ℝ) - (N : ℝ) / e)) / (T : ℝ)| ≤
      (N : ℝ) * d.gcd e / ((d : ℝ) * e) := by
  rw [cov_hits N T d e hT hd he hdT heT]
  let g := d.gcd e
  let r := N % g
  change |(r : ℝ) * ((g : ℝ) - r) / ((d : ℝ) * e)| ≤ (N : ℝ) * g / ((d : ℝ) * e)
  have hr : r ≤ g := (Nat.mod_lt N (Nat.gcd_pos_of_pos_left e hd)).le
  have hgr : 0 ≤ (g : ℝ) - r := sub_nonneg.mpr (by exact_mod_cast hr)
  rw [abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul (by exact_mod_cast Nat.mod_le N g) (sub_le_self _ (by positivity))
    hgr (by positivity)

#print axioms sum_hits
#print axioms cov_hits
#print axioms abs_cov_hits_le

end Erdos970.Radial
