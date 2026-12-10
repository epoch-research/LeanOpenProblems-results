import Submission.Proof.ClassSmooth126Fourier

/-! # Uniform summed tails, without a factor for the size of the conductor

For `k ≥ 1` short boxes the long box supplies an additional sinc. Summing
`|h|^(-k-1)` by a two-point fiber bound and a telescoping difference gives
the sharp cutoff exponent `-k`. The midpoint, when present, counts only once.
-/
namespace Erdos970.Research.ClassSmooth126
open Finset
noncomputable section
variable {s : ℕ} [NeZero s]

def height (h : ZMod s) : ℕ := h.valMinAbs.natAbs
def high (s H : ℕ) [NeZero s] : Finset (ZMod s) := univ.filter fun h => H < height h
def low (s H : ℕ) [NeZero s] : Finset (ZMod s) := univ.filter fun h => height h ≤ H

theorem centered_half (h : ZMod s) : 2*|(h.valMinAbs:ℝ)*(s:ℝ)⁻¹| ≤ 1 := by
  have hle := ZMod.natAbs_valMinAbs_le h
  have hn : 2*height h ≤ s := by dsimp only [height]; omega
  have hr : 2*(height h : ℝ) ≤ s := by exact_mod_cast hn
  rw [height, Nat.cast_natAbs, Int.cast_abs] at hr
  rw [abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos s)) : 0 < (s:ℝ)⁻¹), ← mul_assoc, ← div_eq_mul_inv,
    div_le_one (Nat.cast_pos.mpr (NeZero.pos s))]; exact hr

/-- Convenient slightly loosened pointwise sinc product, homogeneous in the
ratio `s / (b+1)` rather than an unspecified smoothness constant. -/
theorem mode_decay (N b k : ℕ) {h : ZMod s} (hh : h ≠ 0) :
    ‖numerical N b k h.valMinAbs (s:ℝ)⁻¹‖ ≤
      ((s:ℝ)/((b:ℝ)+1))^k * (1/(height h : ℝ)^(k+1)) := by
  have hn := mt (ZMod.valMinAbs_eq_zero h).mp hh
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have ht : 0 < |(h.valMinAbs:ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have hb : 0 < (b:ℝ)+1 := by positivity
  apply (numerical_decay N b k (inv_pos.mpr hs) hn (centered_half h)).trans
  rw [abs_mul, abs_of_pos (inv_pos.mpr hs), height, Nat.cast_natAbs, Int.cast_abs]
  calc _ ≤ (1 / |(h.valMinAbs:ℝ)|) * (1/(|(h.valMinAbs:ℝ)| * (s:ℝ)⁻¹ * (b+1)))^k := by
             have h1 : |(h.valMinAbs:ℝ)| ≤ 2*|(h.valMinAbs:ℝ)| := by linarith
             have h2 : |(h.valMinAbs:ℝ)| * (s:ℝ)⁻¹ ≤ 2*(|(h.valMinAbs:ℝ)| * (s:ℝ)⁻¹) := by linarith [mul_pos ht (inv_pos.mpr hs)]
             exact mul_le_mul (one_div_le_one_div_of_le ht h1) (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right h2 hb.le)) _) (by positivity) (by positivity)
       _ = _ := by
           have e : 1/(|(h.valMinAbs:ℝ)| * (s:ℝ)⁻¹ * (b+1)) = ((s:ℝ)/(b+1)) / |(h.valMinAbs:ℝ)| := by field_simp
           rw [e, div_pow, pow_succ]; ring

/-- There are at most two residues at any given distance from zero. -/
theorem height_sum_le (S : Finset (ZMod s)) (T : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ j, 0 ≤ f j) (hT : ∀ h ∈ S, height h ∈ T) :
    ∑ h ∈ S, f (height h) ≤ 2 * ∑ j ∈ T, f j := by
  classical
  rw [← sum_fiberwise_of_maps_to' hT, mul_sum]
  apply sum_le_sum; intro j _
  have sub : (S.filter fun h => height h = j) ⊆ {(j:ZMod s), -(j:ZMod s)} := by
    intro h hmem; have hj := (mem_filter.mp hmem).2
    have eqn := ZMod.natCast_natAbs_valMinAbs h
    change h.valMinAbs.natAbs = j at hj
    rw [hj] at eqn; simp only [mem_insert, mem_singleton]
    split_ifs at eqn <;> first | exact Or.inl eqn.symm | exact Or.inr (neg_eq_iff_eq_neg.mp eqn.symm)
  have hc : (S.filter fun h => height h = j).card ≤ 2 := (card_le_card sub).trans (card_le_two ..)
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_ofNat] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc : ((S.filter fun h => height h=j).card:ℝ) ≤ (2:ℕ)) (hf j)

/-- The finite p-series tail, with constant one and no integral comparison. -/
theorem power_tail (s k H : ℕ) (hk : 1 ≤ k) (hH : 1 ≤ H) :
    ∑ j ∈ Icc (H+1) s, (1/(j:ℝ)^(k+1)) ≤ 1/(H:ℝ)^k := by
  by_cases h : H+1 ≤ s
  · let g (i : ℕ) := 1/((i:ℝ)-1)
    have tel : ∑ j ∈ Icc (H+1) s, (g j-g (j+1)) ≤ 1/(H:ℝ) := by
      have eqn := sum_Icc_sub h g
      rw [← neg_le_neg_iff, ← sum_neg_distrib]
      simp only [neg_sub, eqn]; dsimp [g]; push_cast; simp only [add_sub_cancel_right]; linarith [show 0 ≤ 1/(s:ℝ) by positivity]
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hHp : (0:ℝ)<H := by exact_mod_cast (by omega : 0<H)
    calc _ ≤ ∑ j ∈ Icc (H+1) s, (1/(H:ℝ)^a) * (g j-g (j+1)) := by
               apply sum_le_sum; intro j hj
               have hle := (mem_Icc.mp hj).1
               have hj' : (1:ℝ)<j := by exact_mod_cast (by omega : 1<j)
               have hjH : (H:ℝ) ≤ j := by exact_mod_cast (by omega : H ≤ j)
               calc _ = 1/(j:ℝ)^a * (1/((j:ℝ)*j)) := by rw [pow_succ, pow_succ]; ring
                    _ ≤ 1/(H:ℝ)^a * (1/(((j:ℝ)-1)*j)) := by gcongr; linarith
                    _ = _ := by dsimp [g]; push_cast; simp only [add_sub_cancel_right]; field_simp [(sub_pos.mpr hj').ne', (zero_lt_one.trans hj').ne']; ring
         _ ≤ 1/(H:ℝ)^a * (1/(H:ℝ)) := by rw [← mul_sum]; gcongr
         _ = _ := by rw [pow_succ]; ring
  · simp [Icc_eq_empty_of_lt (by omega : s < H+1)]

/-- Sum of absolute discarded weights. Valid even for `s ≫ N` and for `s=1`. -/
theorem high_mass (N b k H : ℕ) (hk : 1 ≤ k) (hH : 1 ≤ H) :
    ∑ h ∈ high s H, ‖numerical N b k h.valMinAbs (s:ℝ)⁻¹‖ ≤
    2 * ((s:ℝ)/(((b:ℝ)+1)*H))^k := by
  let f (j : ℕ) := 1/(j:ℝ)^(k+1)
  let C := ((s:ℝ)/((b:ℝ)+1))^k
  have sub (h : ZMod s) (hh : h ∈ high s H) : height h ∈ Icc (H+1) s := by
    have := (mem_filter.mp hh).2; have := ZMod.natAbs_valMinAbs_le h
    exact mem_Icc.mpr ⟨by omega,by dsimp only [height]; omega⟩
  calc _ ≤ ∑ h ∈ high s H, C * f (height h) := by
             apply sum_le_sum; intro h hh; apply mode_decay; intro he; subst h
             have hlt : H < height (0:ZMod s) := (mem_filter.mp hh).2
             rw [height, ZMod.valMinAbs_zero, Int.natAbs_zero] at hlt; omega
       _ = C * ∑ h ∈ high s H, f (height h) := (mul_sum ..).symm
       _ ≤ C * (2 * (1/(H:ℝ)^k)) := mul_le_mul_of_nonneg_left
          ((height_sum_le _ _ f (fun j => by dsimp [f]; positivity) sub).trans (mul_le_mul_of_nonneg_left (power_tail _ _ _ hk hH) (by norm_num))) (by dsimp [C]; positivity)
       _ = _ := by dsimp only [C]; simp only [div_pow,mul_pow]; ring

/-- All nonzero modes, for a dropped pole. This also handles `H=0` without
putting a zero cutoff in the denominator. -/
theorem nonzero_mass (N b k : ℕ) (hk : 1 ≤ k) :
    ∑ h ∈ univ.erase (0:ZMod s), ‖numerical N b k h.valMinAbs (s:ℝ)⁻¹‖ ≤
    4 * ((s:ℝ)/((b:ℝ)+1))^k := by
  let S := univ.erase (0:ZMod s)
  let f (j : ℕ) := 1/(j:ℝ)^(k+1)
  let C := ((s:ℝ)/((b:ℝ)+1))^k
  have hpos (h : ZMod s) (hh : h ∈ S) : height h ∈ Icc 1 s := by
    have hn := Int.natAbs_pos.mpr (mt (ZMod.valMinAbs_eq_zero h).mp (ne_of_mem_erase hh))
    have := ZMod.natAbs_valMinAbs_le h; dsimp only [height]; exact mem_Icc.mpr ⟨hn,by omega⟩
  have hsum : ∑ j ∈ Icc 1 s, f j ≤ 2 := by
    have h1 := NeZero.pos s
    rw [← insert_Icc_add_one_left_eq_Icc (Nat.succ_le_iff.mpr h1),sum_insert (by simp)]
    have h2 := power_tail s k 1 hk (by decide); simp only [Nat.cast_one,one_pow,div_one] at h2
    change f 1 + _ ≤ _; have hfone : f 1 = 1 := by simp [f]
    rw [hfone]; change 1 + (∑ j ∈ Icc (1+1) s, 1/(j:ℝ)^(k+1)) ≤ 2; linarith
  calc _ ≤ ∑ h ∈ S, C*f (height h) := sum_le_sum fun _ hh => mode_decay _ _ _ (ne_of_mem_erase hh)
       _ = C * ∑ h ∈ S, f (height h) := (mul_sum ..).symm
       _ ≤ C*(2*2) := mul_le_mul_of_nonneg_left ((height_sum_le _ _ f (fun j => by dsimp [f]; positivity) hpos).trans (by linarith)) (by dsimp [C]; positivity)
       _ = _ := by ring

/-- Exact main plus retained expansion with a per-class absolute remainder. -/
theorem truncate (N b k H : ℕ) (r : ZMod s) (hk : 1 ≤ k) (hH : 1 ≤ H) :
    ‖(cell N b k r : ℂ) - ∑ h ∈ low s H, ZMod.stdAddChar (h*r) * numerical N b k h.valMinAbs (s:ℝ)⁻¹‖ ≤
      2 * ((s:ℝ)/(((b:ℝ)+1)*H))^k := by
  let F (h : ZMod s) := ZMod.stdAddChar (h*r) * numerical N b k h.valMinAbs (s:ℝ)⁻¹
  have he : ∑ h ∈ high s H, F h + ∑ h ∈ low s H, F h = ∑ h, F h := by
    simpa only [high,low,not_lt] using sum_filter_add_sum_filter_not univ (fun h : ZMod s => H < height h) F
  rw [cell_expansion]; change ‖(∑ h, F h) - ∑ h ∈ low s H, F h‖ ≤ _
  rw [← he, add_sub_cancel_right]
  apply (norm_sum_le ..).trans
  simpa only [F, norm_mul, show ∀ x : ZMod s, ‖ZMod.stdAddChar x‖ = 1 from fun _ => Circle.norm_coe _, one_mul] using high_mass (s := s) N b k H hk hH

end
end Erdos970.Research.ClassSmooth126
