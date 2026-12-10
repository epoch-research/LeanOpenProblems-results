import Submission.Proof.ClassSmooth126Tail

/-! # One common signed list of retained modes and extraction-scale budgets -/
namespace Erdos970.Research.ClassSmooth126
open Finset
noncomputable section

/-- The common (modulus-independent) integer list, including zero. -/
def band (H : ℕ) : Finset ℤ := Icc (-(H:ℤ)) H

theorem low_signed {s : ℕ} [NeZero s] (N b k H : ℕ) (sep : 2*H < s) (r : ZMod s) :
    ∑ h ∈ low s H, ZMod.stdAddChar (h*r) * numerical N b k h.valMinAbs (s:ℝ)⁻¹ =
    ∑ j ∈ band H, ZMod.stdAddChar ((j:ZMod s)*r) * numerical N b k j (s:ℝ)⁻¹ := by
  classical
  have rep (j : ℤ) (hj : j ∈ band H) : (j:ZMod s).valMinAbs = j := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    exact (ZMod.valMinAbs_spec ..).mpr ⟨rfl,by constructor <;> omega⟩
  apply sum_nbij' ZMod.valMinAbs (fun (j : ℤ) => (j:ZMod s))
  · intro h hh; have he : h.valMinAbs.natAbs ≤ H := (mem_filter.mp hh).2
    dsimp [band]; rw [mem_Icc]; omega
  · intro j hj; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    rw [height,rep j hj]; obtain ⟨lo,hi⟩ := mem_Icc.mp hj; omega
  · exact fun h _ => h.coe_valMinAbs
  · exact rep
  · intro h _; rw [ZMod.coe_valMinAbs]

/-- (5) with the common *signed* list and the true zero mode removed. -/
theorem retained {s : ℕ} [NeZero s] (N b k H : ℕ) (sep : 2*H < s) (r : ZMod s)
    (hk : 1 ≤ k) (hH : 1 ≤ H) :
    ‖(cell N b k r : ℂ) - (width N b k : ℂ)/s - ∑ j ∈ (band H).erase 0,
        ZMod.stdAddChar ((j:ZMod s)*r) * numerical N b k j (s:ℝ)⁻¹‖ ≤
      2 * ((s:ℝ)/(((b:ℝ)+1)*H))^k := by
  have hz : (0:ℤ) ∈ band H := mem_Icc.mpr ⟨by omega,by omega⟩
  have ht := truncate N b k H r hk hH
  rw [low_signed _ _ _ _ sep, ← sum_erase_add _ _ hz] at ht
  simp only [Int.cast_zero,zero_mul,AddChar.map_zero_eq_one,one_mul,numerical_zero,Complex.ofReal_inv,Complex.ofReal_natCast,← div_eq_inv_mul] at ht
  convert ht using 2; ring

/-- The smoothing scale incurs no additional floor loss at *any* modulus. -/
theorem radius_price {N s : ℕ} {L : ℝ} (hN : 0 < N) (hL : 1 ≤ L) :
    (s:ℝ)/((radius N L:ℝ)+1) ≤ (s:ℝ)/N * L^3 := by
  have e := (window_scale 0 hN hL).2.2
  have nn : (0:ℝ)<N := by exact_mod_cast hN
  have a : 1/((radius N L:ℝ)+1) ≤ L^3/N := by
    rw [div_le_div_iff₀ (by positivity) nn]; linarith
  calc _ = (s:ℝ)*(1/((radius N L:ℝ)+1)) := by ring
       _ ≤ (s:ℝ)*(L^3/N) := mul_le_mul_of_nonneg_left a (by positivity)
       _ = _ := by ring

/-- Upper bound for the dyadic owner Lipschitz constant after radius selection. -/
theorem radius_width_ratio {N : ℕ} (k : ℕ) {L : ℝ} (hN : 0 < N) (hL : 1 ≤ L) :
    (width N (radius N L) k : ℝ)/((radius N L:ℝ)+1) ≤ L^3+k := by
  rw [div_le_iff₀ (by positivity),width,Nat.cast_add,Nat.cast_mul]
  linarith only [(window_scale 0 hN hL).2.2, Nat.cast_nonneg (α := ℝ) k]

/-- A finite `ℓ¹` coefficient budget can be charged *after* bounding each cell;
complex signs, masks and even its modulus may vary from term to term. -/
theorem charge {ι : Type*} (I : Finset ι) (c E : ι → ℂ) {a : ℝ}
    (hE : ∀ i ∈ I, ‖E i‖ ≤ a) : ‖∑ i ∈ I, c i * E i‖ ≤ (∑ i ∈ I, ‖c i‖) * a := by
  rw [sum_mul]; exact norm_sum_le_of_le _ fun i hi => by rw [norm_mul]; gcongr; exact hE i hi

/-- The absolute high-mode mass for `s ≤ 8 N W²`, `H ≥ W⁴/2` (so `floor W⁴`
works for `W⁴≥2`). After an `O(TW²)` coefficient budget this is more than
sufficient: at `W=L^A`, `k=8`, the exponent after charging is `24-14A`. -/
theorem kept_budget {s : ℕ} [NeZero s] {N H : ℕ} (k : ℕ) {L W : ℝ} (hN : 0<N)
    (hL : 1 ≤ L) (hW : 0<W) (hk : 1≤k) (hH : 1≤H) (smax : (s:ℝ) ≤ 8*N*W^2)
    (cut : W^4/2 ≤ H) :
    ∑ h ∈ high s H, ‖numerical N (radius N L) k h.valMinAbs (s:ℝ)⁻¹‖ ≤
      2 * (16*L^3/W^2)^k := by
  have nn : (0:ℝ)<N := by exact_mod_cast hN
  have hp : (0:ℝ)<H := by exact_mod_cast (by omega : 0<H)
  apply (high_mass _ _ _ _ hk hH).trans; gcongr 2
  rw [← div_div]
  calc _ ≤ ((s:ℝ)/N*L^3)/(W^4/2) := div_le_div₀ (by positivity) (radius_price hN hL) (by positivity) cut
       _ ≤ ((8*N*W^2)/N*L^3)/(W^4/2) := by gcongr
       _ = _ := by field_simp; ring

/-- Dropped/shared designated pole: all nonzero coefficients may be discarded
when the physical conductor is shortened. `V` denotes the saving (e.g. `L^α`). -/
theorem dropped_budget {s : ℕ} [NeZero s] {N : ℕ} (k : ℕ) {L W V : ℝ} (hN : 0<N)
    (hL : 1 ≤ L) (hV : 0<V) (hk : 1≤k) (smax : (s:ℝ) ≤ 8*N*W^2/V) :
    ∑ h ∈ univ.erase (0:ZMod s), ‖numerical N (radius N L) k h.valMinAbs (s:ℝ)⁻¹‖ ≤
      4 * (8*L^3*W^2/V)^k := by
  have nn : (0:ℝ)<N := by exact_mod_cast hN
  apply (nonzero_mass _ _ _ hk).trans; gcongr 2
  calc _ ≤ (s:ℝ)/N*L^3 := radius_price hN hL
       _ ≤ (8*N*W^2/V)/N*L^3 := by gcongr
       _ = _ := by field_simp

end
end Erdos970.Research.ClassSmooth126
