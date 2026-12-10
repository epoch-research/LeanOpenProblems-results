import Submission.R970.Tail3Harmonic
import Submission.R970.Tail3Deps.SieveProgression

/-! # Total cost of the selected lanes on a filled sift

The only Selberg estimate called in this file is `SieveUpper.sifted_progression_le`
(p5). The principal term is summed with its *individual* `H/q` for each lane;
there is just one additive rounding and sieve error per selected lane.
-/

namespace Erdos970.Tail3
open Finset Filter Real SieveUpper
noncomputable section
attribute [local instance] Classical.propDecidable

/-- All struck offsets, counted without multiplicity. `sifted H z r` removes the
filled inclusive segment `p ≤ z` using exactly these same forbidden labels. -/
def hitOffsets (H z : ℕ) (P : Finset ℕ) (r : ∀ p : ℕ, ZMod p) : Finset ℕ :=
  (sifted H z r).filter fun i : ℕ => ∃ p ∈ P, (i : ZMod p) = r p

/-- Union bound retaining the size of each individual outlying modulus.
Adapted from p5's `card_le_lane_sum_of_cover`; no cover hypothesis is needed. -/
theorem hitOffsets_le_sum {H z : ℕ} {t : ℝ} (ht : 1 < t) (htz : t ≤ z)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (r : ∀ p : ℕ, ZMod p) :
    ((hitOffsets H z P r).card : ℝ) ≤ ∑ q ∈ P.filter (z < ·),
      (2 * ((H / q + 1 : ℕ) : ℝ) / log t + t * (1 + log t)^3) := by
  let A := sifted H z r
  let S := P.filter (z < ·)
  let hit (q : ℕ) := A.filter fun i : ℕ => (i : ZMod q) = r q
  have hsub : hitOffsets H z P r ⊆ S.biUnion hit := by
    intro i hi
    obtain ⟨hiA, p, hpP, hpi⟩ := mem_filter.mp hi
    have hbig : z < p := by
      by_contra! hle
      apply (mem_filter.mp hiA).2 p _ hpi
      simpa using Nat.mem_primesLE.mpr ⟨hle, hp p hpP⟩
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpP, hbig⟩, mem_filter.mpr ⟨hiA, hpi⟩⟩
  have hsum : ((hitOffsets H z P r).card : ℝ) ≤ ∑ q ∈ S, ((hit q).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  apply hsum.trans (sum_le_sum ?_)
  intro q hq
  obtain ⟨hqP, hqz⟩ := mem_filter.mp hq
  exact sifted_progression_le H q (hp q hqP) (r q) r z t ht htz (htz.trans_lt (by exact_mod_cast hqz))

/-- Additive price of rounding plus the Selberg remainders, for `t = √k`. -/
private theorem rounding {K L : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (h5 : L^5 ≤ √K) :
    (4/L + √K * (1+L/2)^3) * L^2 ≤ 12*K := by
  let s := √K
  have hK0 := zero_lt_one.trans_le hK
  have hs1 : 1 ≤ s := by simpa [s] using sqrt_le_sqrt hK
  have hs := zero_lt_one.trans_le hs1
  have hL0 := zero_lt_one.trans_le hL
  have h1 : L ≤ s*L^5 := (le_self_pow₀ hL (by decide : 5 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) hs1)
  have h3 : (1+L/2)^3 ≤ (2*L)^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  calc _ = 4*L + s*(1+L/2)^3*L^2 := by dsimp [s]; field_simp
       _ ≤ 4*(s*L^5) + s*(2*L)^3*L^2 := by gcongr
       _ = 12*s*L^5 := by ring
       _ ≤ 12*s*s := by gcongr
       _ = 12*K := by rw [mul_assoc, ← sq, Real.sq_sqrt hK0.le]

/-- Finite sum estimate with explicit logarithm hypotheses. -/
theorem lane_sum_le {k H : ℕ} (hk : 1 < k) (hH : k^2 ≤ H) (hL : 1 ≤ log k)
    (hLL : 1 ≤ log (log k)) (h5 : (log k)^5 ≤ √(k : ℝ))
    (S : Finset ℕ) (hn : S.card ≤ k) (hp : ∀ p ∈ S, k ≤ p ∧ p.Prime) :
    (∑ q ∈ S, (2 * ((H / q + 1 : ℕ) : ℝ) / log √(k : ℝ) +
      √(k : ℝ) * (1 + log √(k : ℝ))^3)) ≤ 96 * (H : ℝ) * log (log k) / (log k)^2 := by
  let L := log (k : ℝ)
  let s := √(k : ℝ)
  let E := 4/L + s*(1+L/2)^3
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.le
  have hs : 0 ≤ s := sqrt_nonneg _
  have hE : 0 ≤ E := by unfold E; positivity
  have hHR : (k : ℝ)^2 ≤ H := by exact_mod_cast hH
  have hsize : (S.card : ℝ) ≤ k := Nat.cast_le.mpr hn
  have hR : (k : ℝ)*E ≤ 12*(H : ℝ)/L^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hL0)).mpr
    calc _ = (k : ℝ)*(E*L^2) := mul_assoc ..
         _ ≤ k*(12*(k : ℝ)) := mul_le_mul_of_nonneg_left (rounding hK1 hL h5) (Nat.cast_nonneg _)
         _ ≤ _ := by linarith only [hHR]
  have hrecip := selected_reciprocals hk hL hLL S hn hp
  have hsmall : 12*(H : ℝ)/L^2 ≤ 12*H*log L / L^2 := by
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hLL) (sq_nonneg L)
  rw [log_sqrt (Nat.cast_nonneg k)]
  calc _ ≤ ∑ q ∈ S, ((4*(H : ℝ)/L)*(1/(q : ℝ)) + E) := by
          apply sum_le_sum
          intro q _
          push_cast
          calc _ ≤ 2*((H : ℝ)/q+1)/(L/2) + s*(1+L/2)^3 := by gcongr; exact Nat.cast_div_le
               _ = _ := by unfold E; ring
       _ = (4*(H : ℝ)/L)*(∑ q ∈ S, 1/(q : ℝ)) + (S.card : ℝ)*E := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
       _ ≤ (4*(H : ℝ)/L)*(21*log L/L) + (k : ℝ)*E := by gcongr
       _ ≤ (4*(H : ℝ)/L)*(21*log L/L) + 12*H*log L/L^2 := add_le_add le_rfl (hR.trans hsmall)
       _ = 96*(H : ℝ)*log L/L^2 := by ring

private theorem eventually_small_logs : ∀ᶠ k : ℕ in atTop,
    4 ≤ k ∧ 1 ≤ log k ∧ 1 ≤ log (log k) ∧ (log k)^5 ≤ √(k : ℝ) := by
  have ha := (isLittleO_log_rpow_rpow_atTop 5 (by norm_num : 0 < (1/2 : ℝ))).bound zero_lt_one
  have hnat : Tendsto (fun k : ℕ => log k) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4, hnat.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp hnat).eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually ha]
    with k hk hL hLL h5
  refine ⟨hk, hL, hLL, ?_⟩
  simpa [sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg, log_natCast_nonneg,
    rpow_nonneg (Nat.cast_nonneg k)] using h5

/-- On a filled inclusive cutoff `z ≥ k-1`, with an arbitrary choice of prime
phases, this bounds the number of surviving offsets hit by selected primes.
Only the number of selected *outliers* is restricted. The length can be any
`H ≥ k²`; here the logarithms in the price are logarithms of `k`. -/
theorem eventually_hitOffsets_le : ∀ᶠ k : ℕ in atTop, ∀ H z : ℕ, k^2 ≤ H → k ≤ z+1 →
    ∀ (P : Finset ℕ) (r : ∀ p : ℕ, ZMod p), (∀ p ∈ P, p.Prime) → (P.filter (z < ·)).card ≤ k →
    ((hitOffsets H z P r).card : ℝ) ≤ 96 * (H : ℝ) * log (log k) / (log k)^2 := by
  filter_upwards [eventually_small_logs] with k ⟨hk,hL,hLL,h5⟩ H z hH hz P r hp hn
  have hK : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have ht1 : 1 < √(k : ℝ) := lt_sqrt_of_sq_lt (by linarith)
  have htz : √(k : ℝ) ≤ z := by
    have hzr : (k : ℝ) ≤ z + 1 := by exact_mod_cast hz
    have hz3 : (3 : ℝ) ≤ z := by linarith
    apply Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg z, ?_⟩
    nlinarith only [hzr, hz3, mul_nonneg (sub_nonneg.mpr hz3) (Nat.cast_nonneg (α := ℝ) z)]
  apply (hitOffsets_le_sum ht1 htz P hp r).trans
  exact lane_sum_le (by omega) hH hL hLL h5 _ hn fun p h => by
    obtain ⟨hP,hp'⟩ := mem_filter.mp h
    exact ⟨by omega, hp p hP⟩

end
end Erdos970.Tail3
