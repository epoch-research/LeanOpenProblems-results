import Submission.Col
import Submission.Mass
import Submission.SelCoeff
import Submission.SelBoundLin

/-!
# An upper bound for the ordinary sifted set

Use the unnormalized linear weights on the squarefree integers up to `D`.
The total rounding error from counting residue classes is bounded by the
square of their ℓ¹ norm. This allows `D` to be a constant multiple of `√x`,
without losing a `log log x` factor in the final error term.
-/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Finset Filter

namespace SelCoeff

/-- Grouping pairs by their lcm cannot increase the total absolute weight. -/
theorem sum_abs_weights_le (S : Finset ℕ) (u : ℕ → ℝ) (U : Finset ℕ) :
    ∑ m ∈ U, |weights S u m| ≤ (∑ i ∈ S, |u i|)^2 := by
  let g : ℕ × ℕ → ℕ := fun a ↦ Nat.lcm a.1 a.2
  calc
    _ ≤ ∑ m ∈ U, ∑ a ∈ S ×ˢ S with g a = m, |u a.1 * u a.2| :=
      sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ S ×ˢ S, |u a.1 * u a.2| :=
      sum_fiberwise_le_sum_of_sum_fiber_nonneg (g := g)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
    _ = _ := by simp only [sq, sum_mul_sum, sum_product, abs_mul]

/-- Evaluate the main term and pay at most one unit per absolute coefficient. -/
theorem weights_count_le {S : Finset ℕ} (hS : Family S) {x : ℝ} (hx : 0 ≤ x)
    (a : ℤ) {d : ℕ} (hd : 0 < d) (u : ℕ → ℝ) (U : Finset ℕ)
    (hU : ∀ m, weights S u m ≠ 0 → m ∈ U) :
    ∑ m ∈ U, weights S u m * countMod x a (d*m) ≤
      x/d * quad S u + (∑ i ∈ S, |u i|)^2 := by
  calc
    _ ≤ ∑ m ∈ U, (x/d * (weights S u m / m) + |weights S u m|) := by
      refine sum_le_sum fun m _ ↦ ?_
      by_cases hw : weights S u m = 0
      · simp [hw]
      obtain ⟨i, hi, j, hj, rfl⟩ := weights_support hw
      have hm := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hS.sf i hi).ne_zero (hS.sf j hj).ne_zero)
      have he := count_mod_bound hx a _ (Nat.mul_pos hd hm)
      rw [Nat.cast_mul, ← div_div] at he
      apply sub_le_iff_le_add'.mp
      rw [← mul_div_assoc, mul_comm (x/d), mul_div_assoc, ← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) he
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, weights_mean U hU]
      exact add_le_add le_rfl (sum_abs_weights_le S u U)

/-- The finite Selberg bound, also allowing a rough progression modulus `d`. -/
theorem col_le_family {S : Finset ℕ} (hS : Family S) {x : ℝ} (hx : 0 ≤ x)
    (a : ℤ) {d z : ℕ} (hd : 0 < d)
    (hs : ∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ i → p ∈ Nat.primesBelow z)
    (hr : ∀ p ∈ Nat.primesBelow z, ¬ p ∣ d) :
    (mass S)^2 * col x a d z ≤ x/d * mass S + (∑ i ∈ S, |lin S i|)^2 := by
  let U := (S ×ˢ S).image (fun a ↦ Nat.lcm a.1 a.2)
  have hU (m : ℕ) (hm : weights S (lin S) m ≠ 0) : m ∈ U := by
    obtain ⟨i, hi, j, hj, rfl⟩ := weights_support hm
    exact mem_image.mpr ⟨(i,j), mem_product.mpr ⟨hi, hj⟩, rfl⟩
  refine (col_le hS.one (lin_one S) x a d z hs hr U hU).trans ?_
  simpa only [quad_lin hS] using weights_count_le hS hx a hd (lin S) U hU

lemma family_interval {D : ℝ} (hD : 1 ≤ D) : Family ((seg D).filter Squarefree) := by
  refine ⟨mem_filter.mpr ⟨by simpa using hD, squarefree_one⟩,
    fun _ hi ↦ (mem_filter.mp hi).2, ?_⟩
  intro i j hi hd
  obtain ⟨hi, hsf⟩ := mem_filter.mp hi
  obtain ⟨hi0, hiD⟩ := mem_seg.mp hi
  have hji : (j:ℝ) ≤ i := by exact_mod_cast Nat.le_of_dvd hi0 hd
  exact mem_filter.mpr ⟨mem_seg.mpr ⟨Nat.pos_of_dvd_of_pos hd hi0, hji.trans hiD⟩,
    hsf.squarefree_of_dvd hd⟩

/-- Uniformly in the level `D < z`, the error before normalization is `O(D²)`. -/
theorem col_le_level : ∃ K : ℝ, 0 < K ∧ ∀ x D : ℝ, 0 ≤ x → 1 ≤ D →
    ∀ (a : ℤ) (d z : ℕ), 0 < d → D < z → (∀ p ∈ Nat.primesBelow z, ¬ p ∣ d) →
      let M := mass ((seg D).filter Squarefree)
      col x a d z ≤ (x/d)/M + K * D^2 / M^2 := by
  obtain ⟨C, hC, hlin⟩ := sum_abs_lin_le
  refine ⟨C^2, by positivity, fun x D hx hD a d z hd hz hr ↦ ?_⟩
  let S := (seg D).filter Squarefree
  have hS : Family S := family_interval hD
  have hsub : S ⊆ seg D := filter_subset _ _
  have hs (i : ℕ) (hi : i ∈ S) (p : ℕ) (hp : p.Prime) (hpi : p ∣ i) :
      p ∈ Nat.primesBelow z := by
    obtain ⟨hi0, hiD⟩ := mem_seg.mp (hsub hi)
    have hle : (p:ℝ) ≤ i := by exact_mod_cast Nat.le_of_dvd hi0 hpi
    exact Nat.mem_primesBelow.mpr ⟨Nat.cast_lt.mp ((hle.trans hiD).trans_lt hz), hp⟩
  have hM : 0 < mass S := by
    refine zero_lt_one.trans_le ?_
    simpa [mass] using single_le_sum (f := fun i : ℕ ↦ 1 / (i.totient : ℝ))
      (fun _ _ ↦ by positivity) hS.one
  have hD0 := zero_le_one.trans hD
  change col x a d z ≤ (x/d)/mass S + C^2 * D^2 / (mass S)^2
  apply (mul_le_mul_iff_right₀ (pow_pos hM 2)).mp
  calc
    _ ≤ _ := col_le_family hS hx a hd hs hr
    _ ≤ x/d * mass S + (C * D)^2 := add_le_add le_rfl
      ((sq_le_sq₀ (sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).mpr (hlin D hD0 S hS hsub))
    _ = _ := by field_simp

end SelCoeff

-- A bounded loss in the mass `M` costs only `O(x/L²)` when `L = log x`.
private lemma sel_normalize {x L A M K : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hL : 0 < L) (hlarge : 4*A ≤ L) (hM : L/2 - A ≤ M) :
    x/M + K * (√x/2)^2 / M^2 ≤ 2*x/L + (8*A + 4*K)*x/L^2 := by
  have hM4 : L/4 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hmain : x/M ≤ 2*x/L + 8*A*x/L^2 := by
    apply sub_le_iff_le_add'.mp
    rw [div_sub_div _ _ hM0.ne' hL.ne']
    calc
      _ ≤ 2*A*x / (M*L) := div_le_div_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_right hM hx]) (by positivity)
      _ ≤ 2*A*x / (L/4*L) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hM4 hL.le)
      _ = _ := by ring
  have herr : K * (√x/2)^2 / M^2 ≤ 4*K*x/L^2 := by
    rw [div_pow, sq_sqrt hx]
    calc
      _ ≤ K * (x/2^2) / (L/4)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((sq_le_sq₀ (by positivity) hM0.le).mpr hM4)
      _ = _ := by ring
  exact (add_le_add hmain herr).trans_eq (by ring)

/-- The level `√x/2` keeps every prime divisor strictly below `z` even in the
endpoint case `z = √x`, and has logarithm `(log x)/2 - log 2`. -/
theorem sel_bound : SelBound := by
  obtain ⟨K, hK, hc⟩ := SelCoeff.col_le_level
  obtain ⟨B, hB⟩ := mass_interval
  let A := B + log 2
  have hA : 0 ≤ A := add_nonneg ((abs_nonneg _).trans (hB 1 le_rfl)) (log_nonneg (by norm_num))
  refine ⟨8*A + 4*K, ?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (4*A))] with x hx hlarge
  intro a z hz
  have hx0 : 0 < x := by linarith
  have hL : 0 < log x := log_pos (by linarith)
  have hs : 2 ≤ √x := (le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  let D := √x/2
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hDz : D < z := by dsimp [D]; linarith
  have hM : log x/2 - A ≤ mass ((seg D).filter Squarefree) := by
    have hlogD : log D = log x/2 - log 2 := by
      rw [show D = √x/2 from rfl, log_div (sqrt_pos.mpr hx0).ne' (by norm_num), log_sqrt hx0.le]
    have h := (abs_le.mp (hB D hD)).1
    rw [hlogD] at h
    dsimp only [A]
    linarith
  have h := hc x D hx0.le hD a 1 z (by decide) hDz
    (fun p hp ↦ (Nat.prime_of_mem_primesBelow hp).not_dvd_one)
  simp only [Nat.cast_one, div_one] at h
  exact h.trans (sel_normalize hx0.le hA hK.le hL hlarge hM)

end E970
