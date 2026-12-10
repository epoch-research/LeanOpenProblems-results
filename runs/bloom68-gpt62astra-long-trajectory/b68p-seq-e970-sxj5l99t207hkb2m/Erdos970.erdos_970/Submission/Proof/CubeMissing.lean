import Submission.Proof.CubePressure
import Submission.Proof.CubeRotate

/-! # Necessary prime labels in a quadratic cover

When a band label is not a divisor of the modulus, its physical residue
relative to the interval can be moved by a common CRT translation that
preserves the cover and the cube seed. At a cheap cover the average cap
of these light phases is strictly less than the required first-hit density.
-/
namespace Erdos970.Research.Brun.Edge.Pressure
open Finset Filter Real
noncomputable section

def missing (T : ℝ) (n : ℕ) : Finset ℕ := (band T).filter (fun p => ¬p ∣ n)

/-- The lower band endpoint gives a uniform numerical margin. -/
theorem cap_three {T : ℝ} {p : ℕ} (hT : 1 < T) (hp : p ∈ band T) :
    3 * primaryUnit T * (p:ℝ)⁻¹ ≤ 2 * primaryUnit (T/p) := by
  obtain ⟨hprime,hlo,hhi⟩ := (mem_edgeChildren_param_iff hT le_rfl (by norm_num : (2 : ℝ) ≤ 3)).mp hp
  have hv : 0 < childParam T p := by linarith only [hlo]
  have hg : 0 < primaryUnit T := div_pos (zero_lt_one.trans hT) (log_pos hT)
  have hr : (3/2 : ℝ) ≤ 1+1/childParam T p := by
    linarith only [one_div_le_one_div_of_le hv (by linarith only [hhi] : childParam T p ≤ 2)]
  have hratio := primaryUnit_child_ratio hT hprime hv
  have he := div_le_div_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) p)
  rw [← hratio, le_div_iff₀ hg] at he
  rw [div_eq_mul_inv] at he
  linarith only [he]

/-- At **every** sufficiently large covered length and with any positive
modulus of the prescribed budget, the harmonic mass of unused labels is
small. All labels need not be used; the assertion is about reciprocal mass. -/
theorem missing_mass_small (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop,
    ∀ {k n : ℕ}, k ≤ m.sqrt → 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, Sharp.Covered n a m → ∑ p ∈ missing m n, (p:ℝ)⁻¹ ≤ ε := by
  filter_upwards [covered_variation ε hε,covered_cube_upper,eventually_gt_atTop (1:ℕ)] with m hvar hU hm
  intro k n hk hn hc a hcov
  let R := missing m n
  let r := ⌊(m:ℝ)^(1/3 : ℝ)⌋₊
  have hR (p) (hp : p ∈ R) : p.Prime ∧ r < p ∧ ¬ p ∣ n := by
    obtain ⟨hB,hnp⟩ := mem_filter.mp hp
    obtain ⟨hpr,hy,_⟩ := mem_edgeChildren.mp hB
    exact ⟨hpr, (Nat.floor_lt (rpow_nonneg (Nat.cast_nonneg _) _)).mpr hy, hnp⟩
  obtain ⟨a', -, _, hsum, hcover⟩ := CubeRotate.exists_rotate m hn a hR
  have hu := hU hk hn hc a hcov
  have hv := hvar hk hn hc a' (hcover hcov)
  have hm' : 1 < (m:ℝ) := Nat.one_lt_cast.mpr hm
  have hg : 0 < primaryUnit m := div_pos (zero_lt_one.trans hm') (log_pos hm')
  have hb : R ⊆ band m := filter_subset ..
  have h₁ : (3 * primaryUnit m) * (∑ p ∈ R, (p:ℝ)⁻¹) ≤ ∑ p ∈ R, 2 * primaryUnit (m/p) := by
    rw [mul_sum]; exact sum_le_sum fun p hp => cap_three hm' (hb hp)
  have h₂ : (∑ p ∈ R, 2 * primaryUnit (m/p)) - (∑ p ∈ R, firstHit a' m p) ≤ ε * primaryUnit m := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ p ∈ R, |firstHit a' m p - 2 * primaryUnit (m/p)| := sum_le_sum fun p _ => by
        rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => abs_nonneg _)).trans hv
  have h₃ : (∑ p ∈ R, firstHit a' m p) ≤ 2 * primaryUnit m * (∑ p ∈ R, (p:ℝ)⁻¹) :=
    hsum.trans (mul_le_mul_of_nonneg_right hu (sum_nonneg fun _ _ => by positivity))
  change (∑ p ∈ R, (p:ℝ)⁻¹) ≤ ε
  apply le_of_mul_le_mul_right (a := primaryUnit m) _ hg
  linarith only [h₁,h₂,h₃]

/-- In particular any fixed positive reciprocal deficit on the natural band
ensures a coprime in the first `k²` offsets, for all sufficiently large `k`. -/
theorem quadratic_if_missing (η : ℝ) (hη : 0 < η) : ∀ᶠ k : ℕ in atTop,
    ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k → η ≤ ∑ p ∈ missing (k^2 : ℕ) n, (p:ℝ)⁻¹ →
    ∀ a : ℤ, ∃ i : ℕ, i < k^2 ∧ (a + i).natAbs.Coprime n := by
  have h := missing_mass_small (η/2) (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop M] with k hk
  intro n hn hc hmissing a
  by_contra! hcov
  have hsq : k ≤ k^2 := Nat.le_self_pow (by decide) k
  have hk' : k ≤ (k^2).sqrt := Nat.le_sqrt'.mpr le_rfl
  have he := hM (k^2) (hk.trans hsq) hk' hn hc a hcov
  linarith only [he,hmissing,hη]

end
end Erdos970.Research.Brun.Edge.Pressure
