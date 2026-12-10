import Submission.FlatCycleRectangle

/-! # Fourth-power trace bound for the weighted lag correlation

The arithmetic input consists of two *unconditional* four-copy masses. The
weights on the original row set need not sum to one, the four periods need
not be coprime, and each unit twist can depend on the entire sampled row.
There is no cyclic wrapping of the integer domain of the scalar word.
-/

namespace Erdos773.FlatCycle
noncomputable section
open Finset Erdos773.FlatCycleMix Erdos773.FlatTableFourier
open scoped ComplexConjugate

theorem period_four (s : Fin 4 → ℕ) :
    period s = (((s 0).lcm (s 1)).lcm (s 2)).lcm (s 3) := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd; intro j _
    fin_cases j
    · exact (Nat.dvd_lcm_left ..).trans ((Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_left ..))
    · exact (Nat.dvd_lcm_right ..).trans ((Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_left ..))
    · exact (Nat.dvd_lcm_right ..).trans (Nat.dvd_lcm_left ..)
    · exact Nat.dvd_lcm_right ..
  · apply Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd ?_ ?_) ?_) ?_ <;> apply Finset.dvd_lcm (mem_univ _)

/-- Comparison with the native left-associated natural overlap used by the gcd
and fixed-four conditional lag bounds. -/
theorem overlap_eq_four (s : Fin 4 → ℕ) [(j : Fin 4) → NeZero (s j)] :
    overlap s = ((s 0*s 1*s 2*s 3 / (((s 0).lcm (s 1)).lcm (s 2)).lcm (s 3) : ℕ) : ℝ) := by
  unfold overlap
  have he : (period s:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (period s)
  rw [← period_four, ← Fin.prod_univ_four]
  exact (Nat.cast_div (show period s ∣ ∏ i, s i from Finset.lcm_dvd_prod univ s) he).symm

theorem period_le_of_cap (s : Fin 4 → ℕ) [(j : Fin 4) → NeZero (s j)]
    {Q : ℝ} (hs : ∀ i, (s i:ℝ) ≤ Q) : (period s:ℝ) ≤ Q^4 := by
  have hp : 0 < ∏ j, s j := prod_pos (fun j _ ↦ NeZero.pos (s j))
  have hQ : 0 ≤ Q := (Nat.cast_nonneg _).trans (hs 0)
  calc
    (period s:ℝ) ≤ ((∏ j, s j:ℕ):ℝ) := by exact_mod_cast Nat.le_of_dvd hp (lcm_dvd_prod univ s)
    _ ≤ _ := by rw [Nat.cast_prod, Fin.prod_univ_four, show Q^4=Q*Q*Q*Q by ring]; gcongr <;> first | positivity | apply hs

theorem period_error_le_of_cap (s : Fin 4 → ℕ) [(j : Fin 4) → NeZero (s j)]
    {Q : ℝ} (hs : ∀ i, (s i:ℝ) ≤ Q) : 4*(period s:ℝ)^2 ≤ 4*Q^8 := by
  rw [show Q^8=(Q^4)^2 by ring]; gcongr; exact period_le_of_cap s hs

variable {α : Type*}

/-- Exact fourth-power estimate with the separately supplied good and bad arithmetic
moments. `Jg` includes the real product-of-periods/lcm. `Jb` includes NO overlap.
The Fourier cap and sup cap are needed only on the supplied finite row set.
The exit condition follows from compact support of the original fixed word. -/
theorem trace_fourth (S : Finset α) (p : α → ℝ) (h : α → ℤ) (s : α → ℕ)
    [(i : α) → NeZero (s i)] (a b : ℤ) (N : ℕ) (f : ℤ → ℂ) (good : (Fin 4 → α) → Prop)
    {B τ D Jg Jb : ℝ} (hp : ∀ i ∈ S, 0 ≤ p i) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (fit : ∀ F : Fin 4 → ↥S, rectangle h (rows F) → good (rows F) →
      4*(period (fun j ↦ s (F j)) : ℝ)^2 ≤ D)
    (hJg : moment4 S p (fun t ↦ rectangle h t ∧ good t) (fun t ↦ overlap (fun j ↦ s (t j))) ≤ Jg)
    (hJb : mass4 S p (fun t ↦ rectangle h t ∧ ¬good t) ≤ Jb)
    (hexit : ∀ i ∈ S, ∀ x ∈ Icc a b, x+h i ∉ Icc a b → f (x+h i) = 0)
    (c : (i : α) → ZMod (s i) → ℂ) (ξ : α → ℂ) (hξ : ∀ i ∈ S, ‖ξ i‖=1)
    (hc : ∀ i ∈ S, ∀ k, ‖(s i:ℂ)⁻¹ * ZMod.dft (c i) k‖ ≤ τ)
    (hb : ∀ i ∈ S, ∀ r, ‖c i r‖ ≤ B) :
    ‖(∑ i ∈ S, (p i:ℂ) * ∑ x ∈ Icc a b, f (x+h i) * conj (f x) * c i x * (ξ i)^x) / (N:ℂ)‖^4 ≤
      ((∑ x ∈ Icc a b, ‖f x‖^2)/(N:ℝ))^4 *
      (((((Icc a b).card:ℝ)+D) * τ^4)*Jg + (((Icc a b).card:ℝ)*B^4)*Jb) := by
  classical
  let k (i : α) := edge (h i) (twisted (c i) (ξ i))
  let I := Icc a b
  have hcycle : ‖cycle I (fun _ ↦ kernel S p k)‖ ≤
      (((I.card:ℝ)+D)*τ^4)*Jg + ((I.card:ℝ)*B^4)*Jb := by
    apply norm_cycle_kernel_le_of_mass_bounds I S p k (rectangle h) good (fun t ↦ overlap (s ∘ t))
      hp (by positivity) (by positivity) _ _ _ hJg hJb
    · intro F hR
      change cycle I (fun j ↦ edge (h (F j)) (twisted (c (F j)) (ξ (F j)))) = 0
      change h (F 0) + h (F 3) ≠ h (F 1) + h (F 2) at hR
      rw [cycle_edge, if_neg hR]
    · intro F he hg
      let _ (j : Fin 4) : NeZero (s (F j)) := inferInstanceAs (NeZero (s (↑(F j) : α)))
      exact cycle_twisted_le a b (fun j ↦ h (F j)) (fun j ↦ s (F j)) (fun j ↦ c (F j))
        (fun j ↦ ξ (F j)) (fun j ↦ hξ _ (F j).property) (fun j z ↦ hc _ (F j).property z) (fit F he hg)
    · intro F _ _
      apply cycle_edge_crude I (fun j ↦ h (F j)) (fun j ↦ twisted (c (F j)) (ξ (F j))) hB
      intro j x
      simp only [twisted, norm_mul, norm_zpow, hξ _ (F j).property, one_zpow, mul_one]
      exact hb _ (F j).property _
  simpa only [Complex.ofReal_natCast] using norm_twisted_rows_div_pow_four_le I S p h s c ξ k f
    (N := (N:ℝ)) (by positivity) (fun _ _ _ _ _ _ ↦ rfl) hexit hcycle

end
end Erdos773.FlatCycle
