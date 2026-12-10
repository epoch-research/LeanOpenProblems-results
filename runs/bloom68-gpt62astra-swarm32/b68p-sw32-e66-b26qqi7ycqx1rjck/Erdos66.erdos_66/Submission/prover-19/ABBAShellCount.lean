import FormalConjecturesUtil

/-! # Concentration of the squared radius on a finite digit cube -/

namespace Erdos66.ABBA

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal Classical

/-- On the full base-`B` cube the number of words outside a shell of half-width
`L / B` is bounded by Hoeffding's inequality, with rate `2 / B^6`. -/
theorem shell_count_explicit (B : ℕ) (hB : 2 ≤ B) (L : ℕ) :
    ∃ μ : ℝ, (((univ : Finset (Fin L → Fin B)).filter fun x =>
      (L : ℝ) / B < |(∑ j : Fin L, ((x j : ℕ) : ℝ) ^ 2) - μ|).card : ℝ) ≤
      2 * (B : ℝ) ^ L * Real.exp (-(2 / (B : ℝ) ^ 6) * L) := by
  classical
  have hB' : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  let : NeZero B := ⟨by omega⟩
  let P := uniformOn (Set.univ : Set (Fin L → Fin B))
  let q (x : Fin B) : ℝ := ((x : ℕ) : ℝ) ^ 2
  let m (j : Fin L) := ∫ x : Fin L → Fin B, q (x j) ∂P
  let X (j : Fin L) (x : Fin L → Fin B) := q (x j) - m j
  let S (x : Fin L → Fin B) := ∑ j, X j x
  let c : ℝ≥0 := (‖(B : ℝ) ^ 2 - 0‖₊ / 2) ^ 2
  have hind : iIndepFun X P := by
    have hprod : P = Measure.pi (fun _ : Fin L => uniformOn (Set.univ : Set (Fin B))) := by
      simpa only [P, Set.pi_univ] using
        (uniformOn_pi (f := fun _ : Fin L => (Set.univ : Set (Fin B))))
    rw [hprod]
    exact iIndepFun_pi (X := fun j a => q a - m j)
      (fun _ => (measurable_of_countable _).aemeasurable)
  have hX (j : Fin L) : HasSubgaussianMGF (X j) c P := by
    apply hasSubgaussianMGF_of_mem_Icc (a := 0) (b := (B : ℝ) ^ 2)
      (X := fun x : Fin L → Fin B => q (x j)) (measurable_of_countable _).aemeasurable
    refine ae_of_all _ fun x => ⟨sq_nonneg _, ?_⟩
    have hj : ((x j : ℕ) : ℝ) ≤ B := by exact_mod_cast (x j).isLt.le
    dsimp [q]
    gcongr
  have hS : HasSubgaussianMGF S (∑ _j : Fin L, c) P :=
    HasSubgaussianMGF.sum_of_iIndepFun hind (fun j _ => hX j)
  let r : ℝ := L / (B : ℝ)
  have hr : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hB'.le
  let E := (univ : Finset (Fin L → Fin B)).filter fun x => r < |S x|
  have hsub : (↑E : Set (Fin L → Fin B)) ⊆ {x | r ≤ S x} ∪ {x | r ≤ (-S) x} := by
    intro x hx
    have hx' : r < |S x| := (mem_filter.mp hx).2
    simpa only [Set.mem_union, Set.mem_ofPred_eq, Pi.neg_apply, ← le_abs] using hx'.le
  have htail : P.real E ≤ 2 * Real.exp (-(r ^ 2) / (2 * (∑ _j : Fin L, c))) := by
    calc
      P.real E ≤ P.real ({x | r ≤ S x} ∪ {x | r ≤ (-S) x}) := measureReal_mono hsub
      _ ≤ P.real {x | r ≤ S x} + P.real {x | r ≤ (-S) x} := measureReal_union_le ..
      _ ≤ _ := by simpa [two_mul] using add_le_add (hS.measure_ge_le hr) (hS.neg.measure_ge_le hr)
  have hcard : P.real E = (E.card : ℝ) / (B : ℝ) ^ L := by
    simp [P, Measure.real, uniformOn_univ, Measure.count_apply_finset]
  have he : -(r ^ 2) / (2 * (∑ _j : Fin L, c : ℝ≥0)) = -(2 / (B : ℝ) ^ 6) * L := by
    dsimp [r, c]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, sub_zero,
      Real.norm_of_nonneg (sq_nonneg _), NNReal.coe_ofNat]
    by_cases hL : L = 0
    · simp [hL]
    · have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL
      field_simp
  rw [hcard, he] at htail
  have hcount := (div_le_iff₀ (pow_pos hB' L)).mp htail
  refine ⟨∑ j, m j, ?_⟩
  simpa only [E, r, S, X, q, sum_sub_distrib, mul_right_comm (2 : ℝ)] using hcount

/-- Fixed-base shell concentration with an exponential rate uniform in the length. -/
theorem shell_count (B : ℕ) (hB : 2 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℕ, ∃ μ : ℝ,
      (((univ : Finset (Fin L → Fin B)).filter fun x =>
        (L : ℝ) / B < |(∑ j : Fin L, ((x j : ℕ) : ℝ) ^ 2) - μ|).card : ℝ) ≤
        2 * (B : ℝ) ^ L * Real.exp (-ε * L) := by
  have hB' : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  exact ⟨2 / (B : ℝ) ^ 6, by positivity, shell_count_explicit B hB⟩

end Erdos66.ABBA
