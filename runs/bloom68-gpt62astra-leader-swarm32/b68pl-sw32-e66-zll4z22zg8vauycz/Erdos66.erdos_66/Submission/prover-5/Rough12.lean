import Submission.Partial12

namespace Erdos66.PeriodicTransfer
open Finset

/-- Left endpoint of the macro cell containing `i`. -/
def cellStart (P i : ℕ) : ℕ := i / P * P

lemma cellStart_le (P i : ℕ) : cellStart P i ≤ i := Nat.div_mul_le_self ..

lemma cellStart_pos {P i : ℕ} (hP : 0 < P) (hi : P ≤ i) : 0<cellStart P i :=
  Nat.mul_pos (Nat.div_pos hi hP) hP

/-- Relative distortion of replacing a summand by its coarse cell start; the
cut and period bound are common to all nearby chart types. -/
lemma cellStart_ratio {P U cut i : ℕ} (hP : 0 < P) (hU : P ≤ U) (hcut : 2*U ≤ cut) (hi : cut ≤ i) :
    (i:ℝ) ≤ (1 + 2*(U:ℝ)/cut)*cellStart P i := by
  have hmod : i%P < P := Nat.mod_lt _ hP
  have hr : i = cellStart P i + i%P := (Nat.div_add_mod i P).symm.trans (by simp [cellStart, Nat.mul_comm])
  have hu : i%P ≤ U := by omega
  have hac : cut ≤ 2 * cellStart P i := by omega
  have hcut' : (0:ℝ)<cut := by exact_mod_cast (by omega : 0<cut)
  have hac' : (cut:ℝ) ≤ 2*cellStart P i := by exact_mod_cast hac
  have hr' : (i:ℝ) ≤ cellStart P i + U := by exact_mod_cast (by omega : i ≤ cellStart P i + U)
  have huc := mul_le_mul_of_nonneg_left hac' (Nat.cast_nonneg (α:=ℝ) U)
  apply hr'.trans
  rw [add_mul, one_mul, add_le_add_iff_left, div_mul_eq_mul_div, le_div_iff₀ hcut']
  linarith only [huc]

/-- Consequence of the within-bin ratio estimate for the f81 weight (or any
weight meeting the same estimate). -/
lemma coarseWeight_ratio {w : ℕ → ℝ} (hlocal : ∀ {i j : ℕ} {C : ℝ}, 0 < i → i ≤ j →
      1 ≤ C → (j:ℝ) ≤ C*i → w j ≤ C*w i ∧ w i ≤ C*w j)
    {P U cut i : ℕ} (hP : 0 < P) (hU : P ≤ U) (hcut : 2*U ≤ cut) (hi : cut ≤ i) :
    let C : ℝ := 1+2*(U:ℝ)/cut
    w i ≤ C * w (cellStart P i) ∧ w (cellStart P i) ≤ C * w i := by
  intro C
  exact hlocal (cellStart_pos hP (by omega)) (cellStart_le ..) (by dsimp [C]; exact le_add_of_nonneg_right (by positivity))
    (cellStart_ratio hP hU hcut hi)

lemma perturbed_product_bound {p q a b R : ℝ} (hR : 1 ≤ R) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ R*p) (hb' : b ≤ R*q)
    (hp' : p ≤ R*a) (hq' : q ≤ R*b) :
    |a*b - p*q| ≤ (R^2-1)*(p*q) := by
  have hR₀ : 0 ≤ R := by linarith
  have ht := mul_le_mul ha' hb' hb (mul_nonneg hR₀ hp)
  have ht' := mul_le_mul hp' hq' hq (mul_nonneg hR₀ ha)
  have hh : 1 ≤ R^2 := by nlinarith [sq_nonneg (R-1)]
  -- p*q ≤ R²*a*b implies a*b ≥ p*q / R².
  have hlower : p*q/R^2 ≤ a*b := (div_le_iff₀ (by positivity : 0<R^2)).mpr (by linarith only [ht'])
  have hinv : 1-(R^2-1) ≤ 1/R^2 := by
    rw [le_div_iff₀ (by positivity : 0 < R^2)]; nlinarith [sq_nonneg (R^2-1)]
  have hlower' := mul_le_mul_of_nonneg_right hinv (mul_nonneg hp hq)
  rw [abs_le]
  constructor
  · rw [one_div, inv_mul_eq_div] at hlower'
    linarith only [hlower', hlower]
  · linarith only [ht]

/-- Smooth transfer with uncertain/approximated per-representation probabilities. -/
lemma substitute_window_weights {f v z : ℕ → ℝ} {a ℓ : ℕ} {ρ δ E : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hδ : 0 ≤ δ)
    (hper : |block (fun i ↦ v i*f i) a ℓ - block v a ℓ| ≤ ρ*block v a ℓ + E)
    (hz : ∀ i ∈ Ico a (a+ℓ), |z i-v i| ≤ δ*v i) :
    |block (fun i ↦ z i*f i) a ℓ - block v a ℓ| ≤
      (ρ+δ*(1+ρ))*block v a ℓ + (1+δ)*E := by
  have hadd : |block (fun i ↦ z i*f i) a ℓ - block (fun i ↦ v i*f i) a ℓ| ≤
      δ*block (fun i ↦ v i*f i) a ℓ := by
    simp only [block, ← sum_sub_distrib, mul_sum]
    apply (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro i hi
    rw [← sub_mul, abs_mul,abs_of_nonneg (hf _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hz _ (mem_Ico.mpr ⟨Nat.le_add_right ..,by simp at hi; omega⟩)) (hf _)
  have htg := abs_sub_le (block (fun i ↦ z i*f i) a ℓ) (block (fun i ↦ v i*f i) a ℓ) (block v a ℓ)
  have hupper := mul_le_mul_of_nonneg_left (abs_le.mp hper).2 hδ
  linarith only [hadd,hper,htg,hupper]

/-- Coarse-cell probability weights may be substituted into the weighted
periodic transfer, for any two (possibly different) cell widths. Both are
assumed bounded by `U`, much smaller than the cut. The left side is the
independent-pair mean after factoring out template densities. -/
theorem block_coarse_arch_error_normalized {f A : ℕ → ℝ} {P U P₁ P₂ : ℕ} {ρ : ℝ}
    (hP : 0 < P) (hper : Function.Periodic f P) (hf : ∀ j, 0 ≤ f j)
    (hflat : |block f 0 P/(P:ℝ)-1| ≤ ρ)
    (hA : Antitone A) (hAn : ∀ j, 0 ≤ A j) (hAb : ∀ j, A j ≤ 1/Real.sqrt (j+1:ℝ))
    (hlocal : ∀ {i j : ℕ} {C : ℝ}, 0 < i → i ≤ j → 1 ≤ C → (j:ℝ) ≤ C*i →
       profile A j ≤ C*profile A i ∧ profile A i ≤ C*profile A j)
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hU₁ : P₁ ≤ U) (hU₂ : P₂ ≤ U)
    {a ℓ n cut : ℕ} (hend : a+ℓ ≤ n+1) (hleft : cut ≤ a) (hright : cut+(a+ℓ) ≤ n+1)
    (hslack : 2*U ≤ cut) :
    let v := fun i ↦ profile A i * profile A (n-i)
    let z := fun i ↦ profile A (cellStart P₁ i) * profile A (cellStart P₂ (n-i))
    let δ : ℝ := (1+2*(U:ℝ)/cut)^2-1
    |block (fun i ↦ z i*f i) a ℓ - block v a ℓ| ≤
      (ρ+δ*(1+ρ))*block v a ℓ + (1+δ)*(3*(1+ρ)*(P:ℝ)/(cut+1:ℝ)*Real.log (n+1:ℝ)) := by
  intro v z δ
  have hn i : 0 ≤ profile A i := mul_nonneg (hAn _) (Real.sqrt_nonneg _)
  have hR : 1 ≤ 1+2*(U:ℝ)/cut := le_add_of_nonneg_right (by positivity)
  apply substitute_window_weights hf (by dsimp [δ]; nlinarith [sq_nonneg (2*(U:ℝ)/cut)])
    (block_arch_error_normalized hP hper hf hflat hA hAn hAb hend hleft hright)
  intro i hi
  simp only [mem_Ico] at hi
  rcases coarseWeight_ratio hlocal hP₁ hU₁ hslack (by omega : cut ≤ i) with ⟨h1,h2⟩
  rcases coarseWeight_ratio hlocal hP₂ hU₂ hslack (by omega : cut ≤ n-i) with ⟨h3,h4⟩
  exact perturbed_product_bound hR (hn _) (hn _) (hn _) (hn _) h2 h4 h1 h3

end Erdos66.PeriodicTransfer
