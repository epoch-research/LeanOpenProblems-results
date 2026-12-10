import Submission.FlatCyclePhysical
import Submission.FlatSampling

/-! # Contraction of the four delta-supported edges of the scalar trace

A pointwise four-row estimate. No moment independence, normalization, positivity or
coprimality assumption is used here. The four row twists can be arbitrary complex
numbers of modulus one, raised to signed integer powers. -/

namespace Erdos773.FlatCycle
noncomputable section
open Finset Erdos773.FlatCycleMix Erdos773.FlatTableFourier
open scoped ComplexConjugate

/-- A row with a prescribed signed increment and its value at the left vertex. -/
def edge (h : ℤ) (v : ℤ → ℂ) (x y : ℤ) : ℂ := if y-x=h then v x else 0

/-- The free left vertices whose three forced rectangle partners are all in `I`. -/
def fiber (I : Finset ℤ) (h : Fin 4 → ℤ) : Finset ℤ :=
  I.filter (fun x ↦ x+h 0 ∈ I ∧ x+h 0-h 1 ∈ I ∧ x+h 2 ∈ I)

theorem fiber_subset (I : Finset ℤ) (h : Fin 4 → ℤ) : fiber I h ⊆ I := filter_subset ..

/-- Endpoint order in the rectangle. In this statement the basepoint dependence is
fixed *before* imposing the `0+3=1+2` compatibility of the four signed lags. -/
theorem cycle_edge (I : Finset ℤ) (h : Fin 4 → ℤ) (v : Fin 4 → ℤ → ℂ) :
    cycle I (fun i ↦ edge (h i) (v i)) = if h 0+h 3=h 1+h 2 then
      ∑ x ∈ fiber I h, v 0 x * conj (v 1 (x+h 0-h 1)) * conj (v 2 x) * v 3 (x+h 0-h 1)
      else 0 := by
  classical
  let g (x : ℤ) := v 0 x * conj (v 1 (x+h 0-h 1)) * conj (v 2 x) * v 3 (x+h 0-h 1)
  have contract (x y u z : ℤ) :
      edge (h 0) (v 0) x y * conj (edge (h 1) (v 1) u y) *
        conj (edge (h 2) (v 2) x z) * edge (h 3) (v 3) u z =
      (if y=x+h 0 then (if u=x+h 0-h 1 then (if z=x+h 2 then
        (if h 0+h 3=h 1+h 2 then g x else 0) else 0) else 0) else 0) := by
    by_cases hy : y=x+h 0
    · subst y
      by_cases hu : u=x+h 0-h 1
      · subst u
        by_cases hz : z=x+h 2
        · subst z
          simp only [edge, add_sub_cancel_left, sub_sub_cancel, ite_true, g]
          simp only [show x+h 2-(x+h 0-h 1)=h 3 ↔ h 0+h 3=h 1+h 2 by omega]
          split_ifs <;> simp
        · have hne : z-x≠h 2 := by omega
          simp [edge, hz, hne]
      · have hne : (x+h 0)-u ≠ h 1 := by omega
        simp [edge, hu, hne]
    · have hne : y-x≠h 0 := by omega
      simp [edge, hy, hne]
  simp only [cycle, contract]
  have select (x : ℤ) :
      (∑ y ∈ I, ∑ u ∈ I, ∑ z ∈ I, (if y=x+h 0 then (if u=x+h 0-h 1 then
        (if z=x+h 2 then (if h 0+h 3=h 1+h 2 then g x else 0) else 0) else 0) else 0)) =
      (if x+h 0 ∈ I ∧ x+h 0-h 1 ∈ I ∧ x+h 2 ∈ I ∧ h 0+h 3=h 1+h 2 then g x else 0) := by
    simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq']
    split_ifs <;> simp_all
  simp_rw [select]
  by_cases hE : h 0+h 3=h 1+h 2
  · simp only [hE, ite_true, and_true, fiber, sum_filter, g]
  · simp only [hE, ite_false, and_false, sum_const_zero]

/-- The forced vertices are translates of the free vertex; the remaining set is
exactly one interval, which can in particular be empty. -/
theorem fiber_Icc (a b : ℤ) (h : Fin 4 → ℤ) : fiber (Icc a b) h =
    Icc (max (max a (a-h 0)) (max (a-h 0+h 1) (a-h 2)))
        (min (min b (b-h 0)) (min (b-h 0+h 1) (b-h 2))) := by
  ext x; simp only [fiber, mem_filter, mem_Icc, max_le_iff, le_min_iff]; omega

/-- A finite compatible rectangle has at most one summand per free vertex. -/
theorem cycle_edge_crude (I : Finset ℤ) (h : Fin 4 → ℤ) (v : Fin 4 → ℤ → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hv : ∀ i x, ‖v i x‖ ≤ B) :
    ‖cycle I (fun i ↦ edge (h i) (v i))‖ ≤ (I.card : ℝ)*B^4 := by
  rw [cycle_edge]; split_ifs
  · apply (norm_sum_le ..).trans
    calc
      _ ≤ ((fiber I h).card:ℝ)*B^4 := by
        rw [← nsmul_eq_mul, ← sum_const]; apply sum_le_sum; intro x _
        simp only [norm_mul, Complex.norm_conj]; rw [show B^4=B*B*B*B by ring]; gcongr <;> exact hv ..
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (fiber_subset I h)) (by positivity)
  · rw [norm_zero]; positivity


/-- A scalar twist times a row table, evaluated with the actual signed integer
exponent (and ordinary residue of the basepoint). -/
def twisted {s : ℕ} (c : ZMod s → ℂ) (ξ : ℂ) (x : ℤ) : ℂ := c x * ξ^x

/-- Product-of-periods divided by their lcm, not rounded down in ℝ. -/
def overlap (s : Fin 4 → ℕ) : ℝ := (∏ i, s i : ℕ) / (period s : ℝ)

theorem overlap_nonneg (s : Fin 4 → ℕ) : 0 ≤ overlap s := by unfold overlap; positivity

private theorem four_conv (s : Fin 4 → ℕ) [(i : Fin 4) → NeZero (s i)]
    (c : (i : Fin 4) → ZMod (s i) → ℂ) (ξ : Fin 4 → ℂ) (hξ : ∀ i, ‖ξ i‖=1)
    {τ : ℝ} (hc : ∀ i k, ‖coeff (c i) k‖ ≤ τ) (u a b : ℤ) :
    ‖∑ x ∈ Icc a b, twisted (c 0) (ξ 0) x * conj (twisted (c 1) (ξ 1) (x+u)) *
      conj (twisted (c 2) (ξ 2) x) * twisted (c 3) (ξ 3) (x+u)‖ ≤
    overlap s * τ^4 * (((Icc a b).card:ℝ)+4*(period s:ℝ)^2) := by
  classical
  let off : Fin 4 → ℤ := ![0,u,0,u]
  let signs : Fin 4 → Bool := ![false,true,true,false]
  let F (x : ℤ) := ∏ i, if signs i then conj (c i ((x+off i : ℤ) : ZMod (s i)))
    else c i ((x+off i : ℤ) : ZMod (s i))
  let z := ξ 0 * conj (ξ 1) * conj (ξ 2) * ξ 3
  let v := (conj (ξ 1))^u * (ξ 3)^u
  have hn (i : Fin 4) : ξ i ≠ 0 := fun he ↦ by simpa [he] using hξ i
  have hv : ‖v‖=1 := by simp only [v,norm_mul,norm_zpow,Complex.norm_conj,hξ,one_zpow,one_mul]
  have hz : ‖z‖=1 := by simp only [z,norm_mul,Complex.norm_conj,hξ,one_mul]
  have HE (x : ℤ) : twisted (c 0) (ξ 0) x * conj (twisted (c 1) (ξ 1) (x+u)) *
      conj (twisted (c 2) (ξ 2) x) * twisted (c 3) (ξ 3) (x+u) = v * (z^x * F x) := by
    simp only [twisted, v, z, F, Fin.prod_univ_four, mul_zpow, zpow_add₀ (hn _), map_mul, map_zpow₀]
    change _ = _ * (_ * ((c 0 ↑(x+0)) * conj (c 1 ↑(x+u)) * conj (c 2 ↑(x+0)) * c 3 ↑(x+u)))
    simp only [add_zero]; ring
  simp_rw [HE, ← mul_sum]; rw [norm_mul,hv,one_mul]
  obtain ⟨C,hF,hC⟩ := fourTable_expansion_conj s c off signs hc
  exact FlatSampling.flat_sum_Icc F C hF hC z hz a b

/-- Fixed four-row estimate, uniform in each separate unit twist and in all
signed lag increments. The actual number of free vertices in the good term is
retained; the coarser corollary replaces it with the interval length. -/
theorem cycle_twisted (a b : ℤ) (h : Fin 4 → ℤ) (s : Fin 4 → ℕ)
    [(i : Fin 4) → NeZero (s i)] (c : (i : Fin 4) → ZMod (s i) → ℂ)
    (ξ : Fin 4 → ℂ) (hξ : ∀ i, ‖ξ i‖=1) {τ : ℝ} (hc : ∀ i k, ‖coeff (c i) k‖ ≤ τ) :
    ‖cycle (Icc a b) (fun i ↦ edge (h i) (twisted (c i) (ξ i)))‖ ≤
      overlap s * τ^4 * (((fiber (Icc a b) h).card:ℝ) + 4*(period s:ℝ)^2) := by
  rw [cycle_edge]; split_ifs
  · rw [fiber_Icc]
    simpa only [add_sub_assoc] using four_conv s c ξ hξ hc (h 0-h 1)
      (max (max a (a-h 0)) (max (a-h 0+h 1) (a-h 2)))
      (min (min b (b-h 0)) (min (b-h 0+h 1) (b-h 2)))
  · rw [norm_zero]; unfold overlap; positivity

theorem cycle_twisted_le (a b : ℤ) (h : Fin 4 → ℤ) (s : Fin 4 → ℕ)
    [(i : Fin 4) → NeZero (s i)] (c : (i : Fin 4) → ZMod (s i) → ℂ)
    (ξ : Fin 4 → ℂ) (hξ : ∀ i, ‖ξ i‖=1) {τ : ℝ} (hc : ∀ i k, ‖coeff (c i) k‖ ≤ τ)
    {D : ℝ} (hD : 4*(period s:ℝ)^2 ≤ D) :
    ‖cycle (Icc a b) (fun i ↦ edge (h i) (twisted (c i) (ξ i)))‖ ≤
      ((((Icc a b).card:ℝ)+D) * τ^4) * overlap s := by
  apply (cycle_twisted a b h s c ξ hξ hc).trans
  conv_rhs => rw [mul_comm, mul_comm _ (τ^4), ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (overlap_nonneg s) (by positivity))
  exact add_le_add (by exact_mod_cast card_le_card (fiber_subset (Icc a b) h)) hD

end
end Erdos773.FlatCycle
