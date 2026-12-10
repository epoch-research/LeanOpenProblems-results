import Submission.RandomFinite

/-! # Binomial concentration on the full finite coloring space

A test may look at just one color, or a union of colors. We compute its exponential
moment by finite products, then use scalar Markov; no independence of *tests* is assumed. -/

namespace EG.Random
noncomputable section
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} [NeZero m]

/-- The binomial mean for this test. -/
abbrev mean (Z : Finset V) (c : Finset (Fin m)) : ℝ := density c * sz Z

/-- Exact single-coordinate moment. -/
theorem avg_color_factor (c : Finset (Fin m)) (b : ℝ) :
    avg (fun i => if i ∈ c then b else 1) = 1 + density c * (b - 1) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h (i : Fin m) : (if i ∈ c then b else 1) = 1 + (if i ∈ c then b-1 else 0) := by
    split_ifs <;> ring
  simp only [avg,h,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    Fintype.sum_ite_mem, density]
  field_simp

/-- The binomial moment formula on a test finset. Inactive coordinates have factor one. -/
theorem avg_exp_count (Z : Finset V) (c : Finset (Fin m)) (u : ℝ) :
    avg (fun ω => Real.exp (u * sz (sample Z c ω))) =
      (1 + density c * (Real.exp u - 1)) ^ Z.card := by
  classical
  let f (x : V) (i : Fin m) := if x ∈ Z then (if i ∈ c then Real.exp u else 1) else 1
  have hω (ω : V → Fin m) : Real.exp (u * sz (sample Z c ω)) = ∏ x, f x (ω x) := by
    dsimp [f]; rw [Fintype.prod_ite_mem, ← prod_filter, prod_const, ← Real.exp_nat_mul]
    congr 1; exact mul_comm _ _
  simp_rw [hω]; rw [avg_prod_color]
  have hx (x : V) : avg (f x) = if x ∈ Z then 1 + density c * (Real.exp u - 1) else 1 := by
    by_cases h : x ∈ Z
    · simpa [f,h] using avg_color_factor c (Real.exp u)
    · simp [f,h,avg,NeZero.ne m]
  simp_rw [hx]; rw [Fintype.prod_ite_mem,prod_const]

/-- `E exp(u(X-μ)) ≤ exp(u² μ)` simultaneously for negative and positive `u`. -/
theorem avg_exp_centered_le (Z : Finset V) (c : Finset (Fin m)) {u : ℝ} (hu : |u| ≤ 1) :
    avg (fun ω => Real.exp (u * (sz (sample Z c ω) - mean Z c))) ≤
      Real.exp (u^2 * mean Z c) := by
  let p := density c
  have hp : 0 ≤ p := density_nonneg c
  have hp1 : p ≤ 1 := density_le_one c
  have hpos : 0 ≤ 1 + p*(Real.exp u - 1) := by nlinarith only [hp1,mul_nonneg hp (Real.exp_pos u).le]
  have hlin : 1 + p*(Real.exp u - 1) ≤ Real.exp (p*(Real.exp u - 1)) := by
    simpa only [add_comm] using Real.add_one_le_exp (p*(Real.exp u - 1))
  have hrem := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hu)
  calc avg (fun ω => Real.exp (u * (sz (sample Z c ω) - mean Z c))) =
          Real.exp (-(u * mean Z c)) * avg (fun ω => Real.exp (u * sz (sample Z c ω))) := by
            rw [← avg_const_mul]; congr 1; funext ω; rw [← Real.exp_add]; congr 1; ring
       _ = Real.exp (-(u * mean Z c)) * (1 + p*(Real.exp u - 1)) ^ Z.card := by rw [avg_exp_count]
       _ ≤ Real.exp (-(u * mean Z c)) * Real.exp (p*(Real.exp u - 1)) ^ Z.card := by
            gcongr
       _ = Real.exp ((Real.exp u - 1 - u) * mean Z c) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp [p,mean,sz,ElementaryBucketSampling.sz]; ring
       _ ≤ Real.exp (u^2 * mean Z c) := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right hrem (mul_nonneg hp (Nat.cast_nonneg Z.card)))

/-- Signed exponential Markov inequality for the centered binomial count. -/
theorem prob_signed (Z : Finset V) (c : Finset (Fin m)) {u : ℝ} (hu : |u| ≤ 1) (d : ℝ) :
    prob (fun ω => d ≤ u * (sz (sample Z c ω) - mean Z c)) ≤ Real.exp (u^2 * mean Z c - d) := by
  calc _ ≤ prob (fun ω => Real.exp d ≤ Real.exp (u * (sz (sample Z c ω) - mean Z c))) :=
            prob_mono fun _ h => Real.exp_le_exp.mpr h
       _ ≤ _ := prob_markov _ (fun _ => (Real.exp_pos _).le) (Real.exp_pos d)
       _ ≤ Real.exp (u^2 * mean Z c) / Real.exp d := by
            exact div_le_div_of_nonneg_right (avg_exp_centered_le Z c hu) (Real.exp_pos _).le
       _ = _ := (Real.exp_sub _ _).symm

/-- Right-hand additive tail at any threshold; choose `u` to tune the bound. -/
theorem prob_right (Z : Finset V) (c : Finset (Fin m)) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (d : ℝ) :
    prob (fun ω => d ≤ sz (sample Z c ω) - mean Z c) ≤ Real.exp (u^2 * mean Z c - u*d) :=
  (prob_mono (fun _ h => mul_le_mul_of_nonneg_left h hu₀)).trans
    (prob_signed Z c (by rwa [abs_of_nonneg hu₀]) (u*d))

/-- Left-hand additive tail. -/
theorem prob_left (Z : Finset V) (c : Finset (Fin m)) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (d : ℝ) :
    prob (fun ω => d ≤ mean Z c - sz (sample Z c ω)) ≤ Real.exp (u^2 * mean Z c - u*d) := by
  have h := prob_signed Z c (u := -u) (by rwa [abs_neg,abs_of_nonneg hu₀]) (u*d)
  rw [neg_sq] at h
  apply le_trans _ h; apply prob_mono; intro ω hx
  simpa only [neg_mul, ← mul_neg, neg_sub] using mul_le_mul_of_nonneg_left hx hu₀

/-- Multiplicative upper binomial tail, including equality in the failure event. -/
theorem prob_upper (Z : Finset V) (c : Finset (Fin m)) {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 2) :
    prob (fun ω => (1+δ)*mean Z c ≤ sz (sample Z c ω)) ≤ Real.exp (-(δ^2 * mean Z c)/4) := by
  apply (prob_mono (Q := fun ω => δ*mean Z c ≤ sz (sample Z c ω) - mean Z c)
    (fun ω h => by linarith only [h])).trans
  apply (prob_right Z c (u := δ/2) (by linarith) (by linarith) _).trans_eq; congr 1; ring

/-- Multiplicative lower binomial tail (e.g. `δ=1/2` gives `exp(-μ/16)`). -/
theorem prob_lower (Z : Finset V) (c : Finset (Fin m)) {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 2) :
    prob (fun ω => sz (sample Z c ω) ≤ (1-δ)*mean Z c) ≤ Real.exp (-(δ^2 * mean Z c)/4) := by
  apply (prob_mono (Q := fun ω => δ*mean Z c ≤ mean Z c - sz (sample Z c ω))
    (fun ω h => by linarith only [h])).trans
  apply (prob_left Z c (u := δ/2) (by linarith) (by linarith) _).trans_eq; congr 1; ring

/-- Scalar fingerprint estimate. The probability is on the *full coloring*, not a separate
fresh sample for each call. No restrictions on `K,r` are needed. -/
theorem prob_deviation (Z : Finset V) (c : Finset (Fin m)) {ε : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1)
    (K r : ℝ) : prob (fun ω => ε*mean Z c + K*r < |sz (sample Z c ω) - mean Z c|) ≤
      2*Real.exp (-ε*K*r) := by
  let d := ε*mean Z c + K*r
  have hf : ε^2 * mean Z c - ε*d = -ε*K*r := by dsimp [d]; ring
  have h₁ := prob_right Z c he₀ he₁ d
  have h₂ := prob_left Z c he₀ he₁ d
  rw [hf] at h₁ h₂
  calc _ ≤ prob (fun ω => (d ≤ sz (sample Z c ω) - mean Z c) ∨ (d ≤ mean Z c - sz (sample Z c ω))) := by
            apply prob_mono; intro ω hx
            rcases lt_abs.mp hx with h | h
            · exact Or.inl h.le
            · exact Or.inr (by dsimp [d] at *; linarith only [h])
       _ ≤ _ := prob_or_le _ _
       _ ≤ _ := (add_le_add h₁ h₂).trans_eq (two_mul _).symm

/-- Intersection form for a fixed test in an ambient cluster. -/
theorem prob_inter_deviation {Z S : Finset V} (hZS : Z ⊆ S) (c : Finset (Fin m))
    {ε : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) (K r : ℝ) :
    prob (fun ω => ε*mean Z c + K*r < |sz (Z ∩ sample S c ω) - mean Z c|) ≤
      2*Real.exp (-ε*K*r) := by
  simpa only [inter_sample hZS] using prob_deviation Z c he₀ he₁ K r

end
end EG.Random
