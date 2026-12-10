import Mathlib

/-!
# Simultaneous lower sampling of a finite set system

Choose each element of `W` with probability `5/(4p)`. The proof uses just a sum
on the powerset: expanding a product of binomials computes its exponential
moments. One potential controls the size; the others control all the lower
bounds. The additive error makes the lemma useful even for small sets (in
particular, neighborhoods of low degree).
-/

namespace EG184.Reserve

open Finset Real

variable {α : Type*} [DecidableEq α]

private noncomputable def mass (W : Finset α) (t : ℝ) (R : Finset α) : ℝ :=
  t ^ R.card * (1 - t) ^ (W \ R).card

private noncomputable def avg (W : Finset α) (t : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ R ∈ W.powerset, mass W t R * f R

private theorem avg_prod (W : Finset α) (t : ℝ) (f : α → ℝ) :
    avg W t (fun R => ∏ x ∈ R, f x) = ∏ x ∈ W, (t * f x + (1-t)) := by
  rw [avg, Finset.prod_add (fun x => t * f x) (fun _ => 1-t)]
  apply Finset.sum_congr rfl
  intro R _
  simp only [mass, Finset.prod_mul_distrib, Finset.prod_const]
  ring

private theorem avg_one (W : Finset α) (t : ℝ) : avg W t (fun _ => 1) = 1 := by
  simpa using avg_prod W t (fun _ => 1)

private theorem avg_add (W : Finset α) (t : ℝ) (f g : Finset α → ℝ) :
    avg W t (fun R => f R + g R) = avg W t f + avg W t g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

private theorem avg_const_mul (W : Finset α) (t c : ℝ) (f : Finset α → ℝ) :
    avg W t (fun R => c * f R) = c * avg W t f := by
  simp only [avg, Finset.mul_sum, mul_left_comm c]

private theorem avg_sum {ι : Type*} (W : Finset α) (t : ℝ) (I : Finset ι)
    (f : ι → Finset α → ℝ) :
    avg W t (fun R => ∑ i ∈ I, f i R) = ∑ i ∈ I, avg W t (f i) := by
  simp only [avg, Finset.mul_sum]; exact Finset.sum_comm

private theorem avg_moment (W A : Finset α) (hA : A ⊆ W) (t c : ℝ) :
    avg W t (fun R => c ^ (R ∩ A).card) = (t*c + (1-t)) ^ A.card := by
  classical
  let f := fun x : α => if x ∈ A then c else 1
  have hprod (R : Finset α) : (∏ x ∈ R, f x) = c ^ (R ∩ A).card := by
    simp only [f, Finset.prod_ite_mem, Finset.prod_const]
  simp_rw [← hprod, avg_prod]
  have hf (x : α) : t*f x + (1-t) = if x ∈ A then t*c + (1-t) else 1 := by
    by_cases hx : x ∈ A <;> simp [f, hx]
  simp only [hf, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hA, Finset.prod_const]

-- Slopes for the size and hit exponential moments, respectively.
private theorem exp_quarter_le : exp (1/4) ≤ 4/3 := by
  have h := Real.one_sub_le_exp_neg (1/4)
  rw [Real.exp_neg, ← one_div] at h
  linarith [(le_div_iff₀ (Real.exp_pos _)).mp h]

private theorem exp_neg_quarter_le : exp (-(1/4)) ≤ 4/5 := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (1/4)]

private theorem avg_size_exp (W : Finset α) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    avg W t (fun R => exp (R.card * (1/4 : ℝ))) ≤ exp (W.card * (t/3)) := by
  have h := avg_prod W t (fun _ => exp (1/4))
  simp only [Finset.prod_const, ← Real.exp_nat_mul] at h
  rw [h, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity : 0 ≤ t * exp (1/4) + (1-t))
  calc
    _ ≤ t/3 + 1 := by nlinarith [mul_le_mul_of_nonneg_left exp_quarter_le ht]
    _ ≤ exp (t/3) := Real.add_one_le_exp _

private theorem avg_hit_exp (W A : Finset α) (hA : A ⊆ W) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    avg W t (fun R => exp ((R ∩ A).card * (-(1/4) : ℝ))) ≤ exp (A.card * (-(t/5))) := by
  have h := avg_moment W A hA t (exp (-(1/4)))
  simp only [← Real.exp_nat_mul] at h
  rw [h, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity : 0 ≤ t * exp (-(1/4)) + (1-t))
  calc
    _ ≤ 1 - t/5 := by nlinarith [mul_le_mul_of_nonneg_left exp_neg_quarter_le ht]
    _ ≤ exp (-(t/5)) := Real.one_sub_le_exp_neg _

/-- A single small sample preserving all sets in `𝒜`, up to additive error `d`
(before division by `p`). The exponential budget only involves the number of
tests, not the number of samples. -/
theorem sample_of_exp_budget {W : Finset α} {𝒜 : Finset (Finset α)} {p d : ℕ}
    (hp : 2 ≤ p) (hW : 12*p ≤ W.card) (hsub : ∀ A ∈ 𝒜, A ⊆ W)
    (hbudget : 2 * (𝒜.card : ℝ) ≤ exp ((d : ℝ) / p / 4)) :
    ∃ R ⊆ W, p * R.card ≤ 2 * W.card ∧ ∀ A ∈ 𝒜, A.card ≤ p * (R ∩ A).card + d := by
  classical
  let t := (5/4) / (p : ℝ)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 := (div_le_one hp0).mpr (by linarith)
  let size := fun (R : Finset α) => exp (-(2 * W.card / (p : ℝ) / 4)) * exp (R.card * (1/4 : ℝ))
  let hit := fun (A R : Finset α) => exp (((A.card : ℝ) - d) / p / 4) * exp ((R ∩ A).card * (-(1/4) : ℝ))
  let cost := fun R => size R + ∑ A ∈ 𝒜, hit A R
  have hsize : avg W t size < 1 / 2 := calc
    _ = exp (-(2 * W.card / (p : ℝ) / 4)) * avg W t (fun R => exp (R.card * (1/4 : ℝ))) := avg_const_mul ..
    _ ≤ exp (-(2 * W.card / (p : ℝ) / 4)) * exp (W.card * (t/3)) :=
      mul_le_mul_of_nonneg_left (avg_size_exp W ht ht') (Real.exp_nonneg _)
    _ = exp (-((W.card : ℝ)/p/12)) := by rw [← Real.exp_add]; congr 1; dsimp [t]; ring
    _ ≤ exp (-1) := by
      apply Real.exp_le_exp.mpr
      have : (12 : ℝ) ≤ W.card / (p : ℝ) := (le_div_iff₀ hp0).mpr (by exact_mod_cast hW)
      linarith
    _ < 1 / 2 := Real.exp_neg_one_lt_half
  have hhit (A : Finset α) (ha : A ∈ 𝒜) : avg W t (hit A) ≤ exp (-((d : ℝ)/p/4)) := calc
    _ = exp (((A.card : ℝ) - d) / p / 4) * avg W t (fun R => exp ((R ∩ A).card * (-(1/4) : ℝ))) := avg_const_mul ..
    _ ≤ exp (((A.card : ℝ) - d) / p / 4) * exp (A.card * (-(t/5))) :=
      mul_le_mul_of_nonneg_left (avg_hit_exp W A (hsub A ha) ht ht') (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  have hcost : avg W t cost < 1 := calc
    _ = avg W t size + ∑ A ∈ 𝒜, avg W t (hit A) := (avg_add ..).trans (by rw [avg_sum])
    _ < 1/2 + 𝒜.card * exp (-((d : ℝ)/p/4)) := by
      apply add_lt_add_of_lt_of_le hsize
      simpa using 𝒜.sum_le_card_nsmul _ _ hhit
    _ ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      have : (𝒜.card : ℝ) / exp ((d : ℝ) / p / 4) ≤ 1/2 :=
        (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
      linarith
  obtain ⟨R,hR,hc⟩ : ∃ R ∈ W.powerset, cost R < 1 := by
    by_contra! bad
    have : avg W t (fun _ => 1) ≤ avg W t cost := Finset.sum_le_sum fun R hR =>
      mul_le_mul_of_nonneg_left (bad R hR) (by dsimp [mass]; positivity)
    rw [avg_one] at this
    linarith
  have hnn (A R : Finset α) : 0 ≤ hit A R := by dsimp [hit]; positivity
  refine ⟨R, Finset.mem_powerset.mp hR, ?_, ?_⟩
  · have hs : size R < 1 := (le_add_of_nonneg_right (Finset.sum_nonneg fun A _ => hnn A R)).trans_lt hc
    rw [show size R = exp (-(2 * W.card / (p : ℝ) / 4) + R.card * (1/4 : ℝ)) by rw [Real.exp_add]] at hs
    have hlt := Real.exp_lt_one_iff.mp hs
    have hh := (le_div_iff₀ hp0).mp (show (R.card : ℝ) ≤ 2 * W.card / p by linarith)
    exact_mod_cast (mul_comm (R.card : ℝ) (p : ℝ) ▸ hh)
  · intro A hA
    have hs : hit A R < 1 := calc
      _ ≤ ∑ A ∈ 𝒜, hit A R := Finset.single_le_sum (fun A _ => hnn A R) hA
      _ ≤ cost R := le_add_of_nonneg_left (by dsimp [size]; positivity)
      _ < 1 := hc
    rw [show hit A R = exp ((((A.card : ℝ)-d)/p/4) + ((R ∩ A).card * (-(1/4) : ℝ))) by rw [Real.exp_add]] at hs
    have hlt := Real.exp_lt_one_iff.mp hs
    have hh := (div_le_iff₀ hp0).mp (show ((A.card : ℝ)-d)/p ≤ (R ∩ A).card by linarith)
    exact_mod_cast (show (A.card : ℝ) ≤ p * ((R ∩ A).card : ℝ) + d by linarith)

end EG184.Reserve
