import Submission.E713.PortReroot

/-! # Finite moment gap for the panel rows

The product `p * q = x ^ 3` yields two square-root stability bounds for the same
AM–GM gap `S`. The finite budget keeps both the unused row mass and the
non-poor darts, rather than discarding them as nonnegative errors.
-/

open SimpleGraph Finset
open scoped BigOperators

noncomputable section
namespace E713.Port.Gap

/-- The degree scale at order `n`. -/
def D (n : ℕ) : ℝ := Real.sqrt n

/-- Uniform average, with the usual Lean convention that the empty average is zero. -/
def avg (n : ℕ) (f : Fin n → ℝ) : ℝ := (∑ a, f a) / (n : ℝ)

variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Panels G}

-- Use the same classical finite neighbor sets as `RowFacts`.
local instance (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

theorem D_nonneg (n : ℕ) : 0 ≤ D n := Real.sqrt_nonneg _

theorem D_pos (hn : 0 < n) : 0 < D n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)

theorem D_sq (n : ℕ) : D n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)

theorem avg_nonneg {f : Fin n → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ avg n f :=
  div_nonneg (sum_nonneg fun a _ => hf a) (Nat.cast_nonneg n)

theorem avg_mono {f g : Fin n → ℝ} (h : ∀ a, f a ≤ g a) : avg n f ≤ avg n g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (Nat.cast_nonneg n)

theorem avg_add (f g : Fin n → ℝ) : avg n (fun a => f a + g a) = avg n f + avg n g := by
  rw [avg, sum_add_distrib, add_div]; rfl

theorem avg_sub (f g : Fin n → ℝ) : avg n (fun a => f a - g a) = avg n f - avg n g := by
  rw [avg, sum_sub_distrib, sub_div]; rfl

theorem avg_const_mul (c : ℝ) (f : Fin n → ℝ) :
    avg n (fun a => c * f a) = c * avg n f := by simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_div_const (f : Fin n → ℝ) (c : ℝ) :
    avg n (fun a => f a / c) = avg n f / c := by simp only [avg, ← sum_div, div_right_comm]

theorem avg_one (hn : 0 < n) : avg n (fun _ => 1) = 1 := by
  simp [avg, hn.ne']

/-- Normalized degree times row mean. -/
def p (F : RowFacts r) (a : Fin n) : ℝ := (G.degree a : ℝ) * F.u a / (8 * D n)

/-- Normalized reciprocal second moment of the row. -/
def q (F : RowFacts r) (a : Fin n) : ℝ := (G.degree a : ℝ) ^ 2 / F.u a / (n : ℝ)

/-- Normalized degree. -/
def x (G : SimpleGraph (Fin n)) (a : Fin n) : ℝ := (G.degree a : ℝ) / (2 * D n)

/-- AM–GM deficit for the triple `(p, q, 1)`. -/
def S (F : RowFacts r) (a : Fin n) : ℝ := p F a + q F a + 1 - 3 * x G a

theorem p_nonneg (F : RowFacts r) (a : Fin n) : 0 ≤ p F a :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (F.one a)))
    (mul_nonneg (by norm_num) (D_nonneg n))

theorem q_nonneg (F : RowFacts r) (a : Fin n) : 0 ≤ q F a :=
  div_nonneg (div_nonneg (sq_nonneg _) (zero_le_one.trans (F.one a))) (Nat.cast_nonneg n)

theorem x_nonneg (G : SimpleGraph (Fin n)) (a : Fin n) : 0 ≤ x G a :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (D_nonneg n))

theorem cube_x (F : RowFacts r) (a : Fin n) : (x G a) ^ 3 = p F a * q F a := by
  have hu : 0 < F.u a := zero_lt_one.trans_le (F.one a)
  unfold x p q
  rw [← D_sq n]
  field_simp [hu.ne', (D_pos a.pos).ne']
  ring

/-- Factoring the cubic remainder gives a square bound, including the case of zero mass. -/
private theorem root_gap {t v z : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hc : z ^ 3 = t * v) : (Real.sqrt t - 1) ^ 2 ≤ t + v + 1 - 3 * z := by
  rcases ht.eq_or_lt with h | h
  · subst t
    have hz' : z = 0 := by simpa using hc
    simp [hz', hv]
  · have factor : t * (v - 3 * z + 2 * Real.sqrt t) =
        (z - Real.sqrt t) ^ 2 * (z + 2 * Real.sqrt t) := by
      calc _ = z ^ 3 - 3 * z * t + 2 * t * Real.sqrt t := by rw [hc]; ring
           _ = z ^ 3 - 3 * z * Real.sqrt t ^ 2 + 2 * Real.sqrt t ^ 2 * Real.sqrt t := by
                 rw [Real.sq_sqrt ht]
           _ = _ := by ring
    have hrem : 0 ≤ v - 3 * z + 2 * Real.sqrt t :=
      nonneg_of_mul_nonneg_right (factor ▸ mul_nonneg (sq_nonneg _) (by positivity)) h
    nlinarith only [Real.sq_sqrt ht, hrem]

theorem sqrt_p_gap (F : RowFacts r) (a : Fin n) : (Real.sqrt (p F a) - 1)^2 ≤ S F a :=
  root_gap (p_nonneg F a) (q_nonneg F a) (x_nonneg G a) (cube_x F a)

theorem sqrt_q_gap (F : RowFacts r) (a : Fin n) : (Real.sqrt (q F a) - 1)^2 ≤ S F a := by
  simpa only [S, add_comm (q F a) (p F a)] using
    root_gap (q_nonneg F a) (p_nonneg F a) (x_nonneg G a) ((cube_x F a).trans (mul_comm _ _))

theorem S_nonneg (F : RowFacts r) (a : Fin n) : 0 ≤ S F a :=
  (sq_nonneg _).trans (sqrt_p_gap F a)

/-- Uniform Cauchy–Schwarz in terms of averages, also valid at order zero. -/
theorem avg_cauchy (f g : Fin n → ℝ) : avg n (fun a => f a * g a) ≤
    Real.sqrt (avg n (fun a => f a ^ 2)) * Real.sqrt (avg n (fun a => g a ^ 2)) := by
  simp only [avg, Real.sqrt_div' _ (Nat.cast_nonneg n), div_mul_div_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg n)]
  exact div_le_div_of_nonneg_right (Real.sum_mul_le_sqrt_mul_sqrt univ f g) (Nat.cast_nonneg n)

/-- Convert either square-root gap estimate to an L1 estimate. -/
private theorem avg_abs_of_root_gap {y t : Fin n → ℝ} (hn : 0 < n) (hy : ∀ a, 0 ≤ y a)
    (ht : ∀ a, (Real.sqrt (y a) - 1) ^ 2 ≤ t a) :
    avg n (fun a => |y a - 1|) ≤ Real.sqrt (avg n t) * Real.sqrt (2 * (avg n y + 1)) := by
  let f a := |Real.sqrt (y a) - 1|
  let g a := Real.sqrt (y a) + 1
  have prod (a) : |y a - 1| = f a * g a := by
    have h : y a - 1 = (Real.sqrt (y a) - 1) * (Real.sqrt (y a) + 1) := by
      nlinarith only [Real.sq_sqrt (hy a)]
    rw [h, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (y a) + 1)]
  have hf (a) : f a ^ 2 ≤ t a := by simpa only [f, sq_abs] using ht a
  have hg (a) : g a ^ 2 ≤ 2 * (y a + 1) := by
    dsimp [g]
    nlinarith only [sq_nonneg (Real.sqrt (y a) - 1), Real.sq_sqrt (hy a)]
  calc avg n (fun a => |y a - 1|) = avg n (fun a => f a * g a) := by simp only [prod]
       _ ≤ _ := avg_cauchy f g
       _ ≤ Real.sqrt (avg n t) * Real.sqrt (avg n (fun a => 2 * (y a + 1))) :=
             mul_le_mul (Real.sqrt_le_sqrt (avg_mono hf)) (Real.sqrt_le_sqrt (avg_mono hg))
               (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
       _ = _ := by rw [avg_const_mul, avg_add y (fun _ => 1), avg_one hn]

theorem avg_abs_p_sub_one_le (F : RowFacts r) (hn : 0 < n) :
    avg n (fun a => |p F a - 1|) ≤ Real.sqrt (avg n (S F)) * Real.sqrt (2 * (avg n (p F) + 1)) :=
  avg_abs_of_root_gap hn (p_nonneg F) (sqrt_p_gap F)

theorem avg_abs_q_sub_one_le (F : RowFacts r) (hn : 0 < n) :
    avg n (fun a => |q F a - 1|) ≤ Real.sqrt (avg n (S F)) * Real.sqrt (2 * (avg n (q F) + 1)) :=
  avg_abs_of_root_gap hn (q_nonneg F) (sqrt_q_gap F)

theorem avg_abs_x_sub_one_le (F : RowFacts r) : avg n (fun a => |x G a - 1|) ≤
    (avg n (fun a => |p F a - 1|) + avg n (fun a => |q F a - 1|) + avg n (S F)) / 3 := by
  have point (a) : |x G a - 1| ≤ (|p F a - 1| + |q F a - 1| + S F a) / 3 := by
    have hx : (x G a - 1) * 3 = (p F a - 1) + (q F a - 1) - S F a := by unfold S; ring
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
    calc _ = |(x G a - 1) * 3| := by rw [abs_mul]; norm_num
         _ = |(p F a - 1) + (q F a - 1) - S F a| := congrArg abs hx
         _ ≤ |(p F a - 1) + (q F a - 1)| + |S F a| := abs_sub _ _
         _ ≤ _ := by rw [abs_of_nonneg (S_nonneg F a)]; gcongr; exact abs_add_le _ _
  calc _ ≤ _ := avg_mono point
       _ = _ := by rw [avg_div_const, avg_add, avg_add]

/-- The unused part of each row is nonnegative even before averaging. -/
theorem rowSlack_nonneg (F : RowFacts r) (a : Fin n) :
    0 ≤ rowMass r a - (G.degree a : ℝ) * (F.u a - 1) :=
  sub_nonneg.mpr ((F.row a).trans (rowWeighted_le_mass r a))

theorem sum_rowSlack_eq (F : RowFacts r) :
    (∑ a, (rowMass r a - (G.degree a : ℝ) * (F.u a - 1))) =
      (r.mass : ℝ) + Darts G - ∑ a, (G.degree a : ℝ) * F.u a := by
  simp only [mul_sub, mul_one, sum_sub_distrib, sum_rowMass, Darts, Nat.cast_sum]
  ring

theorem avg_x_eq (G : SimpleGraph (Fin n)) :
    avg n (x G) = (Darts G : ℝ) / (2 * (n : ℝ) * D n) := by
  simp only [avg, x, ← sum_div, div_div, Darts, Nat.cast_sum, mul_right_comm (2 : ℝ) (D n) (n : ℝ)]

theorem avg_p_eq (F : RowFacts r) :
    avg n (p F) = (∑ a, (G.degree a : ℝ) * F.u a) / (8 * (n : ℝ) * D n) := by
  simp only [avg, p, ← sum_div, div_div, mul_right_comm (8 : ℝ) (D n) (n : ℝ)]

theorem avg_q_eq (F : RowFacts r) :
    avg n (q F) = (∑ a, (G.degree a : ℝ)^2 / F.u a) / (n : ℝ)^2 := by
  unfold avg q
  rw [← sum_div, div_div, sq]

theorem avg_S_eq (F : RowFacts r) (hn : 0 < n) :
    avg n (S F) = avg n (p F) + avg n (q F) + 1 - 3 * avg n (x G) := by
  change avg n (fun a => (p F a + q F a + 1) - 3 * x G a) = _
  rw [avg_sub, avg_add, avg_add, avg_one hn, avg_const_mul]

private theorem den_nonneg (n : ℕ) : 0 ≤ 8 * (n : ℝ) * D n :=
  mul_nonneg (by positivity) (D_nonneg n)

private theorem avg_x_eq_four (G : SimpleGraph (Fin n)) :
    avg n (x G) = (4 * (Darts G : ℝ)) / (8 * (n : ℝ) * D n) := by
  rw [avg_x_eq, show (8 : ℝ) * n * D n = 4 * (2 * n * D n) by ring,
    mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]

theorem avg_p_le_mass (F : RowFacts r) : avg n (p F) ≤
    ((r.mass : ℝ) + Darts G) / (8 * (n : ℝ) * D n) := by
  have hs := sum_nonneg (s := univ) fun a _ => rowSlack_nonneg F a
  rw [sum_rowSlack_eq] at hs
  rw [avg_p_eq]
  exact div_le_div_of_nonneg_right (sub_nonneg.mp hs) (den_nonneg n)

/-- The normalized first moment costs at most the normalized degree plus excess budget. -/
theorem avg_p_le (F : RowFacts r) : avg n (p F) ≤ avg n (x G) +
    max ((r.mass : ℝ) - 3 * (PoorDarts G : ℝ)) 0 / (8 * (n : ℝ) * D n) := by
  calc _ ≤ _ := avg_p_le_mass F
       _ ≤ (4 * (Darts G : ℝ) + max ((r.mass : ℝ) - 3 * (PoorDarts G : ℝ)) 0) /
             (8 * (n : ℝ) * D n) := by
             apply div_le_div_of_nonneg_right _ (den_nonneg n)
             have hd : (PoorDarts G : ℝ) ≤ Darts G := by exact_mod_cast poorDarts_le G
             linarith only [hd, le_max_left ((r.mass : ℝ) - 3 * (PoorDarts G : ℝ)) 0]
       _ = _ := by rw [avg_x_eq_four, add_div]

/-- Jensen's row estimate in normalized form. -/
theorem avg_q_le (F : RowFacts r) (hn : 0 < n) : avg n (q F) ≤
    1 + (r.badW : ℝ) / (n : ℝ)^2 + (Darts G : ℝ) / (n : ℝ)^2 := by
  rw [avg_q_eq]
  have hj : ∑ a, (G.degree a : ℝ)^2 / F.u a ≤ (n : ℝ)^2 + r.badW + Darts G := by
    simpa only [Fintype.card_fin] using F.jensen
  calc _ ≤ _ := div_le_div_of_nonneg_right hj (sq_nonneg (n : ℝ))
       _ = _ := by rw [add_div, add_div, div_self (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne'))]

/-- Before applying Jensen, the first moment and the two recorded slacks satisfy an identity. -/
theorem budget_balance (F : RowFacts r) : avg n (p F) +
    ((∑ a, (rowMass r a - (G.degree a : ℝ) * (F.u a - 1))) +
      3 * ((Darts G : ℝ) - PoorDarts G)) / (8 * (n : ℝ) * D n) =
    avg n (x G) + ((r.mass : ℝ) - 3 * (PoorDarts G : ℝ)) / (8 * (n : ℝ) * D n) := by
  rw [avg_p_eq, sum_rowSlack_eq, avg_x_eq_four]
  ring

/-- Combined finite gap budget, with real subtractions on both the row and dart slacks. -/
theorem budget (F : RowFacts r) (hn : 0 < n) : avg n (S F) +
    ((∑ a, (rowMass r a - (G.degree a : ℝ) * (F.u a - 1))) +
      3 * ((Darts G : ℝ) - PoorDarts G)) / (8 * (n : ℝ) * D n) ≤
    2 * (1 - avg n (x G)) + max ((r.mass : ℝ) - 3 * (PoorDarts G : ℝ)) 0 /
      (8 * (n : ℝ) * D n) + (r.badW : ℝ) / (n : ℝ)^2 + (Darts G : ℝ) / (n : ℝ)^2 := by
  have hm := div_le_div_of_nonneg_right (le_max_left ((r.mass : ℝ) - 3 * (PoorDarts G : ℝ)) 0)
    (den_nonneg n)
  rw [avg_S_eq F hn]
  linarith only [budget_balance F, avg_q_le F hn, hm]

/-- Undo the normalization inside an absolute deviation. -/
private theorem L1_scale (f : Fin n → ℝ) {c : ℝ} (hc : 0 < c) (hn : 0 < n) :
    (∑ a, |f a - c * D n|) / ((n : ℝ) * D n) = c * avg n (fun a => |f a / (c * D n) - 1|) := by
  have h := mul_pos hc (D_pos hn)
  have point (a) : |f a / (c * D n) - 1| = |f a - c * D n| / (c * D n) := by
    have eqn : f a / (c * D n) - 1 = (f a - c * D n) / (c * D n) := by
      rw [sub_div, div_self h.ne']
    rw [eqn, abs_div, abs_of_pos h]
  simp only [avg, point, ← sum_div]
  field_simp [hc.ne', (D_pos hn).ne', (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)]

/-- Adapters to the scales used in `MomentPeak.degreeL1` and `MomentPeak.duL1`. -/
theorem degreeL1_eq (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    (∑ a, |(G.degree a : ℝ) - 2 * D n|) / ((n : ℝ) * D n) =
      2 * avg n (fun a => |x G a - 1|) :=
  L1_scale (fun a => (G.degree a : ℝ)) (by norm_num) hn

theorem duL1_eq (F : RowFacts r) (hn : 0 < n) :
    (∑ a, |(G.degree a : ℝ) * F.u a - 8 * D n|) / ((n : ℝ) * D n) =
      8 * avg n (fun a => |p F a - 1|) :=
  L1_scale (fun a => (G.degree a : ℝ) * F.u a) (by norm_num) hn

end E713.Port.Gap
