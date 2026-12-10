import FormalConjecturesUtil

/-! A finite certificate of an exposed unit-distance configuration from linear
coordinate forms and a box around a simultaneous root of the distance equations.
All finite-data hypotheses are over the integers, independent of the real root. -/
namespace E97Geometry

open Finset

variable {ι κ η : Type*} [Fintype κ]

noncomputable def lin (v : κ → ℤ) (t : κ → ℝ) : ℝ := ∑ k, (v k : ℝ) * t k

def ilin (v w : κ → ℤ) : ℤ := ∑ k, v k * w k

-- Uniform bound on error of an integral linear form on the rescaled root.
lemma lin_err (a c : κ → ℤ) (t : κ → ℝ) (d B : ℤ)
    (h : ∀ k, |(d : ℝ) * t k - c k| ≤ B) :
    |(d : ℝ) * lin a t - ilin a c| ≤ (∑ k, |a k| : ℤ) * (B : ℝ) := by
  have E : (d : ℝ) * lin a t - (ilin a c : ℝ) =
      ∑ k, (a k : ℝ) * ((d : ℝ) * t k - c k) := by
    simp [lin, ilin, Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext k; ring
  rw [E, Int.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun k _ ↦ by simpa [abs_mul] using (mul_le_mul_of_nonneg_left (h k) (abs_nonneg (a k : ℝ)))

lemma projected (U V cxi cxj cyi cyj d W : ℤ) (xi xj yi yj : ℝ)
    (hd : 0 < d) (hxi : |(d : ℝ)*xi - cxi| ≤ W) (hxj : |(d : ℝ)*xj - cxj| ≤ W)
    (hyi : |(d : ℝ)*yi - cyi| ≤ W) (hyj : |(d : ℝ)*yj - cyj| ≤ W)
    (h : 2*W*(|U| +|V|) < U*(cxi-cxj)+V*(cyi-cyj)) :
    (U : ℝ)*xj + V*yj < U*xi + V*yi := by
  have absAux (s t : ℝ) (hs : |s| ≤ W) (ht : |t| ≤ W) : |s-t| ≤ 2*(W : ℝ) :=
    calc |s-t| ≤ |s| + |t| := abs_sub _ _
         _ ≤ _ := by linarith
  let dx := (d:ℝ)*xi-cxi-((d:ℝ)*xj-cxj)
  let dy := (d:ℝ)*yi-cyi-((d:ℝ)*yj-cyj)
  have bx : |(U:ℝ)*dx| ≤ |(U:ℝ)| *(2*W) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (absAux _ _ hxi hxj) (abs_nonneg _)
  have by' : |(V:ℝ)*dy| ≤ |(V:ℝ)| *(2*W) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (absAux _ _ hyi hyj) (abs_nonneg _)
  have hh : (2:ℝ)*(W:ℝ)*(|(U:ℝ)| +|(V:ℝ)|) < (U:ℝ)*((cxi:ℝ)-cxj)+V*((cyi:ℝ)-cyj) := by exact_mod_cast h
  have hh' := (neg_le_abs ((U:ℝ)*dx)).trans bx
  have hh'' := (neg_le_abs ((V:ℝ)*dy)).trans by'
  have dh : (0:ℝ) < d := by exact_mod_cast hd
  apply (mul_lt_mul_iff_right₀ dh).mp
  dsimp [dx,dy] at hh' hh''
  linarith only [hh,hh',hh'']

lemma lin_id (s t h l : κ → ℤ) (a b : ℤ) (x : κ → ℝ)
    (H : ∀ k, 2*(s k - t k) = a * h k + b * l k) :
    2*(lin s x - lin t x) = (a : ℝ)*lin h x + b*lin l x := by
  simp only [lin, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  have e : (2:ℝ)*((s k : ℝ)-t k) = (a:ℝ)*h k + b*l k := by exact_mod_cast H k
  linear_combination (x k) * e

lemma distance_id (dx dy p q : ℝ) (a b c d : ℤ)
    (hx : 2*dx = (a:ℝ)*p + b*q) (hy : 2*dy = (c:ℝ)*p+d*q)
    (h₁ : a*a+3*c*c=4) (h₂ : b*b+3*d*d=12) (h₃ : a*b+3*c*d=0) (hr : p^2+3*q^2=4) :
    (dx/2)^2 + (Real.sqrt 3*dy/2)^2 = 1 := by
  have f₁ : (a:ℝ)*a+3*c*c=4 := by exact_mod_cast h₁
  have f₂ : (b:ℝ)*b+3*d*d=12 := by exact_mod_cast h₂
  have f₃ : (a:ℝ)*b+3*c*d=0 := by exact_mod_cast h₃
  have hD : (2*dx)^2 + 3*(2*dy)^2 = 4*(p^2+3*q^2) := by
    rw [hx, hy]; linear_combination (p^2)*f₁ + (q^2)*f₂ + (2*p*q)*f₃
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (dy^2/4)*hs + hD/16 + hr/4

-- The certificate consumes ordinary linear equations; its conclusion can be
-- passed directly to the coordinate-certificate geometric lemma in Spec.
lemma realize
    (X Y : ι → κ → ℤ) (h l : η → κ → ℤ) (U V cx cy : ι → ℤ)
    (c : κ → ℤ) (d B : ℤ) (hD : 0 < d) (hB : 0 ≤ B)
    (N : ι → Fin 4 → ι) (E : ι → Fin 4 → η)
    (m₀ m₁ m₂ m₃ : ι → Fin 4 → ℤ)
    (hc : ∀ i, ilin (X i) c = cx i ∧ ilin (Y i) c = cy i)
    (hW : ∀ i, (∑ k, |X i k| : ℤ) ≤ 4 ∧ (∑ k, |Y i k| : ℤ) ≤ 4)
    (hs : ∀ i j, i ≠ j → 2*(4*B)*(|U i| +|V i|) < U i * (cx i - cx j) + V i * (cy i - cy j))
    (hn : ∀ i, Function.Injective (N i))
    (hm : ∀ i b, m₀ i b*m₀ i b+3*m₂ i b*m₂ i b=4 ∧
       m₁ i b*m₁ i b+3*m₃ i b*m₃ i b=12 ∧ m₀ i b*m₁ i b+3*m₂ i b*m₃ i b=0)
    (he : ∀ i b k, 2*(X i k - X (N i b) k)=m₀ i b*h (E i b) k+m₁ i b*l (E i b) k ∧
                      2*(Y i k - Y (N i b) k)=m₂ i b*h (E i b) k+m₃ i b*l (E i b) k)
    (t : κ → ℝ) (ht : ∀ k, |(d:ℝ)*t k - c k| ≤ B)
    (hr : ∀ j, (lin (h j) t)^2 + 3*(lin (l j) t)^2 = 4) :
    ∃ x y u v : ι → ℝ,
      (∀ i j, i ≠ j → u i*x j + v i*y j < u i*x i + v i*y i) ∧
      (∀ i, Function.Injective (N i)) ∧
      (∀ i b, (x i - x (N i b))^2 + (y i - y (N i b))^2 = 1) := by
  have bx (i) : |(d:ℝ)*lin (X i) t - cx i| ≤ ((4*B:ℤ) : ℝ) := by
    rw [← (hc i).1]; refine (lin_err _ _ _ _ _ ht).trans ?_
    exact_mod_cast mul_le_mul_of_nonneg_right (hW i).1 hB
  have by' (i) : |(d:ℝ)*lin (Y i) t - cy i| ≤ ((4*B:ℤ) : ℝ) := by
    rw [← (hc i).2]; refine (lin_err _ _ _ _ _ ht).trans ?_
    exact_mod_cast mul_le_mul_of_nonneg_right (hW i).2 hB
  refine ⟨fun i ↦ lin (X i) t/2, fun i ↦ Real.sqrt 3*lin (Y i) t/2,
          fun i ↦ 2*U i, fun i ↦ 2*(V i : ℝ)/Real.sqrt 3, ?_,hn,?_⟩
  · intro i j hne
    have H := projected _ _ _ _ _ _ _ _ _ _ _ _ hD (bx i) (bx j) (by' i) (by' j) (hs i j hne)
    have H0 : Real.sqrt 3 ≠ 0 := by positivity
    simpa [field] using H
  · intro i b
    have H := distance_id _ _ _ _ _ _ _ _
      (lin_id _ _ _ _ _ _ t (fun k ↦ (he i b k).1))
      (lin_id _ _ _ _ _ _ t (fun k ↦ (he i b k).2))
      (hm i b).1 (hm i b).2.1 (hm i b).2.2 (hr _)
    convert H using 1; ring

end E97Geometry
