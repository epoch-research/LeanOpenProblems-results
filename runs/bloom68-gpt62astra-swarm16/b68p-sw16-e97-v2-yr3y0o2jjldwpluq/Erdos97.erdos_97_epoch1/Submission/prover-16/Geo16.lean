import Submission.Root16
import Submission.GeomCheck16
/-! An exact unit-distance framework (uniformly scaled by two here) and strictly exposing
functionals for its vertices. The only use of approximation is the robust support estimate:
the four edge identities themselves hold exactly. -/
/-!
## Layout of the certificate

Use planar coordinates `(x, √3 y)` so that the squared length of a difference is
`x² + 3y²`. There are two lists of points `B_j` and `S_j`. The `B` indices range
from `-18` to `18`, and the `S` indices are `±17, ±11, -7, …, 7`. Negating the
index reflects a point in the horizontal axis; index zero has `y=0`. Take every
point in the two lists and its two images under rotation through `120°`. This
produces `3 * (37 + 19) = 168` sites with `37 + 19 = 56` free real parameters.

In these coordinates twice the rotation matrix has rows `(-1,-3)` and `(1,-1)`.
`X, Y` give the coefficient vectors of twice the coordinates. `E i k` lists the
four neighbors of `i`; `RI i k` selects the corresponding quadratic equation,
represented by a pair of rows of the integer matrices `H,L`. The four small
integers `A,B,T,W` rotate/reflect its difference vector onto the difference in
question. `SiteOK.coeff` verifies this correspondence coefficient by coefficient.

`Root16` gives an exact root of the quadratic equations within `2⁻⁷⁰` in each
coordinate of a dyadic point. At that point the integer normal `(NX i, NY i)`
strictly exposes site `i` in the flat coordinate system. `SiteOK.gap` compares
the strict margin to the maximum possible error over the entire box. Thus the
proof does not infer any exact distance equalities from proximity alone.
-/
namespace E97Cert.G16
set_option maxHeartbeats 1000000

noncomputable def lin (d : n → ℤ) (t : n → ℝ) : ℝ := ∑ j, (d j:ℝ) * t j

private theorem close_form (d : n→ℤ) (p : ℤ) (t : n→ℝ)
    (h : ∀ i, |t i-(C i:ℝ)/2^96| ≤ (1:ℝ)/2^70)
    (hd : ∑ j, |d j| ≤ 4) (hp : ∑ j, d j*C j=p) :
    |lin d t - (p:ℝ)/2^96| ≤ (4:ℝ)/2^70 := by
  have ep : (∑ j, (d j:ℝ)*((C j:ℝ)/2^96)) = (p:ℝ)/2^96 := by
    simp_rw [← mul_div_assoc, ←Finset.sum_div]
    congr 1; exact_mod_cast hp
  have hd' : ∑ j, |(d j:ℝ)| ≤ 4 := by exact_mod_cast hd
  rw [lin, ← ep, ←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |(d j:ℝ)*t j-(d j:ℝ)*((C j:ℝ)/2^96)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j, |(d j:ℝ)| * ((1:ℝ)/2^70) := by
      apply Finset.sum_le_sum; intro j _; rw [←mul_sub,abs_mul]; exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)
    _ = (∑ j, |(d j:ℝ)|) * ((1:ℝ)/2^70) := by rw [Finset.sum_mul]
    _ ≤ 4/2^70 := by grw [hd']; norm_num

private theorem lin_rel (f g h l : n→ℤ) (a b : ℤ) (t : n→ℝ)
   (q : ∀ j, 2*(f j-g j)=a*h j+b*l j) :
   2*(lin f t-lin g t) = (a:ℝ)*lin h t + (b:ℝ)*lin l t := by
  simp only [lin, ←Finset.sum_sub_distrib, Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  have e : (2:ℝ)*((f j:ℝ)-(g j:ℝ)) = (a:ℝ)*(h j:ℝ) + (b:ℝ)*(l j:ℝ) := by exact_mod_cast q j
  linear_combination e * t j

private theorem orth (x y z w a b c d : ℝ) (hx : 2*x=a*z+b*w) (hy : 2*y=c*z+d*w)
    (ha : a^2+3*c^2=4) (hb : b^2+3*d^2=12) (hc : a*b+3*c*d=0) :
    x^2+3*y^2 = z^2+3*w^2 := by
  calc
    _ = ((2*x)^2 + 3*(2*y)^2)/4 := by ring
    _ = ((a^2+3*c^2)*z^2 + (b^2+3*d^2)*w^2 + 2*(a*b+3*c*d)*(z*w))/4 := by rw [hx,hy]; ring
    _ = _ := by rw [ha,hb,hc]; ring

private theorem weighted_err (a b x y e : ℝ) (hx : |x|≤e) (hy : |y|≤e) :
    |a*x+b*y| ≤ (|a|+|b|)*e := by
  calc _ ≤ |a*x|+|b*y| := abs_add_le ..
       _ ≤ |a| * e+|b| * e := by rw [abs_mul, abs_mul]; gcongr
       _ = _ := by ring

/-- A 168-site planar coordinate witness to the disproof (squared distances four). -/
theorem geometric_witness : ∃ x y u v : S → ℝ,
    (∀ i j : S, i ≠ j → u i*x j + v i*y j < u i*x i + v i*y i) ∧
    (∀ i, Function.Injective (E i)) ∧ ∀ i k, (x i-x (E i k))^2+(y i-y (E i k))^2 = 4 := by
  obtain ⟨t,ht,hq⟩ := root_exists16
  let x (i:S) := lin (X i) t
  let y (i:S) := lin (Y i) t
  have hx (i:S) : |x i - (CX i:ℝ)/2^96| ≤ (4:ℝ)/2^70 := by
    apply close_form _ _ _ ht
    · simpa only [isum_eq,X] using (checked i).normX
    · simpa only [isum_eq,X,C] using (checked i).sumX
  have hy (i:S) : |y i - (CY i:ℝ)/2^96| ≤ (4:ℝ)/2^70 := by
    apply close_form _ _ _ ht
    · simpa only [isum_eq,Y] using (checked i).normY
    · simpa only [isum_eq,Y,C] using (checked i).sumY
  have hpos : 0 < Real.sqrt 3 := by positivity
  refine ⟨x,fun i => Real.sqrt 3*y i,fun i => (NX i:ℝ),fun i => (NY i:ℝ)/Real.sqrt 3, ?_, ?_, ?_⟩
  · intro i j hij
    have pert (k:S) := abs_le.mp (weighted_err (NX i) (NY i) _ _ _ (hx k) (hy k))
    have gc : 8 * (2:ℝ)^26 * (|(NX i:ℝ)|+|(NY i:ℝ)|) < (NX i:ℝ)*((CX i:ℝ)-CX j)+(NY i:ℝ)*((CY i:ℝ)-CY j) := by
      exact_mod_cast (checked i).gap j hij
    have gc' : ((4:ℝ)/2^70)*2 * (|(NX i:ℝ)|+|(NY i:ℝ)|) <
        ((NX i:ℝ)*((CX i:ℝ)-CX j)+(NY i:ℝ)*((CY i:ℝ)-CY j))/2^96 := by
      rw [lt_div_iff₀ (by positivity)]
      calc _ = 8*(2:ℝ)^26*(|(NX i:ℝ)| + |(NY i:ℝ)|) := by ring
           _ < _ := gc
    have can (v : ℝ) : ((NY i:ℝ) / Real.sqrt 3)*(Real.sqrt 3*v) = (NY i:ℝ)*v := by field_simp
    simp only [can]
    nlinarith only [(pert i).1,(pert j).2,gc']
  · intro i k l hkl; exact (checked i).inj k l hkl
  · intro i k
    have ex := lin_rel _ _ _ _ _ _ t (fun j => ((checked i).coeff k j).1)
    have ey := lin_rel _ _ _ _ _ _ t (fun j => ((checked i).coeff k j).2)
    obtain ⟨ea,eb,ec⟩ := (checked i).sym k
    have eh := orth _ _ _ _ _ _ _ _ ex ey (by exact_mod_cast ea) (by exact_mod_cast eb) (by exact_mod_cast ec)
    have hu : (x i - x (E i k))^2 + 3*(y i-y (E i k))^2 = 4 := eh.trans (hq _)
    rw [←mul_sub, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    exact hu
end E97Cert.G16
