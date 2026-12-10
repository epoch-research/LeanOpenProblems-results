import Mathlib

/-! # A finite quadratic atlas for oriented null rays

In signature `(a+1,b+1)`, the parameter space has `a+b` coordinates. A chart picks a
positive and a negative pivot, and independently orients the two pivot coordinates.
Writing the oriented pivots as `P,N`, we fix `P-N=1`. The null equation then gives
`P+N = (sum of the remaining negative squares) - (sum of the remaining positive squares)`.
Both orientations are needed here to cover **positive** rays, not just lines.
-/

namespace MixedWitt10

open scoped BigOperators
open MvPolynomial

noncomputable section


abbrev W (a b : ℕ) := (Fin (a+1) → ℝ) × (Fin (b+1) → ℝ)

abbrev Param (a b : ℕ) := Fin (a+b) → ℝ
abbrev Poly (a b : ℕ) := MvPolynomial (Fin (a+b)) ℝ
abbrev Form (a b : ℕ) := W a b →ₗ[ℝ] ℝ

variable {a b : ℕ}


def g (x : W a b) : ℝ := (∑ i, x.1 i ^ 2) - ∑ j, x.2 j ^ 2

theorem g_smul (r : ℝ) (x : W a b) : g (r • x) = r ^ 2 * g x := by
  simp [g, smul_eq_mul, mul_pow, ← Finset.mul_sum, mul_sub]

theorem continuous_g : Continuous (g : W a b → ℝ) := by unfold g; fun_prop


structure Chart (a b : ℕ) where
  i : Fin (a+1)
  j : Fin (b+1)
  flipP : Bool
  flipN : Bool
  deriving DecidableEq, Fintype










def flip {R : Type*} [Neg R] (s : Bool) (x : R) : R := if s then -x else x

@[simp] private lemma flip_flip {R : Type*} [InvolutiveNeg R] (s : Bool) (x : R) :
    flip s (flip s x) = x := by cases s <;> simp [flip]

@[simp] private lemma flip_sq (s : Bool) (x : ℝ) : (flip s x) ^ 2 = x ^ 2 := by
  cases s <;> simp [flip]

@[simp] private lemma flip_mul (s : Bool) (r x : ℝ) : flip s (r*x) = r * flip s x := by
  cases s <;> simp [flip]

@[simp] private lemma eval_flip (w : Param a b) (s : Bool) (p : Poly a b) :
    eval w (flip s p) = flip s (eval w p) := by cases s <;> simp [flip]

@[simp] private lemma degree_flip (s : Bool) (p : Poly a b) :
    (flip s p).totalDegree = p.totalDegree := by cases s <;> simp [flip]


def remainder (a b : ℕ) {R : Type*} [CommRing R] (w : Fin (a+b) → R) : R :=
  (∑ j : Fin b, w (Fin.natAdd a j) ^ 2) - ∑ i : Fin a, w (Fin.castAdd b i) ^ 2

private lemma eval_remainder (w : Param a b) :
    eval w (remainder a b X : Poly a b) = remainder a b w := by simp [remainder]

private lemma degree_remainder : (remainder a b X : Poly a b).totalDegree ≤ 2 := by
  apply (totalDegree_sub ..).trans
  apply max_le <;> apply totalDegree_finsetSum_le <;> simp


def posPoly (c : Chart a b) : Fin (a+1) → Poly a b :=
  c.i.insertNth (flip c.flipP (C (2⁻¹ : ℝ) * (remainder a b X + 1)))
    (fun i => X (Fin.castAdd b i))


def negPoly (c : Chart a b) : Fin (b+1) → Poly a b :=
  c.j.insertNth (flip c.flipN (C (2⁻¹ : ℝ) * (remainder a b X - 1)))
    (fun j => X (Fin.natAdd a j))

private lemma degree_C_mul_le {σ : Type*} (r : ℝ) (p : MvPolynomial σ ℝ) :
    (C r * p).totalDegree ≤ p.totalDegree := by simpa using totalDegree_mul (C r) p

theorem degree_posPoly (c : Chart a b) (i : Fin (a+1)) : (posPoly c i).totalDegree ≤ 2 := by
  refine Fin.succAboveCases c.i ?_ (fun k => ?_) i
  · simp only [posPoly, Fin.insertNth_apply_same, degree_flip]
    exact (degree_C_mul_le ..).trans ((totalDegree_add ..).trans (max_le degree_remainder (by simp)))
  · simp [posPoly]

theorem degree_negPoly (c : Chart a b) (j : Fin (b+1)) : (negPoly c j).totalDegree ≤ 2 := by
  refine Fin.succAboveCases c.j ?_ (fun k => ?_) j
  · simp only [negPoly, Fin.insertNth_apply_same, degree_flip]
    exact (degree_C_mul_le ..).trans ((totalDegree_sub ..).trans (max_le degree_remainder (by simp)))
  · simp [negPoly]


def chart (c : Chart a b) (w : Param a b) : W a b :=
  (fun i => eval w (posPoly c i), fun j => eval w (negPoly c j))

@[simp] theorem chart_pos_pivot (c : Chart a b) (w : Param a b) :
    (chart c w).1 c.i = flip c.flipP ((remainder a b w + 1) / 2) := by
  simp [chart, posPoly, eval_remainder, div_eq_inv_mul]

@[simp] theorem chart_neg_pivot (c : Chart a b) (w : Param a b) :
    (chart c w).2 c.j = flip c.flipN ((remainder a b w - 1) / 2) := by
  simp [chart, negPoly, eval_remainder, div_eq_inv_mul]

@[simp] theorem chart_pos_other (c : Chart a b) (w : Param a b) (k : Fin a) :
    (chart c w).1 (c.i.succAbove k) = w (Fin.castAdd b k) := by simp [chart, posPoly]

@[simp] theorem chart_neg_other (c : Chart a b) (w : Param a b) (k : Fin b) :
    (chart c w).2 (c.j.succAbove k) = w (Fin.natAdd a k) := by simp [chart, negPoly]

theorem continuous_chart (c : Chart a b) : Continuous (chart c) :=
  (continuous_pi fun i => continuous_eval (posPoly c i)).prodMk
    (continuous_pi fun j => continuous_eval (negPoly c j))










def pivot (c : Chart a b) (x : W a b) : ℝ := flip c.flipP (x.1 c.i) - flip c.flipN (x.2 c.j)





@[simp] theorem pivot_smul (c : Chart a b) (r : ℝ) (x : W a b) :
    pivot c (r • x) = r * pivot c x := by simp [pivot, smul_eq_mul, mul_sub]








def params (c : Chart a b) (x : W a b) : Param a b :=
  Fin.append (c.i.removeNth x.1) (c.j.removeNth x.2)






theorem chart_params (c : Chart a b) (x : W a b) (hx : g x = 0) (h₁ : pivot c x = 1) :
    chart c (params c x) = x := by
  unfold g at hx
  rw [Fin.sum_univ_succAbove (fun i => x.1 i ^ 2) c.i,
      Fin.sum_univ_succAbove (fun j => x.2 j ^ 2) c.j] at hx
  have hr : remainder a b (params c x) = (x.1 c.i)^2 - (x.2 c.j)^2 := by
    simp only [remainder, params, Fin.append_left, Fin.append_right, Fin.removeNth]
    linarith
  let P := flip c.flipP (x.1 c.i)
  let N := flip c.flipN (x.2 c.j)
  change P - N = 1 at h₁
  have hs : remainder a b (params c x) = P + N := calc
    _ = P^2 - N^2 := by simpa only [P, N, flip_sq] using hr
    _ = (P-N)*(P+N) := by ring
    _ = _ := by rw [h₁, one_mul]
  apply Prod.ext
  · funext i
    refine Fin.succAboveCases c.i ?_ (fun k => ?_) i
    · rw [chart_pos_pivot, show (remainder a b (params c x) + 1)/2 = P by linarith]
      exact flip_flip ..
    · simp [params, Fin.removeNth]
  · funext j
    refine Fin.succAboveCases c.j ?_ (fun k => ?_) j
    · rw [chart_neg_pivot, show (remainder a b (params c x) - 1)/2 = N by linarith]
      exact flip_flip ..
    · simp [params, Fin.removeNth]

private lemma exists_flip_sub_pos {u v : ℝ} (h : u ≠ 0 ∨ v ≠ 0) :
    ∃ s t : Bool, 0 < flip s u - flip t v := by
  by_contra! hn
  have h₁ := hn false false
  have h₂ := hn false true
  have h₃ := hn true false
  have h₄ := hn true true
  simp only [flip, Bool.false_eq_true, if_false, if_true] at h₁ h₂ h₃ h₄
  rcases h with h | h <;> apply h <;> linarith

theorem exists_pivot_pos {x : W a b} (hx : x ≠ 0) : ∃ c : Chart a b, 0 < pivot c x := by
  have hij : ∃ (i : Fin (a+1)) (j : Fin (b+1)), x.1 i ≠ 0 ∨ x.2 j ≠ 0 := by
    by_contra! hn
    exact hx (Prod.ext (funext fun i => (hn i 0).1) (funext fun j => (hn 0 j).2))
  obtain ⟨i, j, h⟩ := hij
  obtain ⟨s, t, hst⟩ := exists_flip_sub_pos h
  exact ⟨⟨i,j,s,t⟩, hst⟩


theorem exists_chart_pos_ray {x : W a b} (hx : x ≠ 0) (hg : g x = 0) :
    ∃ (c : Chart a b) (w : Param a b) (r : ℝ), 0 < r ∧ chart c w = r • x := by
  obtain ⟨c, hc⟩ := exists_pivot_pos hx
  let r := (pivot c x)⁻¹
  refine ⟨c, params c (r • x), r, inv_pos.mpr hc, chart_params c _ ?_ ?_⟩
  · simp [g_smul, hg]
  · simp [r, hc.ne']

private lemma form_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) →ₗ[ℝ] ℝ)
    (x : ι → ℝ) : f x = ∑ i, f (Pi.single i 1) * x i := calc
  _ = f (∑ i, x i • Pi.single i 1) := congrArg f (pi_eq_sum_univ' x)
  _ = _ := by simp [smul_eq_mul, mul_comm]

private lemma form_coords (f : Form a b) (x : W a b) :
    f x = (∑ i, f (Pi.single i 1, 0) * x.1 i) + ∑ j, f (0, Pi.single j 1) * x.2 j := calc
  _ = f ((x.1,0) + (0,x.2)) := by simp
  _ = f (x.1,0) + f (0,x.2) := map_add ..
  _ = _ := congrArg₂ (· + ·) (form_pi (f.comp (LinearMap.inl ..)) x.1)
    (form_pi (f.comp (LinearMap.inr ..)) x.2)



def testPoly (c : Chart a b) (f : Form a b) : Poly a b :=
  (∑ i, C (f (Pi.single i 1, 0)) * posPoly c i) +
    ∑ j, C (f (0, Pi.single j 1)) * negPoly c j

@[simp] theorem eval_testPoly (c : Chart a b) (f : Form a b) (w : Param a b) :
    eval w (testPoly c f) = f (chart c w) := by
  rw [form_coords f (chart c w)]
  simp [testPoly, chart]

theorem degree_testPoly (c : Chart a b) (f : Form a b) : (testPoly c f).totalDegree ≤ 2 := by
  apply (totalDegree_add ..).trans
  exact max_le (totalDegree_finsetSum_le fun i _ => (degree_C_mul_le ..).trans (degree_posPoly c i))
    (totalDegree_finsetSum_le fun j _ => (degree_C_mul_le ..).trans (degree_negPoly c j))

theorem testPoly_ne_zero_of_strict (c : Chart a b) (f : Form a b) {w : Param a b}
    (h : f (chart c w) ≠ 0) : testPoly c f ≠ 0 := by
  intro he
  apply h
  rw [← eval_testPoly, he, map_zero]

end

end MixedWitt10
