import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certified real zeros of finite rational quadratic systems

`QuadBox.exists_fixed` solves the **centered fixed-point form** `yᵢ = (P i).eval y`.
A `Row n` is a rational constant and a sparse list of rational linear and quadratic terms
in `n` variables. `Valid P r K` contains only decidable rational inequalities. It uses
positive per-coordinate radii and the sup norm after rescaling each coordinate by its radius.

`QuadBox.exists_zero` translates back by a rational center. Its final premise is the exact
algebraic link to the original equations; an approximate inverse by itself is NOT this link.
No input polynomial, matrix, or numerical approximation is assumed correct by the helper.
-/

set_option autoImplicit false

namespace QuadBox

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev QVec (n : ℕ) := Fin n → ℚ

/-- A sparse monomial with coefficient. No symmetry factor is implicit in `quad`. -/
inductive Term (n : ℕ) where
  | lin (a : ℚ) (j : Fin n)
  | quad (a : ℚ) (j k : Fin n)
  deriving Repr

/-- A sparse row `q + B y + Q(y,y)`. Duplicate terms are allowed, but combining like
terms before computing the bounds can make the certificate both smaller and sharper. -/
structure Row (n : ℕ) where
  q : ℚ
  terms : List (Term n)
  deriving Repr

variable {n : ℕ}

namespace Term

/-- Real semantics. -/
noncomputable def eval (t : Term n) (y : Vec n) : ℝ := match t with
  | .lin a j => (a : ℝ) * y j
  | .quad a j k => (a : ℝ) * y j * y k

/-- Absolute value majorant on `|yⱼ| ≤ rⱼ`. -/
def mass (t : Term n) (r : QVec n) : ℚ := match t with
  | .lin a j => |a| * r j
  | .quad a j k => |a| * r j * r k

/-- Lipschitz majorant with respect to the scaled sup distance. -/
def slope (t : Term n) (r : QVec n) : ℚ := match t with
  | .lin .. => t.mass r
  | .quad .. => 2 * t.mass r

end Term

namespace Row

noncomputable def eval (p : Row n) (y : Vec n) : ℝ :=
  (p.q : ℝ) + (p.terms.map (fun t => t.eval y)).sum

/-- `|q| + ∑ |Bⱼ|rⱼ + ∑ |Qⱼₖ|rⱼrₖ`. -/
def mass (p : Row n) (r : QVec n) : ℚ :=
  |p.q| + (p.terms.map (fun t => t.mass r)).sum

/-- `∑ |Bⱼ|rⱼ + 2 ∑ |Qⱼₖ|rⱼrₖ`. -/
def slope (p : Row n) (r : QVec n) : ℚ :=
  (p.terms.map (fun t => t.slope r)).sum

end Row

/-- Finite exact certificate, independent of any representation of real numbers. -/
abbrev Valid (P : Fin n → Row n) (r : QVec n) (K : ℚ) : Prop :=
  0 ≤ K ∧ K < 1 ∧ ∀ i, 0 < r i ∧ (P i).mass r ≤ r i ∧ (P i).slope r ≤ K * r i

/-- Centered closed box, in the coordinates used by the input polynomials. -/
def InBox (y : Vec n) (r : QVec n) : Prop := ∀ i, |y i| ≤ (r i : ℝ)

private theorem term_abs (t : Term n) {r : QVec n} {y : Vec n} (hy : InBox y r) :
    |t.eval y| ≤ (t.mass r : ℝ) := by
  cases t with
  | lin a j =>
    simp only [Term.eval, Term.mass, Rat.cast_mul, Rat.cast_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
  | quad a j k =>
    simp only [Term.eval, Term.mass, Rat.cast_mul, Rat.cast_abs, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)) (hy k) (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hy j)))

private theorem term_diff (t : Term n) {r : QVec n} {x y : Vec n} (hx : InBox x r)
    (hy : InBox y r) {d : ℝ} (hd : 0 ≤ d) (hxy : ∀ j, |x j - y j| ≤ (r j : ℝ) * d) :
    |t.eval x - t.eval y| ≤ (t.slope r : ℝ) * d := by
  cases t with
  | lin a j =>
    simp only [Term.eval, Term.slope, Term.mass, Rat.cast_mul, Rat.cast_abs, ← mul_sub, abs_mul,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (hxy j) (abs_nonneg _)
  | quad a j k =>
    have h₁ := mul_le_mul (hx j) (hxy k) (abs_nonneg _) ((abs_nonneg _).trans (hx j))
    have h₂ := mul_le_mul (hxy j) (hy k) (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans (hx j)) hd)
    have hm : |x j * x k - y j * y k| ≤ 2 * (r j : ℝ) * r k * d := calc
      _ = |x j * (x k - y k) + (x j - y j) * y k| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ (r j : ℝ) * (r k * d) + (r j * d) * r k := by simpa only [abs_mul] using add_le_add h₁ h₂
      _ = _ := by ring
    simp only [Term.eval, Term.slope, Term.mass, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_abs]
    calc
      _ = |(a : ℝ)| * |x j * x k - y j * y k| := by rw [← abs_mul]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      _ = _ := by ring

private theorem sum_abs {α : Type*} (l : List α) (v : α → ℝ) (b : α → ℚ)
    (h : ∀ a, |v a| ≤ (b a : ℝ)) : |(l.map v).sum| ≤ ((l.map b).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (h a) ih)

private theorem sum_diff {α : Type*} (l : List α) (v w : α → ℝ) (b : α → ℚ) (d : ℝ)
    (h : ∀ a, |v a - w a| ≤ (b a : ℝ) * d) :
    |(l.map v).sum - (l.map w).sum| ≤ ((l.map b).sum : ℝ) * d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_mul,
      add_sub_add_comm (v a) _ (w a)]
    exact (abs_add_le _ _).trans (add_le_add (h a) ih)

/-- Soundness of the rational image bound. -/
theorem Row.abs_eval_le (p : Row n) {r : QVec n} {y : Vec n} (hy : InBox y r) :
    |p.eval y| ≤ (p.mass r : ℝ) := by
  unfold Row.eval Row.mass
  rw [Rat.cast_add, Rat.cast_abs]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (sum_abs _ _ _ fun t => term_abs t hy))

/-- Soundness of the rational Lipschitz bound (coordinates of the difference bounded by `rⱼ*d`). -/
theorem Row.abs_sub_eval_le (p : Row n) {r : QVec n} {x y : Vec n} (hx : InBox x r)
    (hy : InBox y r) {d : ℝ} (hd : 0 ≤ d) (hxy : ∀ j, |x j - y j| ≤ (r j : ℝ) * d) :
    |p.eval x - p.eval y| ≤ (p.slope r : ℝ) * d := by
  simpa only [Row.eval, Row.slope, add_sub_add_left_eq_sub] using
    sum_diff p.terms (fun t => t.eval x) (fun t => t.eval y) (fun t => t.slope r) d
      (fun t => term_diff t hx hy hd hxy)

open scoped NNReal

private theorem unit_cube_fixed (f : Vec n → Vec n) (K : ℝ) (hK₀ : 0 ≤ K) (hK₁ : K < 1)
    (hmap : ∀ u, (∀ i, |u i| ≤ 1) → ∀ i, |f u i| ≤ 1)
    (hlip : ∀ u v, (∀ i, |u i| ≤ 1) → (∀ i, |v i| ≤ 1) →
      ∀ i, |f u i - f v i| ≤ K * dist u v) :
    ∃ u : Vec n, (∀ i, |u i| ≤ 1) ∧ f u = u := by
  let s := Metric.closedBall (0 : Vec n) 1
  have mem {u : Vec n} : u ∈ s ↔ ∀ i, |u i| ≤ 1 := by
    change dist u 0 ≤ 1 ↔ _
    rw [dist_pi_le_iff zero_le_one]
    simp only [Pi.zero_apply, Real.dist_0_eq_abs]
  have hsf : Set.MapsTo f s s := fun u hu => mem.2 (hmap u (mem.1 hu))
  let K' : ℝ≥0 := ⟨K, hK₀⟩
  have hc : ContractingWith K' (hsf.restrict f s s) := by
    refine ⟨hK₁, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    change dist (f u.val) (f v.val) ≤ K * dist u.val v.val
    apply (dist_pi_le_iff (mul_nonneg hK₀ dist_nonneg)).2
    intro i
    exact hlip u v (mem.1 u.property) (mem.1 v.property) i
  obtain ⟨u, hu, hfu, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hsf hc (Metric.mem_closedBall_self zero_le_one)
    (edist_ne_top _ _)
  exact ⟨u, mem.1 hu, hfu⟩

/-- Reuse the scaled Banach argument with other image and weighted-difference bounds.
`d` bounds every `|xⱼ-yⱼ|/rⱼ`, not a Euclidean norm. -/
theorem exists_box_map (f₀ : Vec n → Vec n) (r : QVec n) (K : ℚ)
    (hr₀ : ∀ i, 0 < r i) (hK₀ : 0 ≤ K) (hK₁ : K < 1)
    (hmap : ∀ x, InBox x r → InBox (f₀ x) r)
    (hlip : ∀ x y, InBox x r → InBox y r → ∀ d : ℝ, 0 ≤ d →
      (∀ j, |x j - y j| ≤ (r j : ℝ) * d) → ∀ i, |f₀ x i - f₀ y i| ≤ (K : ℝ) * r i * d) :
    ∃ y : Vec n, InBox y r ∧ ∀ i, y i = f₀ y i := by
  have hr (i : Fin n) : (0 : ℝ) < r i := by exact_mod_cast hr₀ i
  let scale (u : Vec n) : Vec n := fun i => (r i : ℝ) * u i
  let f (u : Vec n) : Vec n := fun i => f₀ (scale u) i / (r i : ℝ)
  have hscale {u : Vec n} (hu : ∀ i, |u i| ≤ 1) : InBox (scale u) r := by
    intro i
    simpa only [scale, abs_mul, abs_of_pos (hr i), mul_one] using
      mul_le_mul_of_nonneg_left (hu i) (hr i).le
  obtain ⟨u, hu, hfu⟩ := unit_cube_fixed f (K : ℝ) (by exact_mod_cast hK₀)
    (by exact_mod_cast hK₁) (by
      intro u hu i
      change |f₀ (scale u) i / (r i : ℝ)| ≤ 1
      rw [abs_div, abs_of_pos (hr i), div_le_iff₀ (hr i), one_mul]
      exact hmap _ (hscale hu) i) (by
      intro u v hu hv i
      have hxy (j : Fin n) : |scale u j - scale v j| ≤ (r j : ℝ) * dist u v := by
        change |(r j : ℝ) * u j - (r j : ℝ) * v j| ≤ _
        rw [← mul_sub, abs_mul, abs_of_pos (hr j)]
        exact mul_le_mul_of_nonneg_left (dist_le_pi_dist u v j) (hr j).le
      change |f₀ (scale u) i / (r i : ℝ) - f₀ (scale v) i / (r i : ℝ)| ≤ _
      rw [← sub_div, abs_div, abs_of_pos (hr i), div_le_iff₀ (hr i), mul_right_comm]
      exact hlip _ _ (hscale hu) (hscale hv) _ dist_nonneg hxy i)
  refine ⟨scale u, hscale hu, fun i => ?_⟩
  have hi : f₀ (scale u) i / (r i : ℝ) = u i := congrFun hfu i
  exact (mul_comm ..).trans ((div_eq_iff (hr i).ne').mp hi).symm

/-- Banach's theorem for the sparse quadratic rows. Returns the solution in the original
centered variables, not divided by their radii. A uniform box uses `r := fun _ => h`. -/
theorem exists_fixed (P : Fin n → Row n) (r : QVec n) (K : ℚ) (H : Valid P r K) :
    ∃ y : Vec n, InBox y r ∧ ∀ i, y i = (P i).eval y := by
  apply exists_box_map (fun y i => (P i).eval y) r K (fun i => (H.2.2 i).1) H.1 H.2.1
  · intro y hy i
    exact ((P i).abs_eval_le hy).trans (by exact_mod_cast (H.2.2 i).2.1)
  · intro x y hx hy d hd hxy i
    apply ((P i).abs_sub_eval_le hx hy hd hxy).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (H.2.2 i).2.2) hd

/-- Exact transfer to an arbitrary target system `F`; the last argument is a proof, not a
numerical promise. `F` can have a different equation index type from the variable type. -/
theorem exists_zero {ι : Type*} (P : Fin n → Row n) (z r : QVec n) (K : ℚ)
    (H : Valid P r K) (F : Vec n → ι → ℝ)
    (recover : ∀ y, (∀ i, y i = (P i).eval y) → ∀ j, F (fun i => (z i : ℝ) + y i) j = 0) :
    ∃ x : Vec n, (∀ i, |x i - (z i : ℝ)| ≤ r i) ∧ ∀ j, F x j = 0 := by
  obtain ⟨y, hy, he⟩ := exists_fixed P r K H
  exact ⟨fun i => (z i : ℝ) + y i, fun i => by simpa using hy i, recover y he⟩

end QuadBox
