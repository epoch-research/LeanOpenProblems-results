import Submission.CoordinateCertificates

/-!
# A forward arithmetic normal form for rational-distance sets in the plane

A noncollinear rational-distance triangle has a positive-definite rational Gram
matrix. Squared-distance polarization and a two-by-two linear system then put
every point at rational distance from its vertices in their rational affine span.

`rational_affine_coordinates` is the pointwise theorem; `subset_affineSpan_rat`
works for arbitrary sets. `Gram.dist_sq` and `Gram.positive_definite` describe the
induced rational metric. Completion of the square uses the rational shear
`X = x + (b/a)y` and `D = (a*c-b^2)/a^2 > 0`.

`finite_normal_form` realizes an injective `Fin n` configuration, up to a positive
rational distance ratio, by points `(X, √D * Y)` with `X,Y : ℚ`. Its weighted
squared distances are squares of nonnegative rationals. This is the norm-polynomial
model for `ℚ(√(-D))`; no number-field construction or square-free choice of `D` is
needed here. `Similar` means proportional pairwise distances of the indexed
configurations, rather than a bundled ambient-plane transformation.

This is a forward reduction, not an existence theorem for configurations, and
does not prove or disprove Erdős 213. In particular, rational affine coordinates
need not be rational Cartesian coordinates.
-/

open EuclideanGeometry

namespace Erdos213.ArithmeticNormalForm

private lemma inner_plane (u v : ℝ²) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma inner_sub_self (A B : ℝ²) :
    inner ℝ (B - A) (B - A) = dist B A ^ 2 := by
  simp only [inner_plane, PiLp.sub_apply, Certificate.dist_sq]
  ring

private lemma polarization (A B P : ℝ²) :
    inner ℝ (P - A) (B - A) =
      (dist P A ^ 2 + dist B A ^ 2 - dist P B ^ 2) / 2 := by
  simp only [inner_plane, PiLp.sub_apply, Certificate.dist_sq]
  ring

private lemma gram_det (u v : ℝ²) :
    inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 := by
  simp only [inner_plane]
  ring

private lemma cross_ne_zero {A B C : ℝ²}
    (h : ¬ Collinear ℝ ({A, B, C} : Set ℝ²)) :
    (B - A) 0 * (C - A) 1 - (B - A) 1 * (C - A) 0 ≠ 0 := by
  intro hd
  have hAB := ne₁₂_of_not_collinear h
  apply h
  apply (collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set ℝ²))).mpr
  refine ⟨B - A, ?_⟩
  have hC : ∃ t : ℝ, C = t • (B - A) +ᵥ A := by
    by_cases h0 : B 0 - A 0 = 0
    · have h1 : B 1 - A 1 ≠ 0 := by
        intro he
        apply hAB
        ext i
        fin_cases i
        · exact (sub_eq_zero.mp h0).symm
        · exact (sub_eq_zero.mp he).symm
      have hc0 : C 0 - A 0 = 0 := by
        simp only [PiLp.sub_apply, h0, zero_mul, zero_sub, neg_eq_zero] at hd
        exact (mul_eq_zero.mp hd).resolve_left h1
      refine ⟨(C 1 - A 1) / (B 1 - A 1), ?_⟩
      ext i
      fin_cases i <;>
        simp [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, h0, h1,
          sub_eq_zero.mp hc0]
    · refine ⟨(C 0 - A 0) / (B 0 - A 0), ?_⟩
      ext i
      fin_cases i
      · simp [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, h0]
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        simp only [PiLp.sub_apply] at hd
        change C 1 = (C 0 - A 0) / (B 0 - A 0) * (B 1 - A 1) + A 1
        field_simp
        linear_combination hd
  intro P hP
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
  rcases hP with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact hC

private lemma eq_of_inner_eq {u v w z : ℝ²}
    (hd : u 0 * v 1 - u 1 * v 0 ≠ 0)
    (hu : inner ℝ w u = inner ℝ z u) (hv : inner ℝ w v = inner ℝ z v) : w = z := by
  simp only [inner_plane] at hu hv
  have h0 : (u 0 * v 1 - u 1 * v 0) * (w 0 - z 0) = 0 := by
    linear_combination v 1 * hu - u 1 * hv
  have h1 : (u 0 * v 1 - u 1 * v 0) * (w 1 - z 1) = 0 := by
    linear_combination u 0 * hv - v 0 * hu
  ext i
  fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hd)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hd)

/-- A positive-definite rational Gram matrix for two real plane vectors.
The entries are `a = u·u`, `b = u·v`, and `c = v·v`. -/
structure Gram (u v : ℝ²) where
  a : ℚ
  b : ℚ
  c : ℚ
  aa : inner ℝ u u = (a : ℝ)
  ab : inner ℝ u v = (b : ℝ)
  cc : inner ℝ v v = (c : ℝ)
  a_pos : 0 < a
  det_pos : 0 < a * c - b ^ 2

/-- Rational mutual distances and noncollinearity supply a rational positive
Gram matrix. The proof uses only squared distances. -/
theorem exists_gram {A B C : ℝ²}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set ℝ²))
    (hAB : dist A B ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hAC : dist A C ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hBC : dist B C ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    Nonempty (Gram (B - A) (C - A)) := by
  obtain ⟨r, hr⟩ := hAB
  obtain ⟨s, hs⟩ := hAC
  obtain ⟨t, ht⟩ := hBC
  let a : ℚ := r ^ 2
  let b : ℚ := (r ^ 2 + s ^ 2 - t ^ 2) / 2
  let c : ℚ := s ^ 2
  have haa : inner ℝ (B - A) (B - A) = (a : ℝ) := by
    rw [inner_sub_self, dist_comm B A, ← hr]
    simp [a]
  have hcc : inner ℝ (C - A) (C - A) = (c : ℝ) := by
    rw [inner_sub_self, dist_comm C A, ← hs]
    simp [c]
  have hab : inner ℝ (B - A) (C - A) = (b : ℝ) := by
    rw [polarization, dist_comm B A, dist_comm C A, ← hr, ← hs, ← ht]
    simp [b]
  have hrpos : 0 < r := by
    have : 0 < (r : ℝ) := by
      rw [hr]
      exact dist_pos.mpr (ne₁₂_of_not_collinear hABC)
    exact_mod_cast this
  have hdet : 0 < (a : ℝ) * (c : ℝ) - (b : ℝ) ^ 2 := by
    rw [← haa, ← hcc, ← hab, gram_det]
    exact sq_pos_of_ne_zero (cross_ne_zero hABC)
  exact ⟨⟨a, b, c, haa, hab, hcc, sq_pos_of_pos hrpos, by exact_mod_cast hdet⟩⟩

/-- Solving the rational Gram system gives rational coordinates. -/
theorem Gram.exists_coordinates {u v w : ℝ²} (g : Gram u v)
    (hu : inner ℝ w u ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hv : inner ℝ w v ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ x y : ℚ, w = (x : ℝ) • u + (y : ℝ) • v := by
  obtain ⟨d, hd⟩ := hu
  obtain ⟨e, he⟩ := hv
  let x := (g.c * d - g.b * e) / (g.a * g.c - g.b ^ 2)
  let y := (g.a * e - g.b * d) / (g.a * g.c - g.b ^ 2)
  have hden : g.a * g.c - g.b ^ 2 ≠ 0 := ne_of_gt g.det_pos
  have hxu : x * g.a + y * g.b = d := by
    dsimp [x, y]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden]
    ring
  have hxv : x * g.b + y * g.c = e := by
    dsimp [x, y]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden]
    ring
  have hcross : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    intro hc
    have hdet : (g.a : ℝ) * (g.c : ℝ) - (g.b : ℝ) ^ 2 ≠ 0 := by
      exact_mod_cast hden
    apply hdet
    rw [← g.aa, ← g.cc, ← g.ab, gram_det, hc, zero_pow (by decide)]
  refine ⟨x, y, eq_of_inner_eq hcross ?_ ?_⟩
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm u v, g.aa, g.ab, ← hd]
    exact_mod_cast hxu.symm
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, g.ab, g.cc, ← he]
    exact_mod_cast hxv.symm

/-- With a rational Gram matrix fixed, rational distances to its three anchors
force rational affine coordinates. -/
theorem Gram.affine_coordinates {A B C P : ℝ²} (g : Gram (B - A) (C - A))
    (hPA : dist P A ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hPB : dist P B ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hPC : dist P C ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ x y : ℚ, P = A + (x : ℝ) • (B - A) + (y : ℝ) • (C - A) := by
  obtain ⟨r, hr⟩ := hPA
  obtain ⟨s, hs⟩ := hPB
  obtain ⟨t, ht⟩ := hPC
  have hu : inner ℝ (P - A) (B - A) ∈ Set.range (Rat.cast : ℚ → ℝ) := by
    refine ⟨(r ^ 2 + g.a - s ^ 2) / 2, ?_⟩
    rw [polarization, ← inner_sub_self A B, g.aa, ← hr, ← hs]
    push_cast
    rfl
  have hv : inner ℝ (P - A) (C - A) ∈ Set.range (Rat.cast : ℚ → ℝ) := by
    refine ⟨(r ^ 2 + g.c - t ^ 2) / 2, ?_⟩
    rw [polarization, ← inner_sub_self A C, g.cc, ← hr, ← ht]
    push_cast
    rfl
  obtain ⟨x, y, hxy⟩ := g.exists_coordinates hu hv
  refine ⟨x, y, ?_⟩
  calc P = (P - A) + A := (sub_add_cancel P A).symm
       _ = A + (x : ℝ) • (B - A) + (y : ℝ) • (C - A) := by rw [hxy]; abel

/-- Every point at rational distance from a noncollinear rational-distance
anchor triangle has rational affine coordinates in that triangle. -/
theorem rational_affine_coordinates {A B C P : ℝ²}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set ℝ²))
    (hAB : dist A B ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hAC : dist A C ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hBC : dist B C ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hPA : dist P A ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hPB : dist P B ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hPC : dist P C ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ x y : ℚ, P = A + (x : ℝ) • (B - A) + (y : ℝ) • (C - A) := by
  obtain ⟨g⟩ := exists_gram hABC hAB hAC hBC
  exact g.affine_coordinates hPA hPB hPC

/-- The usual real norm in the two Gram coordinates. -/
theorem Gram.norm_sq {u v : ℝ²} (g : Gram u v) (x y : ℝ) :
    ‖x • u + y • v‖ ^ 2 =
      (g.a : ℝ) * x ^ 2 + 2 * (g.b : ℝ) * x * y + (g.c : ℝ) * y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u v, g.aa, g.ab, g.cc]
  ring

/-- The squared Euclidean distance is exactly the rational Gram polynomial. -/
theorem Gram.dist_sq {u v : ℝ²} (g : Gram u v) (O : ℝ²) (x y x' y' : ℚ) :
    dist (O + (x : ℝ) • u + (y : ℝ) • v)
      (O + (x' : ℝ) • u + (y' : ℝ) • v) ^ 2 =
      ((g.a * (x - x') ^ 2 + 2 * g.b * (x - x') * (y - y') +
        g.c * (y - y') ^ 2 : ℚ) : ℝ) := by
  rw [dist_eq_norm]
  have he : (O + (x : ℝ) • u + (y : ℝ) • v) -
      (O + (x' : ℝ) • u + (y' : ℝ) • v) =
      ((x : ℝ) - (x' : ℝ)) • u + ((y : ℝ) - (y' : ℝ)) • v := by
    simp only [sub_smul]
    abel
  rw [he, g.norm_sq]
  push_cast
  rfl

/-- The positive rational parameter obtained by completing the square and
normalizing by the first squared side length. -/
def Gram.D {u v : ℝ²} (g : Gram u v) : ℚ :=
  (g.a * g.c - g.b ^ 2) / g.a ^ 2

lemma Gram.D_pos {u v : ℝ²} (g : Gram u v) : 0 < g.D :=
  div_pos g.det_pos (sq_pos_of_pos g.a_pos)

/-- Exact rational completion of the square. -/
theorem Gram.complete_square {u v : ℝ²} (g : Gram u v) (x y : ℚ) :
    g.a * x ^ 2 + 2 * g.b * x * y + g.c * y ^ 2 =
      g.a * ((x + (g.b / g.a) * y) ^ 2 + g.D * y ^ 2) := by
  have ha : g.a ≠ 0 := ne_of_gt g.a_pos
  dsimp [Gram.D]
  field_simp
  ring

/-- Positive definiteness, stated entirely over the rationals. -/
theorem Gram.positive_definite {u v : ℝ²} (g : Gram u v) {x y : ℚ}
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < g.a * x ^ 2 + 2 * g.b * x * y + g.c * y ^ 2 := by
  rw [g.complete_square]
  apply mul_pos g.a_pos
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr hy)
    simpa [hy] using sq_pos_of_ne_zero hx
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos g.D_pos (sq_pos_of_ne_zero hy))

private lemma rational_dist_of_pairwise {S : Set ℝ²}
    (hS : S.Pairwise (fun P Q => dist P Q ∈ Set.range (Rat.cast : ℚ → ℝ)))
    {P Q : ℝ²} (hP : P ∈ S) (hQ : Q ∈ S) :
    dist P Q ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  by_cases h : P = Q
  · exact ⟨0, by simp [h]⟩
  · exact hS hP hQ h

/-- A rational-distance set containing a noncollinear triple is contained in
that triple's affine span over `ℚ`. No finiteness assumption is needed. -/
theorem subset_affineSpan_rat {S : Set ℝ²} {A B C : ℝ²}
    (hS : S.Pairwise (fun P Q => dist P Q ∈ Set.range (Rat.cast : ℚ → ℝ)))
    (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set ℝ²)) :
    S ⊆ (affineSpan ℚ ({A, B, C} : Set ℝ²) : Set ℝ²) := by
  obtain ⟨g⟩ := exists_gram hABC (rational_dist_of_pairwise hS hA hB)
    (rational_dist_of_pairwise hS hA hC) (rational_dist_of_pairwise hS hB hC)
  intro P hP
  obtain ⟨x, y, hxy⟩ := g.affine_coordinates (rational_dist_of_pairwise hS hP hA)
    (rational_dist_of_pairwise hS hP hB) (rational_dist_of_pairwise hS hP hC)
  let F := affineSpan ℚ ({A, B, C} : Set ℝ²)
  have ha : A ∈ F := mem_affineSpan ℚ (by simp)
  have hb : B ∈ F := mem_affineSpan ℚ (by simp)
  have hc : C ∈ F := mem_affineSpan ℚ (by simp)
  have hm := F.smul_vsub_vadd_mem y hc ha (F.smul_vsub_vadd_mem x hb ha ha)
  change P ∈ F
  rw [hxy]
  simpa only [vsub_eq_sub, vadd_eq_add, Rat.cast_smul_eq_qsmul, add_comm, add_left_comm,
    add_assoc] using hm

/-- The norm polynomial on rational pairs representing `x + y √(-D)`. -/
def weightedSq (D x y : ℚ) : ℚ := x ^ 2 + D * y ^ 2

/-- The ordinary Euclidean realization of a weighted rational pair.
Its Cartesian coordinates are `(x, √D * y)`, not generally a rational pair. -/
noncomputable def weightedPoint (D : ℚ) (z : ℚ × ℚ) : ℝ² :=
  WithLp.toLp 2 ![(z.1 : ℝ), Real.sqrt (D : ℝ) * (z.2 : ℝ)]

/-- The weighted polynomial is exactly the squared Euclidean metric under
`weightedPoint`. -/
theorem dist_weightedPoint_sq {D : ℚ} (hD : 0 ≤ D) (z w : ℚ × ℚ) :
    dist (weightedPoint D z) (weightedPoint D w) ^ 2 =
      (weightedSq D (z.1 - w.1) (z.2 - w.2) : ℝ) := by
  rw [Certificate.dist_sq]
  dsimp [weightedPoint, weightedSq]
  push_cast
  rw [← mul_sub, mul_pow, Real.sq_sqrt (by exact_mod_cast hD)]

/-- A finite noncollinear rational-distance configuration has an exact weighted
rational normal form, up to a *rational* similarity factor `r > 0`.
The coordinates remain injective, and every weighted squared distance is a
square of a nonnegative rational length. This is only a forward reduction. -/
theorem finite_normal_form {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (a b c : Fin n) (hABC : ¬ Collinear ℝ ({p a, p b, p c} : Set ℝ²))
    (hdist : ∀ i j, dist (p i) (p j) ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ r D : ℚ, 0 < r ∧ 0 < D ∧
      ∃ (z : Fin n → ℚ × ℚ) (length : Fin n → Fin n → ℚ),
        Function.Injective z ∧ Similar p (fun i => weightedPoint D (z i)) ∧
        ∀ i j, 0 ≤ length i j ∧
          weightedSq D ((z i).1 - (z j).1) ((z i).2 - (z j).2) = length i j ^ 2 ∧
          dist (p i) (p j) = ((r * length i j : ℚ) : ℝ) := by
  classical
  obtain ⟨g⟩ := exists_gram hABC (hdist a b) (hdist a c) (hdist b c)
  obtain ⟨r, hr⟩ := hdist a b
  have hrpos : 0 < r := by
    have : 0 < (r : ℝ) := by
      rw [hr]
      exact dist_pos.mpr (ne₁₂_of_not_collinear hABC)
    exact_mod_cast this
  have hrne : r ≠ 0 := ne_of_gt hrpos
  have ga : g.a = r ^ 2 := by
    apply Rat.cast_injective (α := ℝ)
    rw [← g.aa, inner_sub_self, dist_comm (p b) (p a), ← hr]
    push_cast
    rfl
  choose x y hxy using fun i => g.affine_coordinates (hdist i a) (hdist i b) (hdist i c)
  let z : Fin n → ℚ × ℚ := fun i => (x i + (g.b / g.a) * y i, y i)
  have hmetric (i j : Fin n) : dist (p i) (p j) ^ 2 =
      ((r ^ 2 * weightedSq g.D ((z i).1 - (z j).1) ((z i).2 - (z j).2) : ℚ) : ℝ) := by
    calc
      dist (p i) (p j) ^ 2 =
          ((g.a * (x i - x j) ^ 2 + 2 * g.b * (x i - x j) * (y i - y j) +
            g.c * (y i - y j) ^ 2 : ℚ) : ℝ) := by
        rw [hxy i, hxy j]
        exact g.dist_sq (p a) (x i) (y i) (x j) (y j)
      _ = _ := by
        congr 1
        rw [← ga, g.complete_square]
        dsimp [z, weightedSq]
        ring
  choose d hd using hdist
  let length : Fin n → Fin n → ℚ := fun i j => d i j / r
  have hlength (i j : Fin n) : 0 ≤ length i j ∧
      weightedSq g.D ((z i).1 - (z j).1) ((z i).2 - (z j).2) = length i j ^ 2 ∧
      dist (p i) (p j) = ((r * length i j : ℚ) : ℝ) := by
    have hdnonneg : 0 ≤ d i j := by
      have : 0 ≤ (d i j : ℝ) := by rw [hd]; exact dist_nonneg
      exact_mod_cast this
    have hq : d i j ^ 2 =
        r ^ 2 * weightedSq g.D ((z i).1 - (z j).1) ((z i).2 - (z j).2) := by
      have hm := hmetric i j
      rw [← hd] at hm
      exact_mod_cast hm
    refine ⟨div_nonneg hdnonneg hrpos.le, ?_, ?_⟩
    · dsimp [length]
      rw [div_pow, eq_div_iff (pow_ne_zero 2 hrne)]
      rw [mul_comm, ← hq]
    · rw [← hd]
      congr 1
      dsimp [length]
      rw [mul_comm r, div_mul_cancel₀ _ hrne]
  have hz : Function.Injective z := by
    intro i j hij
    apply hp
    apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    simpa [hij, weightedSq] using hmetric i j
  have hsim : Similar p (fun i => weightedPoint g.D (z i)) := by
    apply similar_iff_exists_pos_dist_eq.mpr
    refine ⟨(r : ℝ), by exact_mod_cast hrpos, ?_⟩
    intro i j
    have hl := hlength i j
    have hw : dist (weightedPoint g.D (z i)) (weightedPoint g.D (z j)) =
        (length i j : ℝ) := by
      apply (sq_eq_sq₀ dist_nonneg (by exact_mod_cast hl.1)).mp
      rw [dist_weightedPoint_sq g.D_pos.le, hl.2.1]
      push_cast
      rfl
    rw [hw]
    simpa only [Rat.cast_mul] using hl.2.2
  exact ⟨r, g.D, hrpos, g.D_pos, z, length, hz, hsim, hlength⟩

end Erdos213.ArithmeticNormalForm
