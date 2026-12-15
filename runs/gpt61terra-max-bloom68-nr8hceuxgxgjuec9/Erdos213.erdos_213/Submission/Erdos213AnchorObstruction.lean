import Mathlib
import Submission.Spec

/-!
# Integral distances to a fixed triangle

A point simultaneously at integer distance from three fixed noncollinear
anchors is among finitely many candidates; the proof is an explicit quadratic
elimination.  Consequences include a formal planar Anning–Erdős theorem and
an obstruction to constructing unbounded sets by repeatedly appending points
to one fixed noncollinear triangle.

This file imports `Submission.Spec` only for the definition of `NonTrilinear`.
The admitted conjecture and disproof statements are not used.
-/
namespace Anchor213

/-- `A=(0,0), B=(a,0), C=(u,v)`. With distance differences `k,l`,
    the coordinates of P are uniquely affine in `t=dist(P,A)`. -/
theorem extension_coordinates (a u v x y t k l : ℝ) (ha : a ≠ 0) (hv : v ≠ 0)
    (hA : x^2 + y^2 = t^2)
    (hB : (x-a)^2 + y^2 = (t+k)^2)
    (hC : (x-u)^2 + (y-v)^2 = (t+l)^2) :
    x = (a^2-k^2-2*k*t)/(2*a) ∧
    y = (u^2+v^2-l^2-2*l*t-2*u*x)/(2*v) := by
  constructor
  · apply (eq_div_iff (mul_ne_zero (by norm_num) ha)).2
    nlinarith [hA,hB]
  · apply (eq_div_iff (mul_ne_zero (by norm_num) hv)).2
    nlinarith [hA,hC]

/-- The resulting quadratic cannot vanish identically when the anchors
    are noncollinear. Its constant and quadratic coefficients cannot both be zero. -/
theorem nonzero_quadratic (a u v k l x0 x1 y0 y1 : ℝ) (ha : a ≠ 0) (hv : v ≠ 0)
    (hx0 : 2*a*x0 = a^2-k^2)
    (hx1 : a*x1 = -k)
    (hy0 : 2*u*x0+2*v*y0 = u^2+v^2-l^2)
    (hy1 : u*x1+v*y1 = -l) :
    x0^2+y0^2 ≠ 0 ∨ x1^2+y1^2-1 ≠ 0 := by
  by_contra H
  push Not at H
  obtain ⟨hz, ht⟩ := H
  have x0z : x0 = 0 := by nlinarith [sq_nonneg y0]
  have y0z : y0 = 0 := by nlinarith [sq_nonneg x0]
  have hk : k^2 = a^2 := by rw [x0z] at hx0; nlinarith
  have hl : l^2 = u^2+v^2 := by rw [x0z, y0z] at hy0; nlinarith
  have haxsq : (a*x1)^2 = k^2 := by rw [hx1]; ring
  have hprod : a^2*(x1^2-1) = 0 := by nlinarith [haxsq, hk]
  have hx : x1^2 = 1 := by
    have hh := (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 ha)
    linarith
  have hy : y1 = 0 := by nlinarith [sq_nonneg y1]
  have hux : u*x1 = -l := by rw [hy] at hy1; nlinarith
  have huxsq : (u*x1)^2 = l^2 := by rw [hux]; ring
  have hl2 : l^2 = u^2 := by nlinarith [huxsq, hx]
  have hv2 : v^2 = 0 := by linarith
  exact hv (sq_eq_zero_iff.mp hv2)

open Polynomial

noncomputable def normPolynomial (x0 x1 y0 y1 : ℝ) : Polynomial ℝ :=
  (C x0 + C x1 * X)^2 + (C y0 + C y1 * X)^2 - X^2

lemma eval_normPolynomial (x0 x1 y0 y1 t : ℝ) :
    (normPolynomial x0 x1 y0 y1).eval t =
      (x0+x1*t)^2+(y0+y1*t)^2-t^2 := by
  simp [normPolynomial]

theorem normPolynomial_ne_zero (x0 x1 y0 y1 : ℝ)
    (h : x0^2+y0^2 ≠ 0 ∨ x1^2+y1^2-1 ≠ 0) :
    normPolynomial x0 x1 y0 y1 ≠ 0 := by
  intro hp0
  have h0 := congrArg (Polynomial.eval (0 : ℝ)) hp0
  have h1 := congrArg (Polynomial.eval (1 : ℝ)) hp0
  have hm1 := congrArg (Polynomial.eval (-1 : ℝ)) hp0
  simp only [eval_normPolynomial, eval_zero] at h0 h1 hm1
  rcases h with h | h
  · apply h
    nlinarith [h0]
  · apply h
    nlinarith [h0, h1, hm1]

lemma normPolynomial_degree_le_two (x0 x1 y0 y1 : ℝ) :
    (normPolynomial x0 x1 y0 y1).natDegree ≤ 2 := by
  have haff (z w : ℝ) : (C z + C w * X).natDegree ≤ 1 := by
    calc
      _ ≤ max (C z).natDegree (C w * X).natDegree := natDegree_add_le _ _
      _ ≤ max 0 1 := max_le_max (by simp) ((natDegree_C_mul_le w X).trans (by simp))
      _ = 1 := by norm_num
  have hsquare (z w : ℝ) : ((C z + C w * X)^2).natDegree ≤ 2 := by
    calc
      _ ≤ 2 * (C z + C w * X).natDegree := natDegree_pow_le
      _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 (haff z w)
      _ = 2 := by norm_num
  dsimp [normPolynomial]
  calc
    _ ≤ max ((C x0 + C x1 * X)^2 + (C y0 + C y1 * X)^2).natDegree (X^2).natDegree := natDegree_sub_le _ _
    _ ≤ max 2 2 := max_le_max ((natDegree_add_le _ _).trans (max_le (hsquare x0 x1) (hsquare y0 y1))) (natDegree_X_pow_le 2)
    _ = 2 := by norm_num

/-- An affine parametrization intersects the cone in finitely many points. -/
theorem affine_roots_finite (x0 x1 y0 y1 : ℝ)
    (h : x0^2+y0^2 ≠ 0 ∨ x1^2+y1^2-1 ≠ 0) :
    {t : ℝ | (x0+x1*t)^2+(y0+y1*t)^2 = t^2}.Finite := by
  have hp := normPolynomial_ne_zero x0 x1 y0 y1 h
  convert (Polynomial.finite_setOfPred_isRoot hp) using 1
  ext t
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, eval_normPolynomial, sub_eq_zero]

/-- There are at most two such parameters. -/
theorem affine_roots_card_le_two (x0 x1 y0 y1 : ℝ)
    (h : x0^2+y0^2 ≠ 0 ∨ x1^2+y1^2-1 ≠ 0) :
    {t : ℝ | (x0+x1*t)^2+(y0+y1*t)^2 = t^2}.ncard ≤ 2 := by
  classical
  let S : Set ℝ := {t | (x0+x1*t)^2+(y0+y1*t)^2 = t^2}
  have hf : S.Finite := affine_roots_finite x0 x1 y0 y1 h
  have hp := normPolynomial_ne_zero x0 x1 y0 y1 h
  have hsub : hf.toFinset.val ⊆ (normPolynomial x0 x1 y0 y1).roots := by
    intro t ht
    have hroot : (x0+x1*t)^2+(y0+y1*t)^2 = t^2 := hf.mem_toFinset.mp ht
    exact (Polynomial.mem_roots hp).2 (by simp [Polynomial.IsRoot, eval_normPolynomial, hroot])
  calc
    S.ncard = hf.toFinset.card := Set.ncard_eq_toFinset_card _ _
    _ ≤ (normPolynomial x0 x1 y0 y1).natDegree := Polynomial.card_le_degree_of_subset_roots hsub
    _ ≤ 2 := normPolynomial_degree_le_two x0 x1 y0 y1

/-- Points with prescribed signed distance differences to the three anchors. -/
def extension (a u v k l : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ t : ℝ,
    p.1^2+p.2^2 = t^2 ∧
    (p.1-a)^2+p.2^2 = (t+k)^2 ∧
    (p.1-u)^2+(p.2-v)^2 = (t+l)^2}

/-- Fixed difference pair implies at most the roots of a nonzero quadratic. -/
theorem extension_finite_and_card (a u v k l : ℝ) (ha : a ≠ 0) (hv : v ≠ 0) :
    (extension a u v k l).Finite ∧ (extension a u v k l).ncard ≤ 2 := by
  let x0 := (a^2-k^2)/(2*a)
  let x1 := -k/a
  let y0 := (u^2+v^2-l^2-2*u*x0)/(2*v)
  let y1 := (-l-u*x1)/v
  have hx0 : 2*a*x0 = a^2-k^2 := by dsimp [x0]; field_simp
  have hx1 : a*x1 = -k := by dsimp [x1]; field_simp
  have hy0 : 2*u*x0+2*v*y0 = u^2+v^2-l^2 := by
    dsimp [y0]
    field_simp
    ring
  have hy1 : u*x1+v*y1 = -l := by
    dsimp [y1]
    field_simp
    ring
  have hc := nonzero_quadratic a u v k l x0 x1 y0 y1 ha hv hx0 hx1 hy0 hy1
  let roots : Set ℝ := {t | (x0+x1*t)^2+(y0+y1*t)^2 = t^2}
  have hr : roots.Finite := affine_roots_finite x0 x1 y0 y1 hc
  have hf := hr.image (fun t => (x0+x1*t,y0+y1*t))
  have hsub : extension a u v k l ⊆ (fun t : ℝ => (x0+x1*t,y0+y1*t)) '' roots := by
    intro p hp
    obtain ⟨t,hA,hB,hC⟩ := hp
    obtain ⟨hx,hy⟩ := extension_coordinates a u v p.1 p.2 t k l ha hv hA hB hC
    have hxa : p.1 = x0+x1*t := by
      rw [hx]
      dsimp [x0,x1]
      field_simp
      ring
    have hya : p.2 = y0+y1*t := by
      rw [hy,hxa]
      dsimp [y0,y1]
      field_simp
      ring
    refine ⟨t, ?_, ?_⟩
    · change (x0+x1*t)^2+(y0+y1*t)^2 = t^2
      rw [← hxa, ← hya]
      exact hA
    · exact Prod.ext hxa.symm hya.symm

  refine ⟨hf.subset hsub, ?_⟩
  calc
    _ ≤ ((fun t : ℝ => (x0+x1*t,y0+y1*t)) '' roots).ncard := Set.ncard_le_ncard hsub hf
    _ ≤ roots.ncard := Set.ncard_image_le hr
    _ ≤ 2 := affine_roots_card_le_two x0 x1 y0 y1 hc

theorem extension_finite (a u v k l : ℝ) (ha : a ≠ 0) (hv : v ≠ 0) :
    (extension a u v k l).Finite := (extension_finite_and_card a u v k l ha hv).1

theorem extension_card_le_two (a u v k l : ℝ) (ha : a ≠ 0) (hv : v ≠ 0) :
    (extension a u v k l).ncard ≤ 2 := (extension_finite_and_card a u v k l ha hv).2

/-- For finite sets of distance differences, the total number of possible
    extension points is at most twice the product of their cardinalities. -/
theorem extension_union_card_le (a u v : ℝ) (ha : a ≠ 0) (hv : v ≠ 0)
    (K L : Finset ℤ) :
    (⋃ k ∈ K, ⋃ l ∈ L, extension a u v (k : ℝ) (l : ℝ)).ncard ≤
      2 * K.card * L.card := by
  classical
  calc
    _ ≤ ∑ k ∈ K, (⋃ l ∈ L, extension a u v (k : ℝ) (l : ℝ)).ncard :=
      K.set_ncard_biUnion_le _
    _ ≤ ∑ _k ∈ K, L.card * 2 := by
      apply Finset.sum_le_sum
      intro k hk
      calc
        _ ≤ ∑ l ∈ L, (extension a u v (k : ℝ) (l : ℝ)).ncard := L.set_ncard_biUnion_le _
        _ ≤ ∑ _l ∈ L, 2 := by
          apply Finset.sum_le_sum
          intro l hl
          exact extension_card_le_two a u v (k : ℝ) (l : ℝ) ha hv
        _ = L.card * 2 := by simp
    _ = K.card * (L.card * 2) := by simp
    _ = 2 * K.card * L.card := by ring

abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def mkPt (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
def coords (p : Plane) : ℝ × ℝ := (p 0,p 1)

@[simp] lemma mkPt_x (x y : ℝ) : mkPt x y 0 = x := by simp [mkPt]
@[simp] lemma mkPt_y (x y : ℝ) : mkPt x y 1 = y := by simp [mkPt]

lemma coords_injective : Function.Injective coords := by
  intro p q h
  apply PiLp.ext
  intro i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma plane_dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0-q 0)^2 + (p 1-q 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- All points at integer distances from three fixed, normalized noncollinear
    anchors form a finite set, even without mutual distance assumptions. -/
theorem integral_neighbors_finite (a u v : ℝ) (ha : a ≠ 0) (hv : v ≠ 0) :
    {p : Plane | dist p (mkPt 0 0) ∈ Set.range (Int.cast : ℤ → ℝ) ∧
      dist p (mkPt a 0) ∈ Set.range (Int.cast : ℤ → ℝ) ∧
      dist p (mkPt u v) ∈ Set.range (Int.cast : ℤ → ℝ)}.Finite := by
  let A := mkPt 0 0
  let B := mkPt a 0
  let C := mkPt u v
  obtain ⟨M, hM⟩ := exists_nat_gt (max (dist B A) (dist C A))
  let I : Set ℤ := Set.Icc (-(M : ℤ)) (M : ℤ)
  have hIfin : I.Finite := Set.finite_Icc _ _
  let U : Set (ℝ × ℝ) := ⋃ k ∈ I, ⋃ l ∈ I, extension a u v (k : ℝ) (l : ℝ)
  have hU : U.Finite := by
    apply hIfin.biUnion
    intro k _
    apply hIfin.biUnion
    intro l _
    exact extension_finite a u v k l ha hv
  apply (Set.Finite.preimage coords_injective.injOn hU).subset
  intro p hp
  change dist p A ∈ Set.range (Int.cast : ℤ → ℝ) ∧
    dist p B ∈ Set.range (Int.cast : ℤ → ℝ) ∧
    dist p C ∈ Set.range (Int.cast : ℤ → ℝ) at hp
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩,⟨s,hs⟩⟩ := hp
  let k : ℤ := n-m
  let l : ℤ := s-m
  have hk : (k : ℝ) = dist p B - dist p A := by dsimp [k]; push_cast; rw [hn,hm]
  have hl : (l : ℝ) = dist p C - dist p A := by dsimp [l]; push_cast; rw [hs,hm]
  have hkb : |(k : ℝ)| ≤ dist B A := by
    rw [hk,dist_comm p B,dist_comm p A]
    exact abs_dist_sub_le B A p
  have hlb : |(l : ℝ)| ≤ dist C A := by
    rw [hl,dist_comm p C,dist_comm p A]
    exact abs_dist_sub_le C A p
  have hkI : k ∈ I := by
    change -(M : ℤ) ≤ k ∧ k ≤ M
    have hbR : -(M : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ M := by
      have h := abs_le.mp hkb
      have hM' : dist B A < M := lt_of_le_of_lt (le_max_left _ _) hM
      constructor <;> linarith
    exact ⟨by exact_mod_cast hbR.1, by exact_mod_cast hbR.2⟩
  have hlI : l ∈ I := by
    change -(M : ℤ) ≤ l ∧ l ≤ M
    have hbR : -(M : ℝ) ≤ (l : ℝ) ∧ (l : ℝ) ≤ M := by
      have h := abs_le.mp hlb
      have hM' : dist C A < M := lt_of_le_of_lt (le_max_right _ _) hM
      constructor <;> linarith
    exact ⟨by exact_mod_cast hbR.1, by exact_mod_cast hbR.2⟩
  change coords p ∈ U
  refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkI, ?_⟩⟩
  refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨hlI, ?_⟩⟩
  change ∃ t : ℝ, (p 0)^2+(p 1)^2 = t^2 ∧
    (p 0-a)^2+(p 1)^2 = (t+(k : ℝ))^2 ∧
    (p 0-u)^2+(p 1-v)^2 = (t+(l : ℝ))^2
  refine ⟨dist p A, ?_, ?_, ?_⟩
  · have h := plane_dist_sq p A
    simp [A] at h
    exact h.symm
  · have h := plane_dist_sq p B
    simp [B] at h
    have hd : dist p B = dist p A + (k : ℝ) := by rw [hk]; ring
    rw [hd] at h
    exact h.symm
  · have h := plane_dist_sq p C
    simp [C] at h
    have hd : dist p C = dist p A + (l : ℝ) := by rw [hl]; ring
    rw [hd] at h
    exact h.symm

/-- Twice the oriented area of a triangle. -/
def crossAnchors (A B C : Plane) : ℝ :=
  (B 0-A 0)*(C 1-A 1) - (B 1-A 1)*(C 0-A 0)

/-- Translate A to the origin and rotate the ray AB to the positive x-axis. -/
noncomputable def normalize (A B P : Plane) : Plane :=
  mkPt (((B 0-A 0)*(P 0-A 0)+(B 1-A 1)*(P 1-A 1))/dist B A)
       (((B 0-A 0)*(P 1-A 1)-(B 1-A 1)*(P 0-A 0))/dist B A)

lemma normalize_A (A B : Plane) : normalize A B A = mkPt 0 0 := by
  apply coords_injective
  simp [coords, normalize]

lemma normalize_B (A B : Plane) (hBA : B ≠ A) :
    normalize A B B = mkPt (dist B A) 0 := by
  have hd : dist B A ≠ 0 := dist_ne_zero.mpr hBA
  have hsq := plane_dist_sq B A
  apply coords_injective
  apply Prod.ext
  · simp only [coords, normalize, mkPt_x]
    apply (div_eq_iff hd).2
    nlinarith [hsq]
  · simp only [coords, normalize, mkPt_y]
    have h : (B 0-A 0)*(B 1-A 1) - (B 1-A 1)*(B 0-A 0) = 0 := by ring
    simp [h]

lemma normalize_dist (A B P Q : Plane) (hBA : B ≠ A) :
    dist (normalize A B P) (normalize A B Q) = dist P Q := by
  have hd : dist B A ≠ 0 := dist_ne_zero.mpr hBA
  have hsqB := plane_dist_sq B A
  have hsqP := plane_dist_sq P Q
  have hsqT := plane_dist_sq (normalize A B P) (normalize A B Q)
  simp only [normalize, mkPt_x, mkPt_y] at hsqT
  have hid :
      (((B 0-A 0)*(P 0-A 0)+(B 1-A 1)*(P 1-A 1))/dist B A -
       ((B 0-A 0)*(Q 0-A 0)+(B 1-A 1)*(Q 1-A 1))/dist B A)^2 +
      (((B 0-A 0)*(P 1-A 1)-(B 1-A 1)*(P 0-A 0))/dist B A -
       ((B 0-A 0)*(Q 1-A 1)-(B 1-A 1)*(Q 0-A 0))/dist B A)^2 =
       ((B 0-A 0)^2+(B 1-A 1)^2)/dist B A^2 * ((P 0-Q 0)^2+(P 1-Q 1)^2) := by
    field_simp
    ring
  rw [← hsqB, div_self (pow_ne_zero _ hd), one_mul, ← hsqP] at hid
  have hnew : dist (normalize A B P) (normalize A B Q)^2 = dist P Q^2 := hsqT.trans hid
  have hnonneg1 := dist_nonneg (x := normalize A B P) (y := normalize A B Q)
  have hnonneg2 := dist_nonneg (x := P) (y := Q)
  nlinarith

lemma normalize_injective (A B : Plane) (hBA : B ≠ A) :
    Function.Injective (normalize A B) := by
  intro P Q heq
  apply dist_eq_zero.mp
  rw [← normalize_dist A B P Q hBA, heq, dist_self]

lemma normalize_C_y (A B C : Plane) : normalize A B C 1 = crossAnchors A B C / dist B A := by
  simp [normalize, crossAnchors]

/-- For arbitrary fixed anchors with nonzero determinant, the set of points
    having integer distances to all three anchors is finite. -/
theorem integral_neighbors_finite_of_cross (A B C : Plane) (hc : crossAnchors A B C ≠ 0) :
    {p : Plane | dist p A ∈ Set.range (Int.cast : ℤ → ℝ) ∧
      dist p B ∈ Set.range (Int.cast : ℤ → ℝ) ∧
      dist p C ∈ Set.range (Int.cast : ℤ → ℝ)}.Finite := by
  have hBA : B ≠ A := by
    intro h
    subst B
    apply hc
    simp [crossAnchors]
  have hd : dist B A ≠ 0 := dist_ne_zero.mpr hBA
  let u := normalize A B C 0
  let v := normalize A B C 1
  have hv : v ≠ 0 := by
    dsimp [v]
    rw [normalize_C_y]
    exact div_ne_zero hc hd
  have hT : normalize A B C = mkPt u v := by
    apply coords_injective
    simp [coords, u, v]
  have hfin := integral_neighbors_finite (dist B A) u v hd hv
  apply (Set.Finite.preimage (normalize_injective A B hBA).injOn hfin).subset
  intro p ⟨hpa, hpb, hpc⟩
  change dist (normalize A B p) (mkPt 0 0) ∈ Set.range (Int.cast : ℤ → ℝ) ∧
    dist (normalize A B p) (mkPt (dist B A) 0) ∈ Set.range (Int.cast : ℤ → ℝ) ∧
    dist (normalize A B p) (mkPt u v) ∈ Set.range (Int.cast : ℤ → ℝ)
  rw [← normalize_A A B, ← normalize_B A B hBA, ← hT]
  simpa only [normalize_dist A B _ _ hBA] using And.intro hpa (And.intro hpb hpc)

lemma collinear_of_coordinates (A B C : Plane) (r : ℝ)
    (h0 : C 0 = r*(B 0-A 0)+A 0)
    (h1 : C 1 = r*(B 1-A 1)+A 1) : Collinear ℝ ({A,B,C} : Set Plane) := by
  have hC : C = r • (B-A) + A := by
    apply PiLp.ext
    intro i
    fin_cases i
    · simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using h0
    · simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using h1
  apply (collinear_iff_of_mem (k := ℝ) (s := ({A,B,C} : Set Plane)) (p₀ := A) (by simp)).2
  refine ⟨B-A, ?_⟩
  intro P hP
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
  rcases hP with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨r, by simpa [vadd_eq_add] using hC⟩

lemma collinear_of_cross_zero (A B C : Plane) (h : crossAnchors A B C = 0) :
    Collinear ℝ ({A,B,C} : Set Plane) := by
  by_cases hBA : B = A
  · subst B
    simpa using (collinear_pair ℝ A C)
  have hb : (B 0 - A 0) ≠ 0 ∨ (B 1 - A 1) ≠ 0 := by
    by_contra hb
    push Not at hb
    have h0 : B 0 = A 0 := sub_eq_zero.mp hb.1
    have h1 : B 1 = A 1 := sub_eq_zero.mp hb.2
    apply hBA
    apply coords_injective
    exact Prod.ext h0 h1
  have hc : (B 0-A 0)*(C 1-A 1) = (B 1-A 1)*(C 0-A 0) := by
    dsimp [crossAnchors] at h
    linarith
  rcases hb with hb0 | hb1
  · let r := (C 0-A 0)/(B 0-A 0)
    apply collinear_of_coordinates A B C r
    · dsimp [r]
      field_simp
      ring
    · dsimp [r]
      field_simp
      nlinarith [hc]
  · let r := (C 1-A 1)/(B 1-A 1)
    apply collinear_of_coordinates A B C r
    · dsimp [r]
      field_simp
      nlinarith [hc]
    · dsimp [r]
      field_simp
      ring

/-- Any three noncollinear anchors, not necessarily integral-distance apart,
    admit only finitely many points simultaneously at integral distance from all of them. -/
theorem integral_neighbors_finite_of_noncollinear (A B C : Plane)
    (h : ¬ Collinear ℝ ({A,B,C} : Set Plane)) :
    {p : Plane | dist p A ∈ Set.range (Int.cast : ℤ → ℝ) ∧
      dist p B ∈ Set.range (Int.cast : ℤ → ℝ) ∧
      dist p C ∈ Set.range (Int.cast : ℤ → ℝ)}.Finite := by
  apply integral_neighbors_finite_of_cross A B C
  intro hz
  exact h (collinear_of_cross_zero A B C hz)

/-- Any integral-distance set containing a noncollinear triple is finite. -/
theorem finite_integral_superset (S : Set Plane) (A B C : Plane)
    (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S)
    (hnc : ¬ Collinear ℝ ({A,B,C} : Set Plane))
    (hint : S.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ))) :
    S.Finite := by
  apply (integral_neighbors_finite_of_noncollinear A B C hnc).subset
  intro p hp
  have hdist (q : Plane) (hq : q ∈ S) : dist p q ∈ Set.range (Int.cast : ℤ → ℝ) := by
    by_cases hpq : p = q
    · subst q
      exact ⟨0, by simp⟩
    · exact hint hp hq hpq
  exact ⟨hdist A hA, hdist B hB, hdist C hC⟩

/-- Fixing a noncollinear triangle forbids an unbounded family of integral
    supersets. This is why naive induction by appending points cannot work. -/
theorem no_unbounded_extensions (A B C : Plane)
    (hnc : ¬ Collinear ℝ ({A,B,C} : Set Plane)) (T : ℕ → Set Plane)
    (hABC : ∀ n, A ∈ T n ∧ B ∈ T n ∧ C ∈ T n)
    (hint : ∀ n, (T n).Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)))
    (hunbounded : ∀ N : ℕ, ∃ n, N < (T n).ncard) : False := by
  let U : Set Plane := {p | dist p A ∈ Set.range (Int.cast : ℤ → ℝ) ∧
    dist p B ∈ Set.range (Int.cast : ℤ → ℝ) ∧
    dist p C ∈ Set.range (Int.cast : ℤ → ℝ)}
  have hU : U.Finite := integral_neighbors_finite_of_noncollinear A B C hnc
  obtain ⟨n, hn⟩ := hunbounded U.ncard
  have hsub : T n ⊆ U := by
    intro p hp
    have hdist (q : Plane) (hq : q ∈ T n) : dist p q ∈ Set.range (Int.cast : ℤ → ℝ) := by
      by_cases hpq : p = q
      · subst q
        exact ⟨0, by simp⟩
      · exact hint n hp hq hpq
    obtain ⟨hA,hB,hC⟩ := hABC n
    exact ⟨hdist A hA, hdist B hB, hdist C hC⟩
  exact (not_lt_of_ge (Set.ncard_le_ncard hsub hU)) hn

/-- Anning–Erdős: an infinite planar integral-distance set is collinear. -/
theorem infinite_integral_collinear (S : Set Plane) (hS : S.Infinite)
    (hint : S.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ))) :
    Collinear ℝ S := by
  obtain ⟨A,hA⟩ := hS.nonempty
  obtain ⟨B,hB,hBA⟩ := hS.exists_notMem_finite (Set.finite_singleton A)
  have hBA' : B ≠ A := by simpa using hBA
  have hAB : A ≠ B := hBA'.symm
  apply (collinear_iff_of_mem (k := ℝ) hA).mpr
  refine ⟨B-A, ?_⟩
  intro P hP
  have htri : Collinear ℝ ({A,B,P} : Set Plane) := by
    by_contra hn
    exact hS (finite_integral_superset S A B P hA hB hP hn hint)
  have hline : P ∈ affineSpan ℝ ({A,B} : Set Plane) :=
    htri.mem_affineSpan_of_mem_of_ne (p₁ := A) (p₂ := B) (p₃ := P)
      (by simp) (by simp) (by simp) hAB
  obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
  refine ⟨r, ?_⟩
  rw [← hr]
  simp [AffineMap.lineMap_apply, vadd_eq_add, add_comm]

/-- There is no infinite integral-distance set satisfying the specification's
    nontrilinearity predicate.  This does not preclude arbitrarily large finite sets. -/
theorem nontrilinear_integral_finite (S : Set Plane)
    (htri : EuclideanGeometry.NonTrilinear S)
    (hint : S.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ))) :
    S.Finite := by
  by_contra h
  have hinf : S.Infinite := h
  obtain ⟨A,hA⟩ := hinf.nonempty
  obtain ⟨B,hB,hBA⟩ := hinf.exists_notMem_finite (Set.finite_singleton A)
  have hp : ({A,B} : Set Plane).Finite := by simp
  obtain ⟨C,hC,hCnot⟩ := hinf.exists_notMem_finite hp
  have hBA' : B ≠ A := by simpa using hBA
  have hCA : C ≠ A := by intro e; apply hCnot; simp [e]
  have hCB : C ≠ B := by intro e; apply hCnot; simp [e]
  have hcol := infinite_integral_collinear S hinf hint
  have hsub : ({A,B,C} : Set Plane) ⊆ S := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have htri_col : Collinear ℝ ({A,B,C} : Set Plane) := hcol.subset hsub
  exact htri hA hB hC hBA'.symm hCB.symm hCA.symm htri_col

#print axioms nontrilinear_integral_finite
#print axioms no_unbounded_extensions
#print axioms extension_union_card_le
#print axioms extension_card_le_two
#print axioms affine_roots_card_le_two
#print axioms extension_coordinates
#print axioms nonzero_quadratic
#print axioms affine_roots_finite
#print axioms extension_finite
#print axioms integral_neighbors_finite
#print axioms integral_neighbors_finite_of_cross
#print axioms integral_neighbors_finite_of_noncollinear
#print axioms finite_integral_superset
#print axioms infinite_integral_collinear
end Anchor213
