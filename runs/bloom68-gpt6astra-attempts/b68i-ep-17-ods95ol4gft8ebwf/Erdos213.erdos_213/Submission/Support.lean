import FormalConjecturesUtil

/-!
# Coordinate certificates for integral-distance configurations in the plane

This file is independent of `Submission.Spec`. It supplies sufficient, purely
integer-arithmetic conditions for finite configurations with no three collinear
and no four cospherical points. It does not settle Erdős problem 213 for arbitrary
cardinality.
-/

open EuclideanGeometry

namespace Support

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The plane point with the given integer coordinates. -/
def latticePoint (a b : ℤ) : Plane := !₂[(a : ℝ), (b : ℝ)]

@[simp] theorem latticePoint_zero (a b : ℤ) : latticePoint a b 0 = (a : ℝ) := rfl
@[simp] theorem latticePoint_one (a b : ℤ) : latticePoint a b 1 = (b : ℝ) := rfl

/-- Twice the signed area, written as a translated two-by-two determinant. -/
def orient {ι R : Type*} [CommRing R] (x y : ι → R) (i j k : ι) : R :=
  (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)

/-- The translated circle determinant. Its nonvanishing excludes cosphericity. -/
def circle {ι R : Type*} [CommRing R] (x y : ι → R) (i j k l : ι) : R :=
  let ux := x j - x i
  let uy := y j - y i
  let vx := x k - x i
  let vy := y k - y i
  let wx := x l - x i
  let wy := y l - y i
  (ux ^ 2 + uy ^ 2) * (vx * wy - vy * wx) -
    ux * ((vx ^ 2 + vy ^ 2) * wy - vy * (wx ^ 2 + wy ^ 2)) +
    uy * ((vx ^ 2 + vy ^ 2) * wx - vx * (wx ^ 2 + wy ^ 2))

/-- The Euclidean, rather than product-sup, distance formula. -/
theorem plane_dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- A nonnegative integer square certificate determines the actual distance. -/
theorem latticePoint_dist {a b c e r : ℤ}
    (hsq : (a - c) ^ 2 + (b - e) ^ 2 = r ^ 2) (hr : 0 ≤ r) :
    dist (latticePoint a b) (latticePoint c e) = (r : ℝ) := by
  apply (sq_eq_sq₀ dist_nonneg (by exact_mod_cast hr)).mp
  rw [plane_dist_sq]
  simp only [latticePoint_zero, latticePoint_one]
  exact_mod_cast hsq

@[simp] theorem latticePoint_inj {a b c e : ℤ} :
    latticePoint a b = latticePoint c e ↔ a = c ∧ b = e := by
  constructor
  · intro h
    have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    simp only [latticePoint_zero, latticePoint_one] at h0 h1
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Collinearity forces the elementary orientation determinant to vanish. -/
theorem orient_eq_zero_of_collinear {a b c : Plane}
    (h : Collinear ℝ ({a, b, c} : Set Plane)) :
    orient (fun p : Plane => p 0) (fun p : Plane => p 1) a b c = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set Plane))).mp h
  obtain ⟨s, hs⟩ := hv b (by simp)
  obtain ⟨t, ht⟩ := hv c (by simp)
  unfold orient
  rw [hs, ht]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Equal distances to a center give a linear relation for translated squared norms. -/
theorem translated_sq_eq_of_dist_eq {a b o : Plane} (h : dist b o = dist a o) :
    (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 =
      2 * (o 0 - a 0) * (b 0 - a 0) + 2 * (o 1 - a 1) * (b 1 - a 1) := by
  have hsq := congrArg (fun r : ℝ => r ^ 2) h
  rw [plane_dist_sq, plane_dist_sq] at hsq
  nlinarith [hsq]

/-- Four points on a common sphere have zero translated circle determinant. -/
theorem circle_eq_zero_of_cospherical {Q : Set Plane} (hQ : Cospherical Q)
    {a b c e : Plane} (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (he : e ∈ Q) :
    circle (fun p : Plane => p 0) (fun p : Plane => p 1) a b c e = 0 := by
  obtain ⟨o, r, hr⟩ := hQ
  have hb' := translated_sq_eq_of_dist_eq ((hr b hb).trans (hr a ha).symm)
  have hc' := translated_sq_eq_of_dist_eq ((hr c hc).trans (hr a ha).symm)
  have he' := translated_sq_eq_of_dist_eq ((hr e he).trans (hr a ha).symm)
  dsimp only [circle]
  rw [hb', hc', he']
  ring

/-- Nonzero integer orientation certificates exclude collinear lattice triples. -/
theorem lattice_not_collinear {ι : Type*} (x y : ι → ℤ) (i j k : ι)
    (h : orient x y i j k ≠ 0) :
    ¬ Collinear ℝ ({latticePoint (x i) (y i), latticePoint (x j) (y j),
      latticePoint (x k) (y k)} : Set Plane) := by
  intro hc
  have hz := orient_eq_zero_of_collinear hc
  apply h
  unfold orient at hz ⊢
  simp only [latticePoint_zero, latticePoint_one] at hz
  exact_mod_cast hz

/-- Nonzero integer circle certificates exclude cospherical lattice quadruples. -/
theorem lattice_circle_ne_zero {ι : Type*} (x y : ι → ℤ) (i j k l : ι)
    (h : circle x y i j k l ≠ 0) {Q : Set Plane}
    (hi : latticePoint (x i) (y i) ∈ Q) (hj : latticePoint (x j) (y j) ∈ Q)
    (hk : latticePoint (x k) (y k) ∈ Q) (hl : latticePoint (x l) (y l) ∈ Q) :
    ¬ Cospherical Q := by
  intro hc
  have hz := circle_eq_zero_of_cospherical hc hi hj hk hl
  apply h
  dsimp only [circle] at hz ⊢
  simp only [latticePoint_zero, latticePoint_one] at hz
  exact_mod_cast hz

/-- The point set associated to an indexed integer-coordinate certificate. -/
def latticeSet {ι : Type*} (x y : ι → ℤ) : Set Plane :=
  Set.range (fun i => latticePoint (x i) (y i))

theorem latticeSet_finite {ι : Type*} [Finite ι] (x y : ι → ℤ) :
    (latticeSet x y).Finite := Set.finite_range _

theorem latticeMap_injective {ι : Type*} (x y : ι → ℤ)
    (hinj : Function.Injective (fun i => (x i, y i))) :
    Function.Injective (fun i => latticePoint (x i) (y i)) := by
  intro i j h
  apply hinj
  obtain ⟨hx, hy⟩ := latticePoint_inj.mp h
  exact Prod.ext hx hy

theorem latticeSet_ncard {ι : Type*} (x y : ι → ℤ)
    (hinj : Function.Injective (fun i => (x i, y i))) :
    (latticeSet x y).ncard = Nat.card ι :=
  Set.ncard_range_of_injective (latticeMap_injective x y hinj)

/-- Integer square and sign certificates imply all required integer distances. -/
theorem latticeSet_integerDistances {ι : Type*} (x y : ι → ℤ) (d : ι → ι → ℤ)
    (hsq : ∀ i j, (x i - x j) ^ 2 + (y i - y j) ^ 2 = d i j ^ 2)
    (hpos : ∀ i j, 0 ≤ d i j) :
    (latticeSet x y).Pairwise (fun p q => dist p q ∈ Set.range Int.cast) := by
  rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩ _
  exact ⟨d i j, (latticePoint_dist (hsq i j) (hpos i j)).symm⟩

/-- All distinct-triple determinant certificates give the exact `NonTrilinear` predicate. -/
theorem latticeSet_nonTrilinear {ι : Type*} (x y : ι → ℤ)
    (horient : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → orient x y i j k ≠ 0) :
    NonTrilinear (latticeSet x y) := by
  rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩ r ⟨k, rfl⟩ hij hjk hik
  apply lattice_not_collinear x y i j k
  apply horient i j k
  · exact fun h => hij (congrArg (fun t => latticePoint (x t) (y t)) h)
  · exact fun h => hjk (congrArg (fun t => latticePoint (x t) (y t)) h)
  · exact fun h => hik (congrArg (fun t => latticePoint (x t) (y t)) h)

/-- All distinct-quadruple certificates exclude every four-element cospherical subset. -/
theorem latticeSet_noFourCospherical {ι : Type*} [Finite ι] (x y : ι → ℤ)
    (hcircle : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circle x y i j k l ≠ 0) :
    ∀ Q : Set Plane, Q ⊆ latticeSet x y ∧ Q.ncard = 4 → ¬ Cospherical Q := by
  rintro Q ⟨hQ, hcard⟩
  have hfin : Q.Finite := (latticeSet_finite x y).subset hQ
  obtain ⟨a, b, c, e, ha, hb, hc, he, hab, hac, hae, hbc, hbe, hce⟩ :=
    (Set.three_lt_ncard_iff hfin).mp (by omega)
  obtain ⟨i, rfl⟩ := hQ ha
  obtain ⟨j, rfl⟩ := hQ hb
  obtain ⟨k, rfl⟩ := hQ hc
  obtain ⟨l, rfl⟩ := hQ he
  apply lattice_circle_ne_zero x y i j k l _ ha hb hc he
  apply hcircle i j k l
  · exact fun h => hab (congrArg (fun t => latticePoint (x t) (y t)) h)
  · exact fun h => hac (congrArg (fun t => latticePoint (x t) (y t)) h)
  · exact fun h => hae (congrArg (fun t => latticePoint (x t) (y t)) h)
  · exact fun h => hbc (congrArg (fun t => latticePoint (x t) (y t)) h)
  · exact fun h => hbe (congrArg (fun t => latticePoint (x t) (y t)) h)
  · exact fun h => hce (congrArg (fun t => latticePoint (x t) (y t)) h)

/-- The complete witness requirements, in the same order as `Erdos213For`.
This definition does not import, or modify, either target theorem. -/
def Configuration (S : Set Plane) (n : ℕ) : Prop :=
  S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
    (∀ Q : Set Plane, Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    (S.Pairwise fun p q => dist p q ∈ Set.range Int.cast)

/-- The general integer-coordinate bridge, with no restrictions on `n`.
The injectivity hypothesis concerns coordinate pairs, not the individual coordinates. -/
theorem lattice_configuration {n : ℕ} (x y : Fin n → ℤ) (d : Fin n → Fin n → ℤ)
    (hsq : ∀ i j, (x i - x j) ^ 2 + (y i - y j) ^ 2 = d i j ^ 2)
    (hpos : ∀ i j, 0 ≤ d i j)
    (hinj : Function.Injective (fun i => (x i, y i)))
    (horient : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → orient x y i j k ≠ 0)
    (hcircle : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circle x y i j k l ≠ 0) :
    Configuration (latticeSet x y) n := by
  refine ⟨latticeSet_finite x y, ?_, latticeSet_nonTrilinear x y horient,
    latticeSet_noFourCospherical x y hcircle, latticeSet_integerDistances x y d hsq hpos⟩
  simpa using latticeSet_ncard x y hinj

/-- Existential form of the coordinate bridge, definitionally matching the user predicate. -/
theorem exists_configuration_of_lattice {n : ℕ}
    (x y : Fin n → ℤ) (d : Fin n → Fin n → ℤ)
    (hsq : ∀ i j, (x i - x j) ^ 2 + (y i - y j) ^ 2 = d i j ^ 2)
    (hpos : ∀ i j, 0 ≤ d i j)
    (hinj : Function.Injective (fun i => (x i, y i)))
    (horient : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → orient x y i j k ≠ 0)
    (hcircle : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circle x y i j k l ≠ 0) :
    ∃ S : Set Plane, Configuration S n :=
  ⟨latticeSet x y, lattice_configuration x y d hsq hpos hinj horient hcircle⟩

/-- Every subset inherits all three geometric/arithmetic conditions and finiteness. -/
theorem Configuration.subset {S T : Set Plane} {n : ℕ}
    (hS : Configuration S n) (hTS : T ⊆ S) : Configuration T T.ncard := by
  obtain ⟨hfin, _, hnt, hnc, hd⟩ := hS
  refine ⟨hfin.subset hTS, rfl, Set.Triplewise.mono hTS hnt, ?_,
    Set.Pairwise.mono hTS hd⟩
  rintro Q ⟨hQT, hcard⟩
  exact hnc Q ⟨hQT.trans hTS, hcard⟩

theorem Configuration.subset_of_ncard {S T : Set Plane} {n m : ℕ}
    (hS : Configuration S n) (hTS : T ⊆ S) (hcard : T.ncard = m) :
    Configuration T m := by
  simpa only [hcard] using hS.subset hTS

/-- A configuration of size `n` has a configuration subset of every size `m ≤ n`. -/
theorem Configuration.exists_subset {S : Set Plane} {n m : ℕ}
    (hS : Configuration S n) (hm : m ≤ n) :
    ∃ T : Set Plane, T ⊆ S ∧ Configuration T m := by
  obtain ⟨T, hTS, hcard⟩ := Set.exists_subset_card_eq (hS.2.1.symm ▸ hm)
  exact ⟨T, hTS, hS.subset_of_ncard hTS hcard⟩

/-- Downward closure of the existential configuration property. -/
theorem exists_configuration_mono {n m : ℕ}
    (h : ∃ S : Set Plane, Configuration S n) (hm : m ≤ n) :
    ∃ T : Set Plane, Configuration T m := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨T, _, hT⟩ := hS.exists_subset hm
  exact ⟨T, hT⟩

namespace Four

/-- A small certificate using both repeated x- and repeated y-coordinates. -/
def x : Fin 4 → ℤ := ![0, 8, 4, 4]
def y : Fin 4 → ℤ := ![0, 0, 3, -3]
def d : Fin 4 → Fin 4 → ℤ :=
  ![![0, 8, 5, 5], ![8, 0, 5, 5], ![5, 5, 0, 6], ![5, 5, 6, 0]]

theorem distance_squares : ∀ i j : Fin 4,
    (x i - x j) ^ 2 + (y i - y j) ^ 2 = d i j ^ 2 := by decide

theorem distance_nonnegative : ∀ i j : Fin 4, 0 ≤ d i j := by decide

theorem coordinates_injective : Function.Injective (fun i => (x i, y i)) := by decide

theorem orientation_cert : ∀ i j k : Fin 4,
    i ≠ j → j ≠ k → i ≠ k → orient x y i j k ≠ 0 := by decide

theorem circle_cert : ∀ i j k l : Fin 4,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → circle x y i j k l ≠ 0 := by
  decide

theorem configuration : Configuration (latticeSet x y) 4 :=
  lattice_configuration x y d distance_squares distance_nonnegative coordinates_injective
    orientation_cert circle_cert

theorem latticeSet_eq : latticeSet x y =
    ({latticePoint 0 0, latticePoint 8 0, latticePoint 4 3, latticePoint 4 (-3)} : Set Plane) := by
  ext p
  simp [latticeSet, x, y, Fin.exists_fin_succ, eq_comm]

end Four

/-- The requested four-point example satisfies every requirement, with Euclidean distance. -/
theorem four_point_example :
    Configuration
      ({latticePoint 0 0, latticePoint 8 0, latticePoint 4 3, latticePoint 4 (-3)} : Set Plane) 4 := by
  rw [← Four.latticeSet_eq]
  exact Four.configuration

theorem exists_configuration_le_four {n : ℕ} (hn : n ≤ 4) :
    ∃ S : Set Plane, Configuration S n :=
  exists_configuration_mono ⟨_, Four.configuration⟩ hn

end Support

