/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import FormalConjecturesUtil

/-!
# Rank of a square-class independent multiquadratic extension

Adapted from Tau Ceti's IntermediateField/Quadratic, Multiquadratic/SquareClass/Basic,
and Multiquadratic/Degree; only the lemmas needed for `finrank_adjoin_range` are included.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open IntermediateField

namespace TauCeti.IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]


/-- If `x² ∈ F`, then `x` is integral over `F` (it is a root of `X² - x²`). -/
private theorem isIntegral_of_sq_mem {F : IntermediateField K L} {x : L} (hx2 : x ^ 2 ∈ F) :
    IsIntegral F x := by
  have hx2_int : IsIntegral F (x ^ 2) := by
    simpa using isIntegral_algebraMap (R := F) (A := L) (x := (⟨x ^ 2, hx2⟩ : F))
  exact IsIntegral.of_pow (by norm_num : 0 < 2) hx2_int

/-- If `x² ∈ F`, then the minimal polynomial of `x` over `F` has degree at most `2`, since it
divides the nonzero polynomial `X² - x²`. -/
private theorem minpoly_natDegree_le_two_of_sq_mem {F : IntermediateField K L} {x : L}
    (hx2 : x ^ 2 ∈ F) : (minpoly F x).natDegree ≤ 2 := by
  have hpoly_ne : ((Polynomial.X : Polynomial F) ^ 2 - Polynomial.C ⟨x ^ 2, hx2⟩) ≠ 0 := by
    intro hzero; have hdeg := congrArg Polynomial.natDegree hzero; norm_num at hdeg
  have hdeg := minpoly.degree_le_of_ne_zero F x hpoly_ne (by simp)
  rw [Polynomial.degree_X_pow_sub_C (n := 2) (by norm_num)] at hdeg
  exact Polynomial.natDegree_le_iff_degree_le.mpr hdeg

/-- If `x² ∈ F`, every element of `F ⊔ K⟮x⟯` has the form `a + b * x` with
`a, b ∈ F`. -/
theorem exists_add_mul_of_mem_sup_adjoin_sq {F : IntermediateField K L} {x : L}
    (hx2 : x ^ 2 ∈ F) {y : L}
    (hy : y ∈ F ⊔ IntermediateField.adjoin K {x}) :
    ∃ a b : L, a ∈ F ∧ b ∈ F ∧ y = a + b * x := by
  -- Since `x² ∈ F`, the element `x` is integral over `F` and the minimal polynomial of `x`
  -- over `F` divides `X² - x²`, so `F⟮x⟯` carries a power basis `1, x` of dimension `≤ 2`.
  have hx_int : IsIntegral F x := isIntegral_of_sq_mem hx2
  -- View `y` as an element of `F⟮x⟯` and write it on the power basis: `y = c₁ * x + c₀`
  -- with `c₀ c₁ ∈ F`, the coefficients of a polynomial of degree `< dim ≤ 2`.
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup K F ({x} : Set L),
    mem_restrictScalars] at hy
  set pb := IntermediateField.adjoin.powerBasis hx_int with hpb
  obtain ⟨f, hfdeg, hf⟩ := pb.exists_eq_aeval ⟨y, hy⟩
  have hdim : pb.dim ≤ 2 := by
    rw [hpb, IntermediateField.adjoin.powerBasis_dim]
    exact minpoly_natDegree_le_two_of_sq_mem hx2
  have hfle : f.natDegree ≤ 1 := by
    have := hfdeg.trans_le hdim
    omega
  rw [hpb, Polynomial.eq_X_add_C_of_natDegree_le_one hfle,
    IntermediateField.adjoin.powerBasis_gen] at hf
  refine ⟨algebraMap F L (f.coeff 0), algebraMap F L (f.coeff 1),
    (f.coeff 0).2, (f.coeff 1).2, ?_⟩
  have hfeq := congrArg (Subtype.val (p := (· ∈ adjoin F {x}))) hf
  rw [AdjoinSimple.coe_aeval_gen_apply] at hfeq
  simp only [Polynomial.aeval_add, Polynomial.aeval_mul, Polynomial.aeval_C,
    Polynomial.aeval_X] at hfeq
  linear_combination hfeq


omit K [Field K] [Algebra K L] in
/-- **Vanishing cross term in a quadratic step.** If `x² ∈ F` but `x ∉ F`, then a square
`(a + b * x) ^ 2` of a normal-form element that lands back in `F` has no cross term: `a * b = 0`.
This is where characteristic not two enters, through `2 ≠ 0` in `L`. It holds for an arbitrary
subfield `F` of `L`; no ambient base field or algebra tower is needed. -/
theorem mul_eq_zero_of_add_mul_sq_mem {S : Type*} [SetLike S L] [SubfieldClass S L] {F : S} {x : L}
    (hx2 : x ^ 2 ∈ F) (hxF : x ∉ F) [NeZero (2 : L)] {a b : L}
    (ha : a ∈ F) (hb : b ∈ F) (hab_mem : (a + b * x) ^ 2 ∈ F) :
    a * b = 0 := by
  by_contra hab
  refine hxF ?_
  -- Expanding `(a + b * x) ^ 2` and using `x² ∈ F`, the cross term `2 * a * b * x` lies in `F`.
  have hcross_mem : 2 * a * b * x ∈ F := by
    have hEq : 2 * a * b * x = (a + b * x) ^ 2 - a ^ 2 - b ^ 2 * x ^ 2 := by ring
    rw [hEq]
    exact sub_mem (sub_mem hab_mem (pow_mem ha 2)) (mul_mem (pow_mem hb 2) hx2)
  -- The coefficient `2 * a * b` lies in `F` and is nonzero, so `x` is recovered by dividing it out.
  have hcoef_mem : 2 * a * b ∈ F := mul_mem (mul_mem (natCast_mem (s := F) 2) ha) hb
  have hcoef_ne : 2 * a * b ≠ 0 := by
    have h2ab : (2 : L) * (a * b) ≠ 0 := mul_ne_zero (NeZero.ne (2 : L)) hab
    simpa [mul_assoc] using h2ab
  have hxeq : (2 * a * b)⁻¹ * (2 * a * b * x) = x := by
    rw [← mul_assoc, inv_mul_cancel₀ hcoef_ne, one_mul]
  rw [← hxeq]
  exact mul_mem (inv_mem hcoef_mem) hcross_mem

/-- If `x² ∈ F` but `x ∉ F`, then the simple extension `F⟮x⟯` has finrank two over `F`. -/
theorem finrank_adjoin_simple_eq_two_of_sq_mem_notMem (F : IntermediateField K L) {x : L}
    (hx2 : x ^ 2 ∈ F) (hxF : x ∉ F) :
    Module.finrank F (IntermediateField.adjoin F {x}) = 2 := by
  have hx_int : IsIntegral F x := isIntegral_of_sq_mem hx2
  have hfin := IntermediateField.adjoin.finrank hx_int
  have hle : (minpoly F x).natDegree ≤ 2 := minpoly_natDegree_le_two_of_sq_mem hx2
  have hpos : 0 < (minpoly F x).natDegree := minpoly.natDegree_pos hx_int
  have hne1 : (minpoly F x).natDegree ≠ 1 := by
    intro hdeg1
    have hfin1 : Module.finrank F (IntermediateField.adjoin F {x}) = 1 := by
      simpa [hfin] using hdeg1
    have hxbot : x ∈ (⊥ : IntermediateField F L) :=
      (IntermediateField.finrank_adjoin_simple_eq_one_iff).mp hfin1
    rw [IntermediateField.mem_bot] at hxbot
    obtain ⟨y, hy⟩ := hxbot
    exact hxF (hy ▸ y.2)
  omega

-- `restrictScalars` keeps the same carrier and inherited `K`-module structure, so a `K`-finrank is
-- unchanged by it. Mathlib's `Submodule.restrictScalarsEquiv` proves the analogue for submodules,
-- but only as an `F`-linear equivalence, and restricting it to `K` needs `IsScalarTower`/
-- `CompatibleSMul` instances that the tower `K → F → F⟮x⟯` does not provide for
-- `Submodule.restrictScalars K`; so we name the definitional equality here instead.
private theorem finrank_restrictScalars_eq (F : IntermediateField K L)
    (E : IntermediateField F L) :
    Module.finrank K (E.restrictScalars K) = Module.finrank K E := rfl

/-- If `x² ∈ F` but `x ∉ F`, then adjoining `x` doubles the degree:
`[F ⊔ K⟮x⟯ : K] = 2 · [F : K]`. -/
theorem finrank_sup_adjoin_simple_eq_mul_two (F : IntermediateField K L) {x : L}
    (hx2 : x ^ 2 ∈ F) (hxF : x ∉ F) :
    Module.finrank K ((F ⊔ IntermediateField.adjoin K {x}) : IntermediateField K L)
      = Module.finrank K F * 2 := by
  have hL : (IntermediateField.adjoin F {x}).restrictScalars K
      = F ⊔ IntermediateField.adjoin K {x} :=
    IntermediateField.restrictScalars_adjoin_eq_sup K F ({x} : Set L)
  have hfinL : Module.finrank F (IntermediateField.adjoin F {x}) = 2 :=
    finrank_adjoin_simple_eq_two_of_sq_mem_notMem F hx2 hxF
  calc Module.finrank K ((F ⊔ IntermediateField.adjoin K {x}) : IntermediateField K L)
      = Module.finrank K ((IntermediateField.adjoin F {x}).restrictScalars K) := by rw [hL]
    _ = Module.finrank K (IntermediateField.adjoin F {x}) := by
        rw [finrank_restrictScalars_eq]
    _ = Module.finrank K F * Module.finrank F (IntermediateField.adjoin F {x}) := by
        rw [Module.finrank_mul_finrank]
    _ = Module.finrank K F * 2 := by rw [hfinL]



end TauCeti.IntermediateField

open IntermediateField

namespace TauCeti.Multiquadratic

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Iterated multiquadratic tower `K(root₀, …, rootₙ₋₁) ⊆ L`. -/
noncomputable def sqrtTower (root : ℕ → L) (n : ℕ) : IntermediateField K L :=
  IntermediateField.adjoin K (root '' Set.Iio n)


/-- The zeroth multiquadratic tower is the base field. -/
@[simp]
theorem sqrtTower_zero (root : ℕ → L) : sqrtTower (K := K) root 0 = ⊥ := by
  simp [sqrtTower]

/-- Adjoining the next square root gives the successor stage of `sqrtTower`. -/
@[simp]
theorem sqrtTower_succ (root : ℕ → L) (n : ℕ) :
    sqrtTower (K := K) root (n + 1)
      = (sqrtTower (K := K) root n) ⊔ IntermediateField.adjoin K {root n} := by
  rw [sqrtTower, sqrtTower, ← IntermediateField.adjoin_union]
  congr 1
  have hIio : Set.Iio (n + 1) = Set.Iio n ∪ {n} := by
    ext k
    simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]
    omega
  rw [hIio, Set.image_union, Set.image_singleton]


/-- The first `n` roots may equivalently be indexed by `Fin n`. -/
theorem sqrtTower_eq_adjoin_fin_range (root : ℕ → L) (n : ℕ) :
    sqrtTower (K := K) root n =
      IntermediateField.adjoin K (Set.range fun j : Fin n => root j) := by
  rw [sqrtTower]
  congr 1
  · ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, j.isLt, rfl⟩


/-- The square of a listed root lies in `sqrtTower root n` as soon as its radicand is in the
base field. -/
theorem sqrtTower_sq_mem (root : ℕ → L) (d : ℕ → K)
    (hroot : ∀ j, root j ^ 2 = algebraMap K L (d j)) {j n : ℕ} :
    root j ^ 2 ∈ sqrtTower (K := K) root n := by
  rw [hroot j]
  exact (sqrtTower (K := K) root n).algebraMap_mem (d j)

private theorem sqrtTower_sup_adjoin_eq_of_mem (root : ℕ → L) {n : ℕ}
    (hroot : root n ∈ sqrtTower (K := K) root n) :
    sqrtTower (K := K) root n ⊔ IntermediateField.adjoin K {root n}
      = sqrtTower (K := K) root n := by
  rw [sup_eq_left]
  exact IntermediateField.adjoin_le_iff.mpr (by simpa using hroot)

/-- Square-class reconstruction across one tower level: from `r * dₙ = s² * ∏_T dⱼ` with
`dₙ ≠ 0` and `n ∉ T`, the radicand `r` equals `(s / dₙ)²` times the product over `insert n T`. -/
private theorem eq_sq_mul_prod_insert_of_mul_radicand {d : ℕ → K} {n : ℕ} {r s : K}
    {T : Finset ℕ} (hnT : n ∉ T) (hdn : d n ≠ 0) (hmul : r * d n = s ^ 2 * ∏ j ∈ T, d j) :
    r = (s / d n) ^ 2 * ∏ j ∈ insert n T, d j := by
  rw [Finset.prod_insert hnT]
  -- `r = (r * dₙ) / dₙ = (s² * ∏_T) / dₙ = (s / dₙ)² * (dₙ * ∏_T)`.
  calc
    r = r * d n / d n := by field_simp
    _ = s ^ 2 * (∏ j ∈ T, d j) / d n := by rw [hmul]
    _ = (s / d n) ^ 2 * (d n * ∏ j ∈ T, d j) := by field_simp

/-- If the chosen square root of `d n` lies outside the `n`-th tower, then `d n ≠ 0`: a zero
radicand has `root n = 0`, which lies in every tower. -/
private theorem radicand_ne_zero_of_root_notMem (d : ℕ → K) (root : ℕ → L) {n : ℕ}
    (hroot : root n ^ 2 = algebraMap K L (d n))
    (hnext : root n ∉ sqrtTower (K := K) root n) : d n ≠ 0 := by
  intro hdn
  apply hnext
  have hroot_zero : root n = 0 := by
    apply eq_zero_of_pow_eq_zero
    rw [hroot, hdn, map_zero]
  rw [hroot_zero]
  exact zero_mem _

/-- Descent step of `squareClass_of_sq_mem` in the branch where `y = b · rootₙ` with `b` in the
`n`-th tower — the `a = 0` case left by the vanishing cross term. Then `y · rootₙ` lies in the
`n`-th tower and squares to `r · dₙ`, so the level-`n` descent hypothesis produces a
representation of `r` over `Set.Iio (n + 1)` with `n` adjoined to the subset. -/
private theorem exists_sq_mul_prod_of_eq_mul_root (d : ℕ → K) (root : ℕ → L)
    {n : ℕ} {r : K} {y b : L} (hroot : root n ^ 2 = algebraMap K L (d n)) (hdn0 : d n ≠ 0)
    (hb : b ∈ sqrtTower (K := K) root n) (heq : y = b * root n)
    (hy : y ^ 2 = algebraMap K L r)
    (ih : ∀ r : K, ∀ y : L, y ^ 2 = algebraMap K L r → y ∈ sqrtTower (K := K) root n →
      ∃ (T : Finset ℕ) (s : K), ↑T ⊆ Set.Iio n ∧ r = s ^ 2 * ∏ j ∈ T, d j) :
    ∃ (T : Finset ℕ) (s : K), ↑T ⊆ Set.Iio (n + 1) ∧ r = s ^ 2 * ∏ j ∈ T, d j := by
  have hy_mul_mem : y * root n ∈ sqrtTower (K := K) root n := by
    have hy_mul_eq : y * root n = b * algebraMap K L (d n) := by
      calc y * root n = b * root n ^ 2 := by rw [heq]; ring
        _ = b * algebraMap K L (d n) := by rw [hroot]
    rw [hy_mul_eq]
    exact mul_mem hb ((sqrtTower (K := K) root n).algebraMap_mem (d n))
  have hy_mul_sq : (y * root n) ^ 2 = algebraMap K L (r * d n) := by
    rw [map_mul, ← hy, ← hroot]
    ring
  obtain ⟨T, s, hT, hmul⟩ := ih (r * d n) (y * root n) hy_mul_sq hy_mul_mem
  have hnT : n ∉ T := fun hn => Nat.lt_irrefl n (hT hn)
  refine ⟨insert n T, s / d n, ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_insert] at hj
    rw [Set.mem_Iio]
    rcases hj with rfl | hj
    · omega
    · exact Nat.lt_trans (hT hj) n.lt_succ_self
  · exact eq_sq_mul_prod_insert_of_mul_radicand hnT hdn0 hmul

/-- **Square-class descent.** In characteristic not two, if `y² = r` over `K` and
`y ∈ K(root₀, …, rootₙ₋₁)`, where `root j` is a chosen square root of `d j`, then `r` is a
square times a subset product of the `d j` with `j < n`. -/
theorem squareClass_of_sq_mem (d : ℕ → K) (root : ℕ → L)
    (hroot : ∀ j, root j ^ 2 = algebraMap K L (d j)) [NeZero (2 : K)] :
    ∀ n, ∀ r : K, ∀ y : L, y ^ 2 = algebraMap K L r → y ∈ sqrtTower (K := K) root n →
      ∃ (T : Finset ℕ) (s : K), ↑T ⊆ Set.Iio n ∧
        r = s ^ 2 * ∏ j ∈ T, d j := by
  classical
  have : NeZero (2 : L) :=
    NeZero.nat_of_injective (n := 2) (f := algebraMap K L) (algebraMap K L).injective
  intro n
  induction n with
  | zero =>
      intro r y hy hmem
      rw [sqrtTower_zero, IntermediateField.mem_bot] at hmem
      obtain ⟨s, rfl⟩ := hmem
      have h2 : s ^ 2 = r := (algebraMap K L).injective (by simpa using hy)
      exact ⟨∅, s, by simp, by rw [Finset.prod_empty, mul_one, h2]⟩
  | succ n ih =>
      intro r y hy hmem
      rw [sqrtTower_succ] at hmem
      by_cases hnext : root n ∈ sqrtTower (K := K) root n
      · rw [sqrtTower_sup_adjoin_eq_of_mem root hnext] at hmem
        obtain ⟨T, s, hT, heq⟩ := ih r y hy hmem
        exact ⟨T, s, hT.trans (Set.Iio_subset_Iio n.le_succ), heq⟩
      · have hx2 : root n ^ 2 ∈ sqrtTower (K := K) root n := by
          rw [hroot n]
          exact (sqrtTower (K := K) root n).algebraMap_mem (d n)
        obtain ⟨a, b, ha, hb, heq⟩ :=
          TauCeti.IntermediateField.exists_add_mul_of_mem_sup_adjoin_sq hx2 hmem
        -- `(a + b·root n)² = y² = algebraMap K L r ∈ sqrtTower`, while `root n ∉ sqrtTower`; hence
        -- the cross-term coefficient vanishes (`Quadratic.mul_eq_zero_of_add_mul_sq_mem`).
        have hab_mem : (a + b * root n) ^ 2 ∈ sqrtTower (K := K) root n := by
          rw [← heq, hy]
          exact (sqrtTower (K := K) root n).algebraMap_mem r
        have hab : a * b = 0 :=
          TauCeti.IntermediateField.mul_eq_zero_of_add_mul_sq_mem hx2 hnext ha hb hab_mem
        rcases mul_eq_zero.mp hab with ha0 | hb0
        · exact exists_sq_mul_prod_of_eq_mul_root d root (hroot n)
            (radicand_ne_zero_of_root_notMem d root (hroot n) hnext) hb
            (by rw [heq, ha0, zero_add]) hy ih
        · have hy_mem : y ∈ sqrtTower (K := K) root n := by
            rw [heq, hb0, zero_mul, add_zero]
            exact ha
          obtain ⟨T, s, hT, hres⟩ := ih r y hy hy_mem
          exact ⟨T, s, hT.trans (Set.Iio_subset_Iio n.le_succ), hres⟩



end TauCeti.Multiquadratic

open TauCeti.IntermediateField

namespace TauCeti.Multiquadratic

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Degree of a multiquadratic tower.** If no nonempty subset product of the radicands `d j`
(`j < n`) is a square in `K`, then `[K(root₀, …, rootₙ₋₁) : K] = 2ⁿ`. -/
theorem finrank_sqrtTower {d : ℕ → K} {root : ℕ → L}
    (hroot : ∀ j, root j ^ 2 = algebraMap K L (d j)) [NeZero (2 : K)] :
    ∀ n, (∀ S : Finset ℕ, S.Nonempty → ↑S ⊆ Set.Iio n → ¬ IsSquare (∏ j ∈ S, d j)) →
      Module.finrank K (sqrtTower (K := K) root n) = 2 ^ n := by
  intro n
  induction n with
  | zero => intro _; rw [sqrtTower_zero, pow_zero]; exact IntermediateField.finrank_bot
  | succ n ih =>
      intro hindep
      rw [sqrtTower_succ]
      have hx2 : root n ^ 2 ∈ sqrtTower root n := sqrtTower_sq_mem root d hroot
      have hxK : root n ∉ sqrtTower (K := K) root n := by
        intro hmem
        obtain ⟨T, s, hT, heq⟩ :=
          squareClass_of_sq_mem d root hroot n (d n) (root n) (hroot n) hmem
        have hnT : n ∉ T := fun h =>
          absurd (Set.mem_Iio.mp (hT (Finset.mem_coe.mpr h))) (lt_irrefl n)
        refine hindep (insert n T) (Finset.insert_nonempty n T) ?_ ?_
        · intro k hk
          rw [Finset.coe_insert, Set.mem_insert_iff] at hk
          rcases hk with rfl | hk
          · exact Set.mem_Iio.mpr (Nat.lt_succ_self _)
          · exact Set.Iio_subset_Iio (Nat.le_succ n) (hT hk)
        · rw [Finset.prod_insert hnT, heq]
          exact ⟨s * ∏ j ∈ T, d j, by ring⟩
      rw [finrank_sup_adjoin_simple_eq_mul_two _ hx2 hxK,
        ih (fun S hS hsub => hindep S hS (hsub.trans (Set.Iio_subset_Iio (Nat.le_succ n)))),
        pow_succ]

/-- **Degree of a multiquadratic field over a finite index.** If no nonempty subset product of
the radicands `d i` is a square in `K`, then `[K(rootᵢ : i) : K] = 2^|ι|`. -/
theorem finrank_adjoin_range {ι : Type*} [Finite ι] {d : ι → K} {root : ι → L}
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i)) [NeZero (2 : K)]
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i)) :
    Module.finrank K (IntermediateField.adjoin K (Set.range root)) = 2 ^ Nat.card ι := by
  classical
  let := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  -- Pad the data to `ℕ`, with `1` (a harmless square) beyond the index range.
  let toι : ∀ {j : ℕ}, j < Fintype.card ι → ι := fun {j} h => e.symm ⟨j, h⟩
  let dN : ℕ → K := fun j => if h : j < Fintype.card ι then d (toι h) else 1
  let rootN : ℕ → L := fun j => if h : j < Fintype.card ι then root (toι h) else 1
  have hrootN : ∀ j, rootN j ^ 2 = algebraMap K L (dN j) := by
    intro j
    by_cases h : j < Fintype.card ι <;> simp [rootN, dN, h, hroot]
  -- The tower of the first `|ι|` padded roots is the field generated by all the `root i`.
  have hfield : sqrtTower (K := K) rootN (Fintype.card ι)
      = IntermediateField.adjoin K (Set.range root) := by
    rw [sqrtTower_eq_adjoin_fin_range]
    congr 1
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, by simp [rootN, toι, i.2]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e i, by simp [rootN, toι, (e i).2]⟩
  rw [← hfield]
  rw [Nat.card_eq_fintype_card]
  refine finrank_sqrtTower hrootN (Fintype.card ι) (fun S hSne hSsub => ?_)
  -- Reindex the subset product over `ℕ` to one over `ι`, then apply `hindep`.
  have hmem : ∀ j ∈ S, j < Fintype.card ι := fun j hj => Set.mem_Iio.mp (hSsub hj)
  set S' : Finset ι := S.attach.image (fun j => toι (hmem j.1 j.2)) with hS'
  have hS'ne : S'.Nonempty := by
    obtain ⟨j, hj⟩ := hSne
    exact ⟨toι (hmem j hj), Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hprod : ∏ j ∈ S, dN j = ∏ i ∈ S', d i := by
    rw [hS', Finset.prod_image]
    · rw [← Finset.prod_attach S (fun j => dN j)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [dN, hmem j.1 j.2]
    · rintro ⟨a, ha⟩ _ ⟨b, hb⟩ _ hab
      simpa [toι, e.symm.injective.eq_iff, Fin.mk.injEq] using hab
  rw [hprod]
  exact hindep S' hS'ne



end TauCeti.Multiquadratic
/-
# Integer-coordinate multiplication in a multiquadratic order

The basis monomial indexed by `S` is `∏ i ∈ S, r i` for chosen roots
`(r i)^2 = c i`.  Multiplication adds the index sets by symmetric
difference and contributes one radicand for each intersecting index.
-/

namespace Erdos66Research.RootOrder

open scoped symmDiff

variable {ι : Type*} [DecidableEq ι]

section Monomials

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
  (f : R →+* S) (c : ι → R) (r : ι → S) (hr : ∀ i, r i ^ 2 = f (c i))

include hr in
/-- Multiplication rule for the basis monomials, valid under any scalar map. -/
theorem prod_mul_prod (I J : Finset ι) :
    (∏ i ∈ I, r i) * (∏ i ∈ J, r i) = (f (∏ i ∈ I ∩ J, c i)) * ∏ i ∈ I ∆ J, r i := by
  rw [← I.prod_inter_mul_prod_sdiff J r, ← J.prod_inter_mul_prod_sdiff I r,
    Finset.inter_comm J I, symmDiff, Finset.sup_eq_union, Finset.prod_union disjoint_sdiff_sdiff,
    map_prod]
  simp_rw [← hr, Finset.prod_pow]
  ring

end Monomials

section Independence

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι]

/-- Products of chosen square roots of a square-class independent family are linearly independent. -/
theorem linearIndependent_prod_root [NeZero (2 : K)] (c : ι → K) (r : ι → L)
    (hr : ∀ i, r i ^ 2 = algebraMap K L (c i))
    (hc : ∀ I : Finset ι, I.Nonempty → ¬ IsSquare (∏ i ∈ I, c i)) :
    LinearIndependent K (fun I : Finset ι => ∏ i ∈ I, r i) := by
  let F := IntermediateField.adjoin K (Set.range r)
  have hspan : F.toSubalgebra.toSubmodule =
      Submodule.span K (Set.range fun I : Finset ι => ∏ i ∈ I, r i) := by
    apply le_antisymm
    · have halg : ∀ x ∈ Set.range r, IsAlgebraic K x := by
        rintro x ⟨i, rfl⟩
        apply (IsIntegral.of_pow (by norm_num : 0 < 2) ?_).isAlgebraic
        rw [hr]
        exact isIntegral_algebraMap
      dsimp only [F]
      rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg, Algebra.adjoin_eq_span]
      apply Submodule.span_le.mpr
      intro x hx
      have hnormal : ∃ (a : K) (I : Finset ι), x = algebraMap K L a * ∏ i ∈ I, r i := by
        induction hx using Submonoid.closure_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          exact ⟨1, {i}, by simp⟩
        | one => exact ⟨1, ∅, by simp⟩
        | mul x y _ _ ih1 ih2 =>
          obtain ⟨a, I, rfl⟩ := ih1
          obtain ⟨b, J, rfl⟩ := ih2
          refine ⟨a * b * ∏ i ∈ I ∩ J, c i, I ∆ J, ?_⟩
          calc
            _ = (algebraMap K L a * algebraMap K L b) * ((∏ i ∈ I, r i) * ∏ i ∈ J, r i) := by ring
            _ = _ := by rw [prod_mul_prod _ _ _ hr]; simp [mul_assoc]
      obtain ⟨a, I, rfl⟩ := hnormal
      rw [← Algebra.smul_def]
      let U := Submodule.span K (Set.range fun J : Finset ι => ∏ j ∈ J, r j)
      exact U.smul_mem a (Submodule.subset_span (Set.mem_range_self I))
    · apply Submodule.span_le.mpr
      rintro _ ⟨I, rfl⟩
      exact F.prod_mem fun i _ => IntermediateField.mem_adjoin_of_mem K (Set.mem_range_self i)
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← hspan]
  change Fintype.card (Finset ι) = Module.finrank K F
  rw [TauCeti.Multiquadratic.finrank_adjoin_range (d := c) hr hc]
  simp [Nat.card_eq_fintype_card]

end Independence

section Table

variable [Fintype ι] {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Multiplication by the element with coefficient array `a`, in the root monomial basis. -/
def mulTab (c : ι → R) (a : Finset ι → R) : Matrix (Finset ι) (Finset ι) R :=
  fun I J => a (I ∆ J) * ∏ i ∈ (I ∆ J) ∩ J, c i

/-- Evaluation of a coefficient array in an ambient semiring with chosen square roots. -/
def mulEval (f : R →+* S) (r : ι → S) (a : Finset ι → R) : S :=
  ∑ I : Finset ι, f (a I) * ∏ i ∈ I, r i

/-- Evaluation intertwines matrix multiplication-by-`a` with multiplication by its evaluation. -/
theorem mulEval_mulVec (f : R →+* S) (c : ι → R) (r : ι → S)
    (hr : ∀ i, r i ^ 2 = f (c i)) (a x : Finset ι → R) :
    mulEval f r ((mulTab c a).mulVec x) = mulEval f r a * mulEval f r x := by
  classical
  conv_rhs => rw [mul_comm]
  simp only [mulEval, mulTab, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [Finset.mul_sum]
  let e : Finset ι ≃ Finset ι := (symmDiff_left_involutive J).toPerm _
  rw [← e.sum_comp (fun I : Finset ι => f (x J) * (∏ i ∈ J, r i) * (f (a I) * ∏ i ∈ I, r i))]
  apply Finset.sum_congr rfl
  intro I _
  change _ = f (x J) * (∏ i ∈ J, r i) * (f (a (I ∆ J)) * ∏ i ∈ I ∆ J, r i)
  have h := prod_mul_prod f c r hr (I ∆ J) J
  rw [symmDiff_symmDiff_cancel_right] at h
  calc
    _ = (f (x J) * f (a (I ∆ J))) * (f (∏ i ∈ (I ∆ J) ∩ J, c i) * ∏ i ∈ I, r i) := by ring
    _ = _ := by rw [← h]; ring

/-- The basis vector indexed by `U`. -/
def basisVec (R : Type*) [CommSemiring R] (U : Finset ι) : Finset ι → R :=
  Pi.single U 1

@[simp] theorem mulEval_basisVec (f : R →+* S) (r : ι → S) (U : Finset ι) :
    mulEval f r (basisVec R U) = ∏ i ∈ U, r i := by
  classical
  unfold mulEval
  rw [Finset.sum_eq_single U] <;> simp +contextual [basisVec]

end Table

section Bounds

variable [Fintype ι] (c : ι → ℤ) (a : Finset ι → ℤ) (B : ℤ) (hB : ∀ U, |a U| ≤ B)

include hB

/-- Uniform entry bound for the integer multiplication matrix. -/
theorem abs_mulTab_le (I J : Finset ι) : |mulTab c a I J| ≤ B * ∏ i, (1 + |c i|) := by
  let V := (I ∆ J) ∩ J
  have h1 : (∏ i ∈ V, |c i|) ≤ ∏ i ∈ V, (1 + |c i|) :=
    Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => by omega)
  have h2 : (∏ i ∈ V, (1 + |c i|)) ≤ ∏ i, (1 + |c i|) := by
    apply Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ V)
    · intro i _; positivity
    · intro i _ _; have := abs_nonneg (c i); omega
  rw [mulTab, abs_mul, Finset.abs_prod]
  have h0 := abs_nonneg (a (I ∆ J))
  exact mul_le_mul (hB _) (h1.trans h2) (by positivity) (h0.trans (hB _))

end Bounds

section Domain

variable [Fintype ι]

/-- Under square-class independence, evaluating integer coordinate arrays at
real square roots is injective. -/
theorem mulEval_sqrt_injective (c : ι → ℤ) (hc : ∀ i, 0 ≤ c i)
    (hind : ∀ I : Finset ι, I.Nonempty → ¬ IsSquare (∏ i ∈ I, (c i : ℚ))) :
    Function.Injective (mulEval (Int.castRingHom ℝ) (fun i => Real.sqrt (c i))) := by
  let r (i : ι) : ℝ := Real.sqrt (c i)
  have hr (i) : r i ^ 2 = algebraMap ℚ ℝ (c i : ℚ) := by
    simpa [r] using Real.sq_sqrt (show (0 : ℝ) ≤ c i by exact_mod_cast hc i)
  have hq := linearIndependent_prod_root (fun i => (c i : ℚ)) r hr hind
  have hz : LinearIndependent ℤ (fun I : Finset ι => ∏ i ∈ I, r i) :=
    hq.restrict_scalars (by simpa [zsmul_eq_mul] using (Int.cast_injective (α := ℚ)))
  intro a b h
  apply (linearIndependent_iff_injective_fintypeLinearCombination.mp hz)
  simpa only [mulEval, Fintype.linearCombination_apply, zsmul_eq_mul, Int.coe_castRingHom, r] using h

/-- Every nonzero element of the integer order has nonsingular multiplication
matrix, as follows by evaluating a potential kernel relation in `ℝ`. -/
theorem mulTab_det_ne_zero_int (c : ι → ℤ) (hc : ∀ i, 0 ≤ c i)
    (hind : ∀ I : Finset ι, I.Nonempty → ¬ IsSquare (∏ i ∈ I, (c i : ℚ)))
    (a : Finset ι → ℤ) (ha : a ≠ 0) : (mulTab c a).det ≠ 0 := by
  let r (i : ι) : ℝ := Real.sqrt (c i)
  let f := Int.castRingHom ℝ
  have hr (i) : r i ^ 2 = f (c i) := Real.sq_sqrt (by exact_mod_cast hc i)
  have evinj : Function.Injective (mulEval f r) := mulEval_sqrt_injective c hc hind
  have evzero : mulEval f r 0 = 0 := by simp [mulEval]
  have evne (b : Finset ι → ℤ) (hb : b ≠ 0) : mulEval f r b ≠ 0 :=
    fun h => hb (evinj (h.trans evzero.symm))
  intro h
  obtain ⟨x, hx, hx'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have := mulEval_mulVec f c r hr a x
  rw [hx', evzero] at this
  exact mul_ne_zero (evne _ ha) (evne _ hx) this.symm

end Domain

end Erdos66Research.RootOrder
