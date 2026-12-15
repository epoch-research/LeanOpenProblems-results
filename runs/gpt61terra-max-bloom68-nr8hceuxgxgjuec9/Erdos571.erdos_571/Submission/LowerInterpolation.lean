import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic

/-!
# Bounded-degree interpolation at arbitrary distinct multivariate points

This file proves the elementary interpolation lemma used for random-polynomial
edge independence and the generic-coefficient rank calculation.  It is valid
over every field, without a lower bound on the field size.
-/

open Finset MvPolynomial
open scoped BigOperators

namespace E571LowerInterpolation

variable {σ F : Type*} [Field F]

open Classical in
/-- For any finite set of points and one designated point, there is a
Kronecker-delta polynomial of total degree at most `card s - 1`. -/
theorem exists_delta (s : Finset (σ → F)) (x : σ → F) (hx : x ∈ s) :
    ∃ P : MvPolynomial σ F, P.totalDegree ≤ s.card - 1 ∧
      ∀ y ∈ s, eval y P = if y = x then 1 else 0 := by
  classical
  let coord : ∀ y : σ → F, y ≠ x → σ :=
    fun y h => Classical.choose (Function.ne_iff.mp h)
  have hcoord (y : σ → F) (h : y ≠ x) : y (coord y h) ≠ x (coord y h) :=
    Classical.choose_spec (Function.ne_iff.mp h)
  let Q : (σ → F) → MvPolynomial σ F := fun y =>
    if h : y = x then 1 else
      C ((x (coord y h) - y (coord y h))⁻¹) *
        (X (coord y h) - C (y (coord y h)))
  have hdeg (y : σ → F) : (Q y).totalDegree ≤ 1 := by
    by_cases h : y = x
    · simp [Q, h]
    · simp only [Q, h, ↓reduceDIte]
      calc
        _ ≤ (C ((x (coord y h) - y (coord y h))⁻¹) : MvPolynomial σ F).totalDegree +
            (X (coord y h) - C (y (coord y h)) : MvPolynomial σ F).totalDegree :=
          totalDegree_mul _ _
        _ ≤ 0 + (X (coord y h) : MvPolynomial σ F).totalDegree := by
          rw [totalDegree_C]
          exact Nat.add_le_add_left (totalDegree_sub_C_le _ _) 0
        _ = 1 := by simp
  have hone (y : σ → F) (hy : y ≠ x) : eval x (Q y) = 1 := by
    have hn : x (coord y hy) - y (coord y hy) ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (hcoord y hy))
    simp only [Q, hy, ↓reduceDIte, eval_mul, eval_sub, eval_C, eval_X]
    exact inv_mul_cancel₀ hn
  have hzero (y : σ → F) (hy : y ≠ x) : eval y (Q y) = 0 := by
    simp [Q, hy, eval_mul, eval_sub, eval_C, eval_X]
  let P := (s.erase x).prod Q
  refine ⟨P, ?_, ?_⟩
  · calc
      P.totalDegree ≤ ∑ y ∈ s.erase x, (Q y).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _y ∈ s.erase x, 1 := Finset.sum_le_sum fun y _ => hdeg y
      _ = s.card - 1 := by simp [Finset.card_erase_of_mem hx]
  · intro y hy
    by_cases h : y = x
    · subst y
      simp only
      dsimp only [P]
      rw [eval_prod]
      apply Finset.prod_eq_one
      intro z hz
      exact hone z (Finset.ne_of_mem_erase hz)
    · simp only [if_neg h]
      dsimp only [P]
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, hy⟩)
      exact hzero y h

/-- Arbitrary values on a finite set can be interpolated with the same total
    degree bound.  The bound holds even if the field is small. -/
theorem exists_interpolant (s : Finset (σ → F)) (v : (σ → F) → F) :
    ∃ P : MvPolynomial σ F, P.totalDegree ≤ s.card - 1 ∧
      ∀ y ∈ s, eval y P = v y := by
  classical
  let L : (σ → F) → MvPolynomial σ F := fun x =>
    if hx : x ∈ s then Classical.choose (exists_delta s x hx) else 0
  have hLdeg (x : σ → F) (hx : x ∈ s) : (L x).totalDegree ≤ s.card - 1 := by
    simp only [L, hx, ↓reduceDIte]
    exact (Classical.choose_spec (exists_delta s x hx)).1
  have hLeval (x : σ → F) (hx : x ∈ s) (y : σ → F) (hy : y ∈ s) :
      eval y (L x) = if y = x then 1 else 0 := by
    simp only [L, hx, ↓reduceDIte]
    exact (Classical.choose_spec (exists_delta s x hx)).2 y hy
  let P := s.sum fun x => C (v x) * L x
  refine ⟨P, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro x hx
    calc
      (C (v x) * L x).totalDegree ≤ (C (v x) : MvPolynomial σ F).totalDegree +
        (L x).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + (s.card - 1) := by rw [totalDegree_C]; exact Nat.add_le_add_left (hLdeg x hx) 0
      _ = s.card - 1 := by simp
  · intro y hy
    dsimp only [P]
    rw [eval_sum]
    rw [Finset.sum_eq_single y]
    · simp [eval_mul, eval_C, hLeval y hy y hy]
    · intro x hx hxy
      have hyx : y ≠ x := Ne.symm hxy
      simp [eval_mul, eval_C, hLeval x hx y hy, hyx]
    · intro hn
      exact (hn hy).elim

/-- The evaluation map from degree-at-most-`d` polynomials onto values on
    `s` is surjective once `d ≥ |s|-1`. -/
theorem eval_surjective (s : Finset (σ → F)) (d : ℕ) (hd : s.card ≤ d + 1) :
    Function.Surjective (fun P : {P : MvPolynomial σ F // P.totalDegree ≤ d} =>
      fun y : ↥s => eval y.val P.val) := by
  classical
  intro v
  let v' : (σ → F) → F := fun y => if hy : y ∈ s then v ⟨y, hy⟩ else 0
  obtain ⟨P, hdeg, heval⟩ := exists_interpolant s v'
  have hbound : s.card - 1 ≤ d := by omega
  refine ⟨⟨P, hdeg.trans hbound⟩, ?_⟩
  funext y
  simpa [v', y.property] using heval y.val y.property

/-- The coefficient space of multivariate polynomials of degree at most `d`. -/
noncomputable abbrev boundedPolynomials (d : ℕ) : Submodule F (MvPolynomial σ F) :=
  restrictTotalDegree σ F d

/-- Simultaneous evaluation as a linear map on the bounded coefficient space. -/
noncomputable def evalLinear (s : Finset (σ → F)) (d : ℕ) :
    boundedPolynomials (σ := σ) (F := F) d →ₗ[F] (↥s → F) where
  toFun p y := eval y.val p.val
  map_add' := by
    intro p q
    funext y
    exact eval_add
  map_smul' := by
    intro c p
    funext y
    exact smul_eval _ _ _

/-- The actual evaluation linear map has full rank under the interpolation
    degree hypothesis; no restriction on the field size is used. -/
theorem evalLinear_surjective (s : Finset (σ → F)) (d : ℕ) (hd : s.card ≤ d + 1) :
    Function.Surjective (evalLinear s d) := by
  intro f
  obtain ⟨⟨p, hp⟩, he⟩ := eval_surjective s d hd f
  exact ⟨⟨p, (mem_restrictTotalDegree σ d p).2 hp⟩, he⟩

/-- Rank-nullity form used in the generic-coefficient argument. -/
theorem evalLinear_ker_rank (s : Finset (σ → F)) (d : ℕ) (hd : s.card ≤ d + 1)
    [Finite σ] :
    Module.finrank F (evalLinear s d).ker + s.card =
      Module.finrank F (boundedPolynomials (σ := σ) (F := F) d) := by
  have h := (evalLinear s d).finrank_range_add_finrank_ker
  have hr : (evalLinear s d).range = ⊤ :=
    LinearMap.range_eq_top.mpr (evalLinear_surjective s d hd)
  rw [hr] at h
  simpa [finrank_top, Module.finrank_pi, add_comm] using h

/-- Evaluate a family of independently chosen polynomials at the same points. -/
noncomputable def evalFamily (J : Type*) (s : Finset (σ → F)) (d : ℕ) :
    (J → boundedPolynomials (σ := σ) (F := F) d) →ₗ[F] (J → ↥s → F) where
  toFun p j := evalLinear s d (p j)
  map_add' := by
    intro p q
    funext j y
    simp [evalLinear]
  map_smul' := by
    intro c p
    funext j y
    simp [evalLinear]

/-- All `|J|·|s|` simultaneous evaluation constraints are independent. -/
theorem evalFamily_surjective (J : Type*) (s : Finset (σ → F)) (d : ℕ)
    (hd : s.card ≤ d + 1) : Function.Surjective (evalFamily J s d) := by
  classical
  intro target
  choose p hp using fun j => evalLinear_surjective s d hd (target j)
  refine ⟨p, ?_⟩
  funext j
  exact hp j

/-- Exact rank-nullity for `|J|` independent polynomial equations. -/
theorem evalFamily_ker_rank (J : Type*) [Fintype J] [Finite σ]
    (s : Finset (σ → F)) (d : ℕ) (hd : s.card ≤ d + 1) :
    Module.finrank F (evalFamily J s d).ker + Fintype.card J * s.card =
      Fintype.card J * Module.finrank F (boundedPolynomials (σ := σ) (F := F) d) := by
  have h := (evalFamily J s d).finrank_range_add_finrank_ker
  have hr : (evalFamily J s d).range = ⊤ :=
    LinearMap.range_eq_top.mpr (evalFamily_surjective J s d hd)
  rw [hr] at h
  simpa [finrank_top, Module.finrank_pi_fintype, Module.finrank_pi, add_comm] using h

/-- Exact counting form: a uniformly chosen polynomial family vanishes at all
    `|s|` points with probability `|F|^(-|J|*|s|)`. -/
theorem evalFamily_zero_card [Finite F] [Finite σ] (J : Type*) [Fintype J]
    (s : Finset (σ → F)) (d : ℕ) (hd : s.card ≤ d + 1) :
    Nat.card (evalFamily J s d).ker * (Nat.card F) ^ (Fintype.card J * s.card) =
      Nat.card (J → boundedPolynomials (σ := σ) (F := F) d) := by
  classical
  let P := boundedPolynomials (σ := σ) (F := F) d
  let : Finite P := Cardinal.mk_lt_aleph0_iff.mp
    (cardinal_lt_aleph0_of_finiteDimensional F P)
  let : Fintype F := Fintype.ofFinite F
  let : Fintype P := Fintype.ofFinite P
  let : Fintype (J → P) := inferInstance
  let : Fintype (evalFamily J s d).ker := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  rw [Module.card_eq_pow_finrank (K := F) (V := (evalFamily J s d).ker),
    Module.card_eq_pow_finrank (K := F) (V := (J → P)), ← pow_add]
  congr 1
  have h := evalFamily_ker_rank J s d hd
  simpa [P, Module.finrank_pi_fintype] using h

/-- Explicit Nullstellensatz-style certificate for the two-rooted-copies
    witness when T is one edge with one endpoint rooted. -/
theorem singleEdge_certificate {A : Type*} [CommRing A]
    (c₀ c₁ c₂ w y₁ y₂ l : A) :
    c₂ = l * ((c₀ + c₁ * w + c₂ * y₁) - (c₀ + c₁ * w + c₂ * y₂)) -
      c₂ * (l * (y₁ - y₂) - 1) := by
  ring

#print axioms exists_delta
#print axioms exists_interpolant
#print axioms eval_surjective
#print axioms evalLinear_surjective
#print axioms evalLinear_ker_rank
#print axioms evalFamily_surjective
#print axioms evalFamily_ker_rank
#print axioms evalFamily_zero_card
#print axioms singleEdge_certificate

end E571LowerInterpolation
