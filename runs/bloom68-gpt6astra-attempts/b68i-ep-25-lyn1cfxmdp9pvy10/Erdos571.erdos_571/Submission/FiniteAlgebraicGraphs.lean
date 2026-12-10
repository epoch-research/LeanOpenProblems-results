import Submission.AlgebraicGraph
import Submission.PolynomialParameters
import Mathlib

/-!
# Finite-field sampling of algebraic graphs

All averages in this file are finite sums. One- and two-point interpolation give
the first two edge moments; Schwartz–Zippel is applied over the ambient field,
not over the finite field of coefficients. In particular the polynomial to be
avoided is allowed to have arbitrary ambient-field coefficients.
-/

namespace Erdos571Proof

open MvPolynomial
open scoped BigOperators

section SchwartzZippel

variable {I L K : Type*} [Fintype I] [CommRing K] [IsDomain K]

open Classical in
/-- Schwartz–Zippel for any finite variable type, with denominators cleared.
The finite grid need not be a subfield, or contain the coefficients of `P`. -/
theorem schwartzzippelFiniteFinEquiv (P : MvPolynomial I K) (hP : P ≠ 0)
    (S : Finset K) :
    ((Fintype.piFinset fun _ : I => S).filter (fun x => eval x P = 0)).card * S.card ≤
      P.totalDegree * S.card ^ Fintype.card I := by
  classical
  by_cases hS : S.card = 0
  · simp [hS]
  let e := Fintype.equivFin I
  let Q : MvPolynomial (Fin (Fintype.card I)) K := renameEquiv K e P
  have hQ : Q ≠ 0 := by
    intro h
    apply hP
    exact (renameEquiv K e).injective (h.trans (map_zero _).symm)
  have hcard :
      ((Fintype.piFinset fun _ : I => S).filter (fun x => eval x P = 0)).card =
      ((Fintype.piFinset fun _ : Fin (Fintype.card I) => S).filter
        (fun x => eval x Q = 0)).card := by
    apply Finset.card_bij (fun x _ => x ∘ e.symm)
    · intro x hx
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hx ⊢
      refine ⟨fun i => hx.1 (e.symm i), ?_⟩
      simpa [Q, renameEquiv_apply, eval_rename, Function.comp_def] using hx.2
    · intro x hx y hy h
      funext i
      simpa using congrFun h (e i)
    · intro y hy
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hy
      refine ⟨y ∘ e, ?_, ?_⟩
      · simp only [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => hy.1 (e i), ?_⟩
        simpa only [Q, renameEquiv_apply, eval_rename] using hy.2
      · funext i
        simp
  have h := MvPolynomial.schwartz_zippel_totalDegree hQ S
  rw [← hcard, show Q.totalDegree = P.totalDegree from totalDegree_renameEquiv e P] at h
  have hSpos : (0 : ℚ≥0) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hS
  have hpow : (0 : ℚ≥0) < (S.card : ℚ≥0) ^ Fintype.card I := pow_pos hSpos _
  have h' := (div_le_div_iff₀ hpow hSpos).mp h
  exact_mod_cast h'

/-- Schwartz–Zippel on the image of an arbitrary injective finite sampling map.
No hypothesis puts the polynomial coefficients in that image. -/
theorem schwartzzippelFiniteMap [Fintype L] (φ : L → K) (hφ : Function.Injective φ)
    (P : MvPolynomial I K) (hP : P ≠ 0) :
    Nat.card {c : I → L // eval (φ ∘ c) P = 0} * Fintype.card L ≤
      P.totalDegree * Nat.card (I → L) := by
  classical
  let S := Finset.univ.image φ
  have hS : S.card = Fintype.card L := by
    simpa [S] using Finset.card_image_of_injective Finset.univ hφ
  have hcard :
      ((Finset.univ : Finset (I → L)).filter (fun c => eval (φ ∘ c) P = 0)).card =
      ((Fintype.piFinset fun _ : I => S).filter (fun x => eval x P = 0)).card := by
    apply Finset.card_bij (fun c _ => φ ∘ c)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), hc⟩
      exact Finset.mem_image.mpr ⟨c i, Finset.mem_univ _, rfl⟩
    · intro c hc c' hc' h
      funext i
      exact hφ (congrFun h i)
    · intro x hx
      obtain ⟨hx, hz⟩ := Finset.mem_filter.mp hx
      have hx' : ∀ i, ∃ l, φ l = x i := by
        intro i
        obtain ⟨l, _, hl⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hx i)
        exact ⟨l, hl⟩
      choose c hc using hx'
      have heq : φ ∘ c = x := funext hc
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hz⟩, heq⟩
  have h := schwartzzippelFiniteFinEquiv P hP S
  rw [← hcard, hS] at h
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_fun] using h

end SchwartzZippel

section SmallFibers

variable {L : Type*} [Field L] [Fintype L] {a n d : ℕ}

/-- The zero-point fiber is the entire parameter space. -/
theorem natCard_paramBlockEvaluation_zeroPoint
    (x : Fin 0 → Fin n → L) (y : Fin a × Fin 0 → L) :
    Nat.card {c : PolynomialCoeffIndex a n d → L //
      ∀ i j, eval (x j) (paramPolynomials a n d c i) = y (i, j)} =
      Fintype.card L ^ Fintype.card (PolynomialCoeffIndex a n d) := by
  simpa only [Fintype.card_fin, Nat.mul_zero, Nat.sub_zero, card_polynomialCoeffIndex]
    using natCard_paramBlockEvaluation_fiber_eq_pow x
      (Function.injective_of_subsingleton _) (Nat.zero_le d) y

/-- Prescribing the value of the entire polynomial block at one point costs
exactly a factor `q^a`, even when `d = 0`. -/
theorem natCard_paramBlockEvaluation_onePoint (x : Fin n → L) (y : Fin a → L) :
    Nat.card {c : PolynomialCoeffIndex a n d → L //
      ∀ i, eval x (paramPolynomials a n d c i) = y i} * Fintype.card L ^ a =
      Nat.card (PolynomialCoeffIndex a n d → L) := by
  simpa using natCard_paramBlockEvaluation_fiber_mul_card
    (fun _ : Fin 1 => x) (Function.injective_of_subsingleton _) (by simp)
    (fun ij : Fin a × Fin 1 => y ij.1)

/-- Two distinct points impose independent blocks of value constraints.
Degree one is enough, over every finite field. -/
theorem natCard_paramBlockEvaluation_twoPoint (x x' : Fin n → L)
    (hxx' : x ≠ x') (hd : 1 ≤ d) (y y' : Fin a → L) :
    Nat.card {c : PolynomialCoeffIndex a n d → L //
      (∀ i, eval x (paramPolynomials a n d c i) = y i) ∧
      (∀ i, eval x' (paramPolynomials a n d c i) = y' i)} *
        Fintype.card L ^ (2 * a) = Nat.card (PolynomialCoeffIndex a n d → L) := by
  let z : Bool → Fin n → L := fun t => if t then x' else x
  have hz : Function.Injective z := by
    intro s t h
    cases s <;> cases t <;> simp_all [z]
  have h := natCard_paramBlockEvaluation_fiber_mul_card z hz
    (by simpa using hd) (fun ij : Fin a × Bool => if ij.2 then y' ij.1 else y ij.1)
  simpa [z, Bool.forall_bool, forall_and, Nat.mul_comm] using h

end SmallFibers

section FiniteMoments

variable {Ω E : Type*} [Fintype Ω] [Fintype E]

private theorem sum_finite_indicator (R : Ω → Prop) [DecidablePred R] :
    (∑ c, if R c then (1 : ℝ) else 0) = (Nat.card {c // R c} : ℝ) := by
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The exact second centered moment of a finite family of pairwise independent
indicators, written entirely in terms of counts. -/
theorem finite_indicator_second_moment (R : Ω → E → Prop) (p : ℝ)
    (h₁ : ∀ e, (Nat.card {c // R c e} : ℝ) = Fintype.card Ω * p)
    (h₂ : ∀ e f, e ≠ f →
      (Nat.card {c // R c e ∧ R c f} : ℝ) = Fintype.card Ω * p ^ 2) :
    (∑ c, ((Nat.card {e // R c e} : ℝ) - Fintype.card E * p) ^ 2) =
      Fintype.card Ω * (Fintype.card E * p) * (1 - p) := by
  classical
  let X : Ω → E → ℝ := fun c e => if R c e then 1 else 0
  let N : ℝ := Fintype.card Ω
  let M : ℝ := Fintype.card E
  have hx c : (Nat.card {e // R c e} : ℝ) = ∑ e, X c e :=
    (sum_finite_indicator (R c)).symm
  have hfirst e : (∑ c, X c e) = N * p := by
    exact (sum_finite_indicator (fun c => R c e)).trans (h₁ e)
  have hdiag e : (∑ c, X c e * X c e) = N * p := by
    calc
      _ = ∑ c, X c e := by
        apply Finset.sum_congr rfl
        intro c hc
        by_cases h : R c e <;> simp [X, h]
      _ = _ := hfirst e
  have hcross e f : (∑ c, X c e * X c f) =
      N * p ^ 2 + if e = f then N * (p - p ^ 2) else 0 := by
    by_cases hef : e = f
    · subst f
      rw [hdiag]
      simp only [ite_true]
      ring
    · have hmul c : X c e * X c f = if R c e ∧ R c f then 1 else 0 := by
        by_cases he : R c e <;> by_cases hf : R c f <;> simp [X, he, hf]
      simp_rw [hmul]
      simpa only [hef, if_false, add_zero, N] using
        (sum_finite_indicator (fun c => R c e ∧ R c f)).trans (h₂ e f hef)
  have hmean : (∑ c, ∑ e, X c e) = N * M * p := by
    rw [Finset.sum_comm]
    simp_rw [hfirst]
    simp [M]
    ring
  have hsecond : (∑ c, (∑ e, X c e) ^ 2) =
      N * (M * p) ^ 2 + N * M * (p - p ^ 2) := by
    calc
      _ = ∑ e, ∑ f, ∑ c, X c e * X c f := by
        simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e he
        rw [Finset.sum_comm]
      _ = _ := by
        simp_rw [hcross, Finset.sum_add_distrib]
        simp [M]
        ring
  simp_rw [hx]
  change (∑ c, ((∑ e, X c e) - M * p) ^ 2) = N * (M * p) * (1 - p)
  calc
    _ = (∑ c, (∑ e, X c e) ^ 2) - 2 * (∑ c, ∑ e, X c e) * (M * p) +
        N * (M * p) ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rfl
    _ = _ := by rw [hsecond, hmean]; ring

/-- Finite Chebyshev at half the mean, without probability measures or division.
`X` may be any real-valued function. -/
theorem finite_card_lower_tail_le (X : Ω → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hvar : (∑ c, (X c - μ) ^ 2) ≤ Fintype.card Ω * μ) :
    (Nat.card {c // 2 * X c < μ} : ℝ) * μ ≤ 4 * Fintype.card Ω := by
  classical
  let B := Finset.univ.filter (fun c => 2 * X c < μ)
  have hpoint c (hc : c ∈ B) : μ ^ 2 ≤ 4 * (X c - μ) ^ 2 := by
    have hc' : 2 * X c < μ := (Finset.mem_filter.mp hc).2
    have h₁ : 0 ≤ μ - 2 * X c := by linarith
    have h₂ : 0 ≤ 3 * μ - 2 * X c := by linarith
    nlinarith [mul_nonneg h₁ h₂]
  have hbound : (B.card : ℝ) * μ ^ 2 ≤ 4 * (Fintype.card Ω * μ) := by
    calc
      _ = ∑ _c ∈ B, μ ^ 2 := by simp
      _ ≤ ∑ c ∈ B, 4 * (X c - μ) ^ 2 := Finset.sum_le_sum hpoint
      _ ≤ ∑ c, 4 * (X c - μ) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun c => by positivity)
      _ = 4 * ∑ c, (X c - μ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hvar (by norm_num)
  have hcancel : ((B.card : ℝ) * μ) * μ ≤ (4 * Fintype.card Ω) * μ := by
    nlinarith only [hbound]
  have h := (mul_le_mul_iff_left₀ hμ).mp hcancel
  simpa only [B, Nat.card_eq_fintype_card, Fintype.card_subtype] using h

end FiniteMoments

section EdgeMoments

variable {L : Type*} [Field L] [Fintype L] {a b n d : ℕ}

private theorem paramBlockVanishing_count_real (x : Fin n → L) :
    (Nat.card {c : PolynomialCoeffIndex a n d → L //
      ∀ i, eval x (paramPolynomials a n d c i) = 0} : ℝ) =
      Fintype.card (PolynomialCoeffIndex a n d → L) * ((Fintype.card L : ℝ) ^ a)⁻¹ := by
  classical
  have h := natCard_paramBlockEvaluation_onePoint (d := d) x (0 : Fin a → L)
  have hq : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos (α := L)
  rw [← div_eq_mul_inv]
  apply (eq_div_iff (ne_of_gt (pow_pos hq a))).mpr
  simp only [Nat.card_eq_fintype_card, Pi.zero_apply] at h ⊢
  exact_mod_cast h

private theorem paramBlockVanishing_pair_count_real (x x' : Fin n → L)
    (hxx' : x ≠ x') (hd : 1 ≤ d) :
    (Nat.card {c : PolynomialCoeffIndex a n d → L //
      (∀ i, eval x (paramPolynomials a n d c i) = 0) ∧
      (∀ i, eval x' (paramPolynomials a n d c i) = 0)} : ℝ) =
      Fintype.card (PolynomialCoeffIndex a n d → L) *
        (((Fintype.card L : ℝ) ^ a)⁻¹) ^ 2 := by
  classical
  have h := natCard_paramBlockEvaluation_twoPoint x x' hxx' hd
    (0 : Fin a → L) (0 : Fin a → L)
  have hq : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos (α := L)
  rw [inv_pow, ← pow_mul, Nat.mul_comm a 2, ← div_eq_mul_inv]
  apply (eq_div_iff (ne_of_gt (pow_pos hq (2 * a)))).mpr
  simp only [Nat.card_eq_fintype_card, Pi.zero_apply] at h ⊢
  exact_mod_cast h

private theorem algebraicGraph_mean_factor (hab : a ≤ 2 * b) :
    (Fintype.card ((Fin b → L) × (Fin b → L)) : ℝ) *
        ((Fintype.card L : ℝ) ^ a)⁻¹ = (Fintype.card L : ℝ) ^ (2 * b - a) := by
  have hq : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos (α := L)
  have hcard : Fintype.card ((Fin b → L) × (Fin b → L)) = Fintype.card L ^ (2 * b) := by
    simp [← pow_add, two_mul]
  rw [hcard, Nat.cast_pow, ← div_eq_mul_inv, div_eq_iff (ne_of_gt (pow_pos hq a)),
    ← pow_add, Nat.sub_add_cancel hab]

open Classical in
/-- Exact first edge moment. Constant coefficients suffice, so no degree
hypothesis is required. The parameter count is the denominator of the average. -/
theorem sum_card_algebraicGraph_edges (hab : a ≤ 2 * b) :
    (∑ c : PolynomialCoeffIndex a (2 * b) d → L,
      ((algebraicGraph a b d c).edgeFinset.card : ℝ)) =
      Fintype.card (PolynomialCoeffIndex a (2 * b) d → L) *
        (Fintype.card L : ℝ) ^ (2 * b - a) := by
  classical
  calc
    _ = ∑ c : PolynomialCoeffIndex a (2 * b) d → L,
        ∑ e : (Fin b → L) × (Fin b → L),
          if ∀ i, eval (edgePoint b e.1 e.2) (paramPolynomials a (2 * b) d c i) = 0
          then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [card_algebraicGraph_edgeFinset]
      exact (sum_finite_indicator _).symm
    _ = ∑ e : (Fin b → L) × (Fin b → L),
        ∑ c : PolynomialCoeffIndex a (2 * b) d → L,
          if ∀ i, eval (edgePoint b e.1 e.2) (paramPolynomials a (2 * b) d c i) = 0
          then (1 : ℝ) else 0 := Finset.sum_comm
    _ = (Fintype.card ((Fin b → L) × (Fin b → L)) : ℝ) *
        (Fintype.card (PolynomialCoeffIndex a (2 * b) d → L) *
          ((Fintype.card L : ℝ) ^ a)⁻¹) := by
      simp_rw [sum_finite_indicator, paramBlockVanishing_count_real]
      simp
    _ = _ := by rw [mul_left_comm, algebraicGraph_mean_factor hab]

open Classical in
/-- The first moment also holds as an exact natural-number identity. -/
theorem sum_card_algebraicGraph_edges_nat (hab : a ≤ 2 * b) :
    (∑ c : PolynomialCoeffIndex a (2 * b) d → L,
      (algebraicGraph a b d c).edgeFinset.card) =
      Nat.card (PolynomialCoeffIndex a (2 * b) d → L) *
        Fintype.card L ^ (2 * b - a) := by
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast sum_card_algebraicGraph_edges (L := L) (d := d) hab

open Classical in
/-- Exact variance numerator: the edge indicators at two distinct ordered
endpoint pairs are independent, including pairs sharing an endpoint. -/
theorem sum_sq_card_algebraicGraph_edges (hab : a ≤ 2 * b) (hd : 1 ≤ d) :
    (∑ c : PolynomialCoeffIndex a (2 * b) d → L,
      (((algebraicGraph a b d c).edgeFinset.card : ℝ) -
        (Fintype.card L : ℝ) ^ (2 * b - a)) ^ 2) =
      Fintype.card (PolynomialCoeffIndex a (2 * b) d → L) *
        (Fintype.card L : ℝ) ^ (2 * b - a) *
          (1 - ((Fintype.card L : ℝ) ^ a)⁻¹) := by
  classical
  let R (c : PolynomialCoeffIndex a (2 * b) d → L)
      (e : (Fin b → L) × (Fin b → L)) : Prop :=
    ∀ i, eval (edgePoint b e.1 e.2) (paramPolynomials a (2 * b) d c i) = 0
  have h₁ e : (Nat.card {c // R c e} : ℝ) =
      Fintype.card (PolynomialCoeffIndex a (2 * b) d → L) *
        ((Fintype.card L : ℝ) ^ a)⁻¹ := paramBlockVanishing_count_real _
  have h₂ e f (hef : e ≠ f) : (Nat.card {c // R c e ∧ R c f} : ℝ) =
      Fintype.card (PolynomialCoeffIndex a (2 * b) d → L) *
        (((Fintype.card L : ℝ) ^ a)⁻¹) ^ 2 := by
    exact paramBlockVanishing_pair_count_real _ _
      (fun h => hef (edgePoint_injective b h)) hd
  have h := finite_indicator_second_moment R (((Fintype.card L : ℝ) ^ a)⁻¹) h₁ h₂
  have he c : Nat.card {e // R c e} = (algebraicGraph a b d c).edgeFinset.card :=
    (card_algebraicGraph_edgeFinset c).symm
  simpa only [he, algebraicGraph_mean_factor hab] using h

open Classical in
/-- The unnormalized variance is at most the parameter count times the mean. -/
theorem sum_sq_card_algebraicGraph_edges_le (hab : a ≤ 2 * b) (hd : 1 ≤ d) :
    (∑ c : PolynomialCoeffIndex a (2 * b) d → L,
      (((algebraicGraph a b d c).edgeFinset.card : ℝ) -
        (Fintype.card L : ℝ) ^ (2 * b - a)) ^ 2) ≤
      Fintype.card (PolynomialCoeffIndex a (2 * b) d → L) *
        (Fintype.card L : ℝ) ^ (2 * b - a) := by
  rw [sum_sq_card_algebraicGraph_edges hab hd]
  apply mul_le_of_le_one_right (by positivity)
  have : 0 ≤ ((Fintype.card L : ℝ) ^ a)⁻¹ := by positivity
  linarith

open Classical in
/-- At most a `4 / q^(2b-a)` fraction of parameters have fewer than half the
mean number of edges. This is the exact, denominator-free natural version. -/
theorem card_algebraicGraph_low_edges_mul_le (hab : a ≤ 2 * b) (hd : 1 ≤ d) :
    Nat.card {c : PolynomialCoeffIndex a (2 * b) d → L //
      2 * (algebraicGraph a b d c).edgeFinset.card < Fintype.card L ^ (2 * b - a)} *
        Fintype.card L ^ (2 * b - a) ≤
      4 * Nat.card (PolynomialCoeffIndex a (2 * b) d → L) := by
  have hq : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos (α := L)
  have h := finite_card_lower_tail_le
    (fun c : PolynomialCoeffIndex a (2 * b) d → L =>
      ((algebraicGraph a b d c).edgeFinset.card : ℝ))
    (pow_pos hq _) (sum_sq_card_algebraicGraph_edges_le hab hd)
  have hpred (c : PolynomialCoeffIndex a (2 * b) d → L) :
      2 * ((algebraicGraph a b d c).edgeFinset.card : ℝ) <
          (Fintype.card L : ℝ) ^ (2 * b - a) ↔
        2 * (algebraicGraph a b d c).edgeFinset.card < Fintype.card L ^ (2 * b - a) := by
    norm_cast
  simp only [hpred] at h
  rw [Nat.card_eq_fintype_card (α := PolynomialCoeffIndex a (2 * b) d → L)]
  exact_mod_cast h

end EdgeMoments

section Sampling

variable {L K : Type*} [Field L] [Fintype L] [Field K] {a b d : ℕ}

open Classical in
/-- Finite-field sampling with an arbitrary ambient-field polynomial condition.
The ring homomorphism is automatically injective because its domain is a field.
If `q > totalDegree(P) + 4`, some coefficient tuple avoids `P = 0` and gives at
least half the expected number of edges. No descent of `P` to `L` is required.

This natural-number conclusion is exact (there is no rounding loss). -/
theorem exists_algebraicGraph_nonzero_many_edges (φ : L →+* K)
    (ha : 0 < a) (hab : a ≤ b) (hd : 1 ≤ d)
    (P : MvPolynomial (PolynomialCoeffIndex a (2 * b) d) K) (hP : P ≠ 0)
    (hq : P.totalDegree + 4 < Fintype.card L) :
    ∃ c : PolynomialCoeffIndex a (2 * b) d → L,
      eval (φ ∘ c) P ≠ 0 ∧
        Fintype.card L ^ (2 * b - a) ≤ 2 * (algebraicGraph a b d c).edgeFinset.card := by
  classical
  let C := PolynomialCoeffIndex a (2 * b) d → L
  let Z : Finset C := Finset.univ.filter (fun c => eval (φ ∘ c) P = 0)
  let B : Finset C := Finset.univ.filter (fun c =>
    2 * (algebraicGraph a b d c).edgeFinset.card < Fintype.card L ^ (2 * b - a))
  have hZ : Z.card * Fintype.card L ≤ P.totalDegree * Fintype.card C := by
    simpa only [Z, Nat.card_eq_fintype_card, Fintype.card_subtype]
      using schwartzzippelFiniteMap φ φ.injective P hP
  have hBμ : B.card * Fintype.card L ^ (2 * b - a) ≤ 4 * Fintype.card C := by
    simpa only [B, Nat.card_eq_fintype_card, Fintype.card_subtype]
      using card_algebraicGraph_low_edges_mul_le (L := L) (a := a) (b := b)
        (by omega) hd
  have hqμ : Fintype.card L ≤ Fintype.card L ^ (2 * b - a) := Nat.le_pow (by omega)
  have hB : B.card * Fintype.card L ≤ 4 * Fintype.card C :=
    (Nat.mul_le_mul_left B.card hqμ).trans hBμ
  have hbad : (Z.card + B.card) * Fintype.card L <
      Fintype.card C * Fintype.card L := by
    calc
      _ = Z.card * Fintype.card L + B.card * Fintype.card L := by ring
      _ ≤ P.totalDegree * Fintype.card C + 4 * Fintype.card C := Nat.add_le_add hZ hB
      _ = (P.totalDegree + 4) * Fintype.card C := by ring
      _ < Fintype.card L * Fintype.card C :=
        Nat.mul_lt_mul_of_pos_right hq (Fintype.card_pos (α := C))
      _ = _ := Nat.mul_comm _ _
  have hbadcard : Z.card + B.card < Fintype.card C := Nat.lt_of_mul_lt_mul_right hbad
  have hunion : (Z ∪ B).card < (Finset.univ : Finset C).card :=
    (Finset.card_union_le Z B).trans_lt (by simpa using hbadcard)
  obtain ⟨c, hc, hc'⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
  have hz : c ∉ Z := fun h => hc' (Finset.mem_union_left B h)
  have hb : c ∉ B := fun h => hc' (Finset.mem_union_right Z h)
  refine ⟨c, ?_, ?_⟩
  · simpa only [Z, Finset.mem_filter, Finset.mem_univ, true_and] using hz
  · simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hb

open Classical in
/-- The real-valued form of `exists_algebraicGraph_nonzero_many_edges`. -/
theorem exists_algebraicGraph_nonzero_many_edges_real (φ : L →+* K)
    (ha : 0 < a) (hab : a ≤ b) (hd : 1 ≤ d)
    (P : MvPolynomial (PolynomialCoeffIndex a (2 * b) d) K) (hP : P ≠ 0)
    (hq : P.totalDegree + 4 < Fintype.card L) :
    ∃ c : PolynomialCoeffIndex a (2 * b) d → L,
      eval (φ ∘ c) P ≠ 0 ∧
        (Fintype.card L : ℝ) ^ (2 * b - a) / 2 ≤
          ((algebraicGraph a b d c).edgeFinset.card : ℝ) := by
  obtain ⟨c, hc, he⟩ := exists_algebraicGraph_nonzero_many_edges φ ha hab hd P hP hq
  refine ⟨c, hc, ?_⟩
  have he' : (Fintype.card L : ℝ) ^ (2 * b - a) ≤
      2 * ((algebraicGraph a b d c).edgeFinset.card : ℝ) := by exact_mod_cast he
  linarith

end Sampling

section CharacteristicTwo

variable {K : Type*} [Field K] [IsAlgClosed K] [CharP K 2] {a b d : ℕ}

/-- Over an algebraically closed field of characteristic two, every sufficiently
large binary Galois field admits coefficients satisfying both requirements.
The edge count uses `Nat.card` to avoid choosing a `Fintype` instance in the
statement. One may take `m₀ = P.totalDegree + 4`. -/
theorem eventually_exists_galoisField_algebraicGraph
    (ha : 0 < a) (hab : a ≤ b) (hd : 1 ≤ d)
    (P : MvPolynomial (PolynomialCoeffIndex a (2 * b) d) K) (hP : P ≠ 0) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ φ : GaloisField 2 m →+* K,
      ∃ c : PolynomialCoeffIndex a (2 * b) d → GaloisField 2 m,
        eval (φ ∘ c) P ≠ 0 ∧
          (2 ^ m) ^ (2 * b - a) ≤ 2 * Nat.card (algebraicGraph a b d c).edgeSet := by
  classical
  refine ⟨P.totalDegree + 4, ?_⟩
  intro m hm
  let : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  let : Algebra (ZMod 2) K := ZMod.algebra K 2
  let φ : GaloisField 2 m →+* K :=
    (IsAlgClosed.lift (R := ZMod 2) (S := GaloisField 2 m) (M := K)).toRingHom
  have hm0 : m ≠ 0 := by omega
  have hcard : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    simpa only [Nat.card_eq_fintype_card] using GaloisField.card 2 m hm0
  have hq : P.totalDegree + 4 < Fintype.card (GaloisField 2 m) := by
    rw [hcard]
    exact hm.trans_lt Nat.lt_two_pow_self
  obtain ⟨c, hc, he⟩ := exists_algebraicGraph_nonzero_many_edges φ ha hab hd P hP hq
  refine ⟨φ, c, hc, ?_⟩
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  simpa only [hcard] using he

end CharacteristicTwo

end Erdos571Proof
