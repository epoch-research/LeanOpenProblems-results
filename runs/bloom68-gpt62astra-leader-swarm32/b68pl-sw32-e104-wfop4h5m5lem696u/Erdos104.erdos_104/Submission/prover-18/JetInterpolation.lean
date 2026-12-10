import Submission.JetDefs

/-!
# Interpolation on bounded pole spaces

The points below may be arbitrary pairs of functions (in particular ordinary first jets).
The dimension test compares a rectangular bank of coefficients to the sum of the local
output dimensions, not to the dimension of a single common pole space for all points.
-/

open Finset Polynomial
open scoped Polynomial.Bivariate

namespace Erdos104.JetInterpolation

variable {k F I V : Type*} [Field k] [Field F] [Algebra k F]

/-- Positive-divisor part of the usual spaces of functions with bounded poles. -/
structure PoleSpaces (k F V : Type*) [Field k] [Field F] [Algebra k F] where
  space : (V →₀ ℕ) → Submodule k F
  mono : Monotone space
  one_mem : (1 : F) ∈ space 0
  mul_mem : ∀ {A B} {x y : F}, x ∈ space A → y ∈ space B → x*y ∈ space (A+B)
  finite : ∀ A, FiniteDimensional k (space A)
  dim_le : ∀ A, Module.finrank k (space A) ≤ mass V A + 1

theorem PoleSpaces.pow_mem (S : PoleSpaces k F V) {x : F} {A} (hx : x ∈ S.space A)
    (j : ℕ) : x^j ∈ S.space (j • A) := by
  induction j with
  | zero => simpa using S.one_mem
  | succ j ih => simpa [pow_succ, succ_nsmul] using S.mul_mem ih hx

/-- Encode a rectangular array into the iterated univariate polynomial ring. -/
noncomputable def rect {a b : ℕ} (c : Fin (a+1) → Fin (b+1) → F) : F[X][Y] :=
  ∑ v : Fin (b+1), monomial (v : ℕ) (∑ u : Fin (a+1), monomial (u : ℕ) (c u v))

private theorem row_coeff {R : Type*} [Semiring R] {a : ℕ} (c : Fin (a+1) → R) (t : ℕ) :
    (∑ u : Fin (a+1), monomial (u : ℕ) (c u)).coeff t = if ht : t < a+1 then c ⟨t,ht⟩ else 0 := by
  classical
  simp only [finsetSum_coeff, coeff_monomial]
  split_ifs with ht
  · simp [← Fin.ext_iff (b := (⟨t,ht⟩ : Fin (a+1)))]
  · exact Finset.sum_eq_zero fun (u : Fin (a+1)) _ => if_neg (show (u:ℕ) ≠ t from fun heq => ht (heq ▸ u.isLt))

/-- Every coefficient including the padding outside the rectangle. -/
theorem rect_coeff {a b : ℕ} (c : Fin (a+1) → Fin (b+1) → F) (t s : ℕ) :
    ((rect c).coeff s).coeff t =
      if ht : t < a+1 then if hs : s < b+1 then c ⟨t,ht⟩ ⟨s,hs⟩ else 0 else 0 := by
  classical
  unfold rect
  rw [row_coeff]
  by_cases hs : s < b+1
  · rw [dif_pos hs, row_coeff]
    simp [hs]
  · rw [dif_neg hs]
    simp [hs]

theorem rect_eval {a b : ℕ} (c : Fin (a+1) → Fin (b+1) → F) (x y : F) :
    (rect c).evalEval x y = ∑ v, ∑ u, c u v * x^(u:ℕ) * y^(v:ℕ) := by
  simp [rect, evalEval, eval_finsetSum]

/-- Nonzero bounded-bidegree interpolant over a general common coefficient space.
The coefficient conclusion is entrywise in the *same* space, controlling the joint divisor. -/
theorem interpolate [Fintype I] (x y : I → F) (a b : ℕ) (U : Submodule k F)
    (W : I → Submodule k F) [FiniteDimensional k U] [∀ i, FiniteDimensional k (W i)]
    (hmul : ∀ i, ∀ u : Fin (a+1), ∀ v : Fin (b+1), ∀ c ∈ U,
      c*x i^(u:ℕ)*y i^(v:ℕ) ∈ W i)
    (h : ∑ i, Module.finrank k (W i) < (a+1)*(b+1)* Module.finrank k U) :
    ∃ Q : F[X][Y], Q ≠ 0 ∧ Q.natDegree ≤ b ∧ (∀ j, (Q.coeff j).natDegree ≤ a) ∧
      (∀ j t, (Q.coeff j).coeff t ∈ U) ∧ ∀ i, Q.evalEval (x i) (y i) = 0 := by
  classical
  let T := Fin (a+1) → Fin (b+1) → U
  let φ : T →ₗ[k] ∀ i, W i := {
    toFun := fun c i => ⟨∑ v, ∑ u, (c u v : F)*x i^(u:ℕ)*y i^(v:ℕ),
      (W i).sum_mem fun v _ => (W i).sum_mem fun u _ => hmul i u v _ (c u v).2⟩
    map_add' c d := by ext i; dsimp only [T, Pi.add_apply, Submodule.coe_add]; simp [add_mul, sum_add_distrib]
    map_smul' r c := by ext i; dsimp only [T, Pi.smul_apply, Submodule.coe_smul_of_tower]; simp [Finset.smul_sum] }
  have hr : Module.finrank k (∀ i, W i) < Module.finrank k T := by
    simpa [T, Module.finrank_pi_fintype, Nat.mul_assoc] using h
  obtain ⟨c,hc,hc0⟩ := (Submodule.ne_bot_iff _).mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := φ) hr)
  let d : Fin (a+1) → Fin (b+1) → F := fun u v => c u v
  refine ⟨rect d, ?_, ?_, ?_, ?_, ?_⟩
  · intro hz; apply hc0
    ext u v
    change (c u v : F) = 0
    simpa only [rect_coeff, dif_pos u.isLt, dif_pos v.isLt, d, coeff_zero] using congrArg (fun Q : F[X][Y] => (Q.coeff v).coeff u) hz
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro s hs; ext t
    simp [rect_coeff, show ¬s < b+1 by omega]
  · intro s; rw [natDegree_le_iff_coeff_eq_zero]; intro t ht
    simp [rect_coeff, show ¬t < a+1 by omega]
  · intro s t; rw [rect_coeff]; split_ifs <;> first | exact (c _ _).2 | exact U.zero_mem
  · intro i; have h0 : φ c = 0 := LinearMap.mem_ker.mp hc
    exact (rect_eval d _ _).trans <| congrArg Subtype.val (congrFun h0 i)

/-- Riemann dimension criterion in terms of common pole bounds of the coefficients and
individual pole bounds for `x_i`,`y_i`. The dimension lower bound for `space E` can come
from RR, or from an explicit bank `b_j·t^m` on a sparse-Jacobian curve. -/
theorem interpolate_poles [Fintype I] (S : PoleSpaces k F V) (x y : I → F)
    (a b : ℕ) (E : V →₀ ℕ) (A B : I → V →₀ ℕ)
    (hx : ∀ i, x i ∈ S.space (A i)) (hy : ∀ i, y i ∈ S.space (B i))
    (h : ∑ i, (mass V E + a*mass V (A i) + b*mass V (B i) + 1) <
      (a+1)*(b+1)* Module.finrank k (S.space E)) :
    ∃ Q : F[X][Y], Q ≠ 0 ∧ Q.natDegree ≤ b ∧ (∀ j, (Q.coeff j).natDegree ≤ a) ∧
      (∀ j t, (Q.coeff j).coeff t ∈ S.space E) ∧ ∀ i, Q.evalEval (x i) (y i) = 0 := by
  let D : I → V →₀ ℕ := fun i => E + a • A i + b • B i
  let := S.finite E
  let (i : I) := S.finite (D i)
  apply interpolate x y a b (S.space E) (fun i => S.space (D i))
  · intro i u v c hc
    apply S.mono _ <| S.mul_mem (S.mul_mem hc (S.pow_mem (hx i) u)) (S.pow_mem (hy i) v)
    exact add_le_add (add_le_add (le_refl E) (nsmul_le_nsmul_left (a := A i) zero_le (Nat.le_of_lt_succ u.isLt)))
      (nsmul_le_nsmul_left (a := B i) zero_le (Nat.le_of_lt_succ v.isLt))
  · refine lt_of_le_of_lt (sum_le_sum fun i _ => S.dim_le (D i)) ?_
    simpa [D, nsmul_eq_mul] using h

/-- An effective choice of ladder length, for a pullback of an ordinary coordinate
fiber. The common divisor bounding all coefficients has degree at most
`2 |E₀|+aH+bG+1`, even if the sample size and bidegrees grow. -/
theorem interpolate_ladder [Fintype I] (S : PoleSpaces k F V) (x y : I → F)
    (a b H G : ℕ) (E₀ T : V →₀ ℕ) (A B : I → V →₀ ℕ)
    (hx : ∀ i, x i ∈ S.space (A i)) (hy : ∀ i, y i ∈ S.space (B i))
    (hA : ∀ i, mass V (A i) ≤ H) (hB : ∀ i, mass V (B i) ≤ G)
    (hd : 0 < mass V T)
    (hbasis : ∀ l : ℕ, mass V T * (l+1) ≤ Module.finrank k (S.space (E₀+l•T)))
    (hbox : 2 * Fintype.card I ≤ (a+1)*(b+1)) :
    ∃ E : V →₀ ℕ, mass V E ≤ 2*mass V E₀+a*H+b*G+1 ∧
    ∃ Q : F[X][Y], Q ≠ 0 ∧ Q.natDegree ≤ b ∧ (∀ j, (Q.coeff j).natDegree ≤ a) ∧
      (∀ j t, (Q.coeff j).coeff t ∈ S.space E) ∧ ∀ i, Q.evalEval (x i) (y i) = 0 := by
  classical
  let Targ := mass V E₀ + a*H + b*G + 1
  let d := mass V T
  let l := Targ/d
  have h₀ : l*d ≤ Targ := Nat.div_mul_le_self ..
  have h₁ : Targ < d*(l+1) := by
    rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self l)
  have h₂ : mass V (E₀+l•T) = mass V E₀ + l*d := by simp [map_nsmul, d]
  refine ⟨E₀+l•T, ?_, interpolate_poles S x y a b (E₀+l•T) A B hx hy ?_⟩
  · rw [h₂]; dsimp [Targ] at h₀; omega
  · have h₃ : d*(l+1) ≤ Module.finrank k (S.space (E₀+l•T)) := hbasis l
    have hpos : 0 < (a+1)*(b+1)*Module.finrank k (S.space (E₀ + l•T)) := by
      exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b))
        (lt_of_lt_of_le (Nat.mul_pos hd (Nat.succ_pos l)) h₃)
    rcases Nat.eq_zero_or_pos (Fintype.card I) with hz | hI
    · have := Fintype.card_eq_zero_iff.mp hz; simpa using hpos
    calc
      _ ≤ ∑ _i : I, (mass V (E₀+l•T) + a*H + b*G + 1) := by
        exact Finset.sum_le_sum fun i _ => by
          gcongr <;> first | exact hA i | exact hB i
      _ = Fintype.card I * (Targ+l*d) := by rw [h₂]; simp [Targ, add_assoc, add_comm, add_left_comm]
      _ < Fintype.card I * (2*(d*(l+1))) := Nat.mul_lt_mul_of_pos_left (by omega) hI
      _ = (2*Fintype.card I) * (d*(l+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul hbox h₃

end Erdos104.JetInterpolation
