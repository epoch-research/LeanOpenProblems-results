import Submission.JetInterpolation

/-!
# From the elementary product estimate to pole spaces and tangency zeros

A pole divisor and residue map suffice for the upper dimension bound on effective
pole spaces. The local derivative step is ring-theoretic, and uses neither analytic
continuation nor a globally defined parameter.
-/

open Finset Polynomial
open scoped Polynomial.Bivariate

namespace Erdos104.JetInterpolation

variable {k F V : Type*} [Field k] [Field F] [Algebra k F]

/-- The residue map is only required to be linear where there is no pole.  Bound
`zeros` counts distinct ordinary zeros, not multiplicity. -/
structure PoleResidues (k F V : Type*) [Field k] [Field F] [Algebra k F] where
  pole : F → V →₀ ℕ
  residue : V → F → k
  zero_pole : pole 0 = 0
  one_pole : pole 1 = 0
  add_pole : ∀ x y v, pole (x+y) v ≤ max (pole x v) (pole y v)
  smul_pole : ∀ (c : k) x, pole (c • x) ≤ pole x
  mul_pole : ∀ x y, pole (x*y) ≤ pole x + pole y
  res_add : ∀ v x y, pole x v = 0 → pole y v = 0 → residue v (x+y) = residue v x + residue v y
  res_smul : ∀ (c : k) v x, pole x v = 0 → residue v (c • x) = c * residue v x
  zeros : ∀ (x : F) (s : Finset V), x ≠ 0 →
    (∀ v ∈ s, pole x v = 0 ∧ residue v x = 0) → s.card ≤ mass V (pole x)

namespace PoleResidues

variable (S : PoleResidues k F V)

/-- The constant-linear space bounded by a given effective divisor. -/
noncomputable def bounded (D : V →₀ ℕ) : Submodule k F where
  carrier := {x | S.pole x ≤ D}
  add_mem' := fun hx hy v => (S.add_pole _ _ v).trans <| max_le (hx v) (hy v)
  zero_mem' := by simp [S.zero_pole]
  smul_mem' := fun c x hx => (S.smul_pole c x).trans hx

private theorem mass_mono {A B : V →₀ ℕ} (h : A ≤ B) : mass V A ≤ mass V B :=
by
  obtain ⟨D,hD⟩ := exists_add_of_le h
  rw [hD, map_add]
  omega

/-- Evaluate at `deg D + 1` ordinary points outside `D`. -/
theorem dim_bounded [Infinite V] (D : V →₀ ℕ) :
    FiniteDimensional k (S.bounded D) ∧ Module.finrank k (S.bounded D) ≤ mass V D+1 := by
  classical
  obtain ⟨T, hT, hcard⟩ := D.support.finite_toSet.infinite_compl.exists_subset_card_eq (mass V D+1)
  have hz (v : T) (x : S.bounded D) : S.pole x.val v = 0 := by
    have hx : S.pole x.val v ≤ D v := x.property v
    rw [Finsupp.notMem_support_iff.mp (hT v.property)] at hx
    exact Nat.eq_zero_of_le_zero hx
  let ev : S.bounded D →ₗ[k] (T → k) := {
    toFun := fun x v => S.residue v.val x.val
    map_add' := fun x y => funext fun v => S.res_add _ _ _ (hz v x) (hz v y)
    map_smul' := fun c x => funext fun v => S.res_smul c _ _ (hz v x) }
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    change (x:F) = 0
    by_contra hn
    have hev : ev x = 0 := LinearMap.mem_ker.mp hx
    have h := S.zeros _ T hn fun v hv => ⟨hz ⟨v,hv⟩ x, congrFun hev ⟨v,hv⟩⟩
    have hD : S.pole (x:F) ≤ D := x.property
    have bad := h.trans (mass_mono hD)
    omega
  exact ⟨FiniteDimensional.of_injective ev hinj, by simpa [hcard] using ev.finrank_le_finrank_of_injective hinj⟩

/-- Realize the interpolation interface from ordinary pole and zero estimates. -/
noncomputable def toPoleSpaces [Infinite V] : PoleSpaces k F V where
  space := S.bounded
  mono := fun _ _ hab _ hx => le_trans (show S.pole _ ≤ _ from hx) hab
  one_mem := by change S.pole 1 ≤ 0; rw [S.one_pole]
  mul_mem := fun {_ _ _ _} hx hy => le_trans (S.mul_pole _ _) (add_le_add hx hy)
  finite := fun D => (S.dim_bounded D).1
  dim_le := fun D => (S.dim_bounded D).2

end PoleResidues

section Residue
variable {R K₀ : Type*} [CommRing R] [CommRing K₀]

/-- If `δy = d` and `δx = r*d` with `r,d` in the residue kernel, a polynomial's
secant quotient by `d` reduces to its ordinary `y` partial. -/
theorem residue_secant (φ : R →+* K₀) (x y r d : R) (hr : φ r = 0) (hd : φ d = 0)
    (Q : R[X][Y]) :
    ∃ L : R, Q.evalEval (x+d*r) (y+d) = Q.evalEval x y + d*L ∧
      φ L = φ (Q.derivative.evalEval x y) := by
  induction Q using Polynomial.induction_on with
  | C c =>
    obtain ⟨l,hl⟩ := sub_dvd_eval_sub (x+d*r) x c
    refine ⟨r*l, ?_, ?_⟩
    · simp only [evalEval_C]; linear_combination hl
    · simp [hr]
  | add P Q hP hQ =>
    rcases hP with ⟨L,hL,hφ⟩; rcases hQ with ⟨M,hM,hψ⟩
    exact ⟨L+M, by simp only [evalEval_add, hL, hM]; ring, by simp [hφ,hψ]⟩
  | monomial n c hP =>
    let P : R[X][Y] := C c * X^n
    have e : C c * (X : R[X][Y])^(n+1) = P * X := by simp [P, pow_succ, mul_assoc]
    rcases hP with ⟨L,hL,hφ⟩
    change P.evalEval _ _ = P.evalEval _ _ + d*L at hL
    change φ L = φ (P.derivative.evalEval x y) at hφ
    rw [e]
    refine ⟨P.evalEval x y + (y+d)*L, ?_, ?_⟩
    · simp only [evalEval_mul, evalEval_X, hL]; ring
    · simp [hd, hφ]; ring

/-- At two common zeros the secant in `residue_secant` forces a derivative zero. -/
theorem residue_deriv_zero [IsDomain R] (φ : R →+* K₀) {x y r d : R} (hr : φ r = 0)
    (hd : φ d = 0) (hd' : d ≠ 0) {Q : R[X][Y]} (hQ : Q.evalEval x y = 0)
    (hQ' : Q.evalEval (x+d*r) (y+d) = 0) : φ (Q.derivative.evalEval x y) = 0 := by
  obtain ⟨L,h,h'⟩ := residue_secant φ x y r d hr hd Q
  rw [hQ, hQ', zero_add] at h
  rw [← h', (mul_eq_zero.mp h.symm).resolve_left hd', map_zero]

end Residue
end Erdos104.JetInterpolation
