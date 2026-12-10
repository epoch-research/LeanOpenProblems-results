import Submission.CoalescentFrame

/-! The ordinary Cartesian and formal split Jacobians of a finite polynomial system at a
proper snapshot have the same rank. There is no independent-complex-Jacobian assumption. -/
namespace Erdos104.SplitJacobian
open MvPolynomial Complex Matrix Finset Function Submodule
noncomputable section

variable {α β γ : Type*}

/-- A family of independent *real vectors* remains linearly independent over ℂ after
entrywise complexification. -/
theorem complex_independent [Fintype α] {v : α → β → ℝ} (hv : LinearIndependent ℝ v) :
    LinearIndependent ℂ (fun i j => (v i j : ℂ)) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc
  have h0 (j : β) : ∑ i, c i * (v i j : ℂ) = 0 := by
    simpa [Finset.sum_apply] using congrFun hc j
  have hre : ∑ i, (c i).re • v i = 0 := by
    funext j; simpa [Complex.re_sum,Finset.sum_apply] using congrArg Complex.re (h0 j)
  have him : ∑ i, (c i).im • v i = 0 := by
    funext j; simpa [Complex.im_sum,Finset.sum_apply] using congrArg Complex.im (h0 j)
  exact fun i => Complex.ext (hv _ hre i) (hv _ him i)

/-- Sufficient rank inequality for rectangular matrices; no reality is required of the
coefficient vector in a new nullspace. -/
theorem rank_complexify [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    M.rank ≤ (M.map Complex.ofReal).rank := by
  classical
  obtain ⟨s,hs,he,hli⟩ := exists_linearIndependent ℝ (Set.range M.row)
  letI : Fintype s := ((Set.finite_range M.row).subset hs).fintype
  choose idx hidx using (fun i : s => hs i.property)
  have hsel : (M.submatrix idx id).row = fun i : s => i.val := by
    funext i j; exact congrFun (hidx i) j
  have hi : LinearIndependent ℝ (M.submatrix idx id).row := hsel ▸ hli
  have hi' : LinearIndependent ℂ ((M.map Complex.ofReal).submatrix idx id).row := complex_independent hi
  have hr := linearIndependent_iff_card_eq_finrank_span.mp hli
  have hs' : Set.range (Subtype.val : s → _) = s := Subtype.range_val
  change Fintype.card s = Module.finrank ℝ (span ℝ (Set.range (Subtype.val : s → _))) at hr
  rw [hs',he,← rank_eq_finrank_span_row] at hr
  rw [← hr,← hi'.rank_matrix]
  exact Matrix.rank_submatrix_le _ _ _

variable {S R : Type*} [CommRing R]
abbrev Vars (S : Type*) := S × Bool
abbrev Poly (S R : Type*) [CommSemiring R] := MvPolynomial (Vars S) R

/-- The common coefficients of the ambient linear substitution. -/
def h : ℂ := 2⁻¹
def k : ℂ := -(2:ℂ)⁻¹ * Complex.I

def inVar : Vars S → Poly S ℂ
  | (s,false) => C h * (X (s,false) + X (s,true))
  | (s,true) => C k * (X (s,false) - X (s,true))

def split (c : R →+* ℝ) : Poly S R →+* Poly S ℂ :=
  eval₂Hom ((C : ℂ →+* Poly S ℂ).comp (Complex.ofRealHom.comp c)) inVar

@[simp] lemma split_C (c : R →+* ℝ) (r : R) : split c (S:=S) (C r) = C (c r : ℂ) := by simp [split]
@[simp] lemma split_X (c : R →+* ℝ) (i : Vars S) : split c (X i) = inVar i := by simp [split]

def zw (x : Vars S → ℝ) : Vars S → ℂ
  | (s, false) => (x (s,false) : ℂ) + Complex.I * (x (s,true) : ℂ)
  | (s, true) => (x (s,false) : ℂ) - Complex.I * (x (s,true) : ℂ)

lemma read_inVar (x : Vars S → ℝ) (i : Vars S) : eval (zw x) (inVar i) = (x i : ℂ) := by
  rcases i with ⟨s,_|_⟩ <;> simp [inVar,zw,h,k] <;> ring_nf <;> simp

lemma eval_split (c : R →+* ℝ) (x : Vars S → ℝ) (P : Poly S R) :
    eval (zw x) (split c P) = Complex.ofReal (eval₂ c x P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp, read_inVar]

/-- The `y` coefficient in a split-direction derivative (the `x` coefficient is always `h`). -/
def wcoef : Bool → ℂ | false => k | true => -k

lemma dinVar [DecidableEq S] (s t : S) (b d : Bool) :
    pderiv (s,b) (inVar (t,d)) = C h * (if (t,d)=(s,false) then 1 else 0) +
    C (wcoef b) * (if (t,d)=(s,true) then 1 else 0) := by
  rcases eq_or_ne t s with rfl|hne <;> cases b <;> cases d <;>
    simp [inVar,pderiv_C_mul,Pi.single_apply,wcoef,pderiv_X, *]

/-- Formal chain rule with no limits, real/imaginary derivative notation, or Jacobian
matrix choices. -/
theorem pderiv_split (c : R →+* ℝ) (P : Poly S R) (s : S) (b : Bool) :
    pderiv (s,b) (split c P) = C h * split c (pderiv (s,false) P) +
    C (wcoef b) * split c (pderiv (s,true) P) := by
  classical
  have H (i : Vars S) (j : Vars S) : split c (pderiv j (X i)) = (if i=j then 1 else 0) := by
    simp [pderiv_X,Pi.single_apply,eq_comm]
  induction P using MvPolynomial.induction_on with
  | C r => simp [pderiv_C]
  | add p q hp hq => simp only [map_add,hp,hq,mul_add]; abel
  | mul_X p i hp =>
    rcases i with ⟨t,d⟩
    simp only [map_mul,pderiv_mul,map_add,split_X,H,hp,dinVar]; ring

/-- The blockwise transpose of the coordinate substitution acts invertibly on covectors. -/
def transform : (Vars S → ℂ) ≃ₗ[ℂ] (Vars S → ℂ) where
  toFun u i := h*u (i.1,false) + wcoef i.2 * u (i.1,true)
  invFun v i := if i.2 then Complex.I*(v (i.1,false) - v (i.1,true)) else v (i.1,false)+v (i.1,true)
  map_add' u v := by ext ⟨s,b⟩; simp [mul_add]; ring
  map_smul' c u := by ext ⟨s,b⟩; simp; ring
  left_inv u := by
    funext ⟨s,b⟩; cases b <;> simp [h,k,wcoef] <;> ring_nf <;> simp
  right_inv u := by
    funext ⟨s,b⟩; cases b <;> simp [h,k,wcoef] <;> ring_nf <;> simp <;> ring

variable {E : Type*}

def jac {A K : Type*} [CommRing A] [Field K] (c : A →+* K) (x : Vars S → K) (P : E → Poly S A) : Matrix E (Vars S) K :=
  Matrix.of fun e j => eval₂ c x (pderiv j (P e))

theorem jac_split (c : R →+* ℝ) (P : E → Poly S R) (x : Vars S → ℝ) (i : E) :
    (jac (RingHom.id ℂ) (zw x) (split c ∘ P)).row i =
      transform ((jac c x P).map Complex.ofReal |>.row i) := by
  funext ⟨s,b⟩; change eval (zw x) (pderiv (s,b) (split c (P i))) = _
  rw [pderiv_split]; simp only [map_add,map_mul,eval_C,eval_split]; rfl

/-- Input `P` has real-coefficient specialization and genuine Cartesian rank; output
uses independent formal `z,w` variables at the conjugate split snapshot. -/
theorem rank_split [Fintype S] [Fintype E] (c : R →+* ℝ) (x : Vars S → ℝ) (P : E → Poly S R) :
    (jac c x P).rank ≤ (jac (RingHom.id ℂ) (zw x) (split c ∘ P)).rank := by
  refine (rank_complexify _).trans (le_of_eq ?_)
  let M := (jac c x P).map Complex.ofReal
  have he : (jac (RingHom.id ℂ) (zw x) (split c ∘ P)).row = transform ∘ M.row := funext (jac_split c P x)
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row, he, Set.range_comp]
  change _ = Module.finrank ℂ (span ℂ (transform.toLinearMap '' Set.range M.row))
  rw [← Submodule.map_span,LinearEquiv.finrank_map_eq]

end
end Erdos104.SplitJacobian
