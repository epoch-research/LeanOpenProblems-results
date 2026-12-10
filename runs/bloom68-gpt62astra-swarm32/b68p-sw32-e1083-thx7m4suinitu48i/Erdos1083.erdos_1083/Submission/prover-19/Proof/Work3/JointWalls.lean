import Submission.Proof.Work3.ZoneParams

/-! # Endpoint–witness joint walls for the separated zone charts

The coordinate equations are linear in the endpoint *before* the sum of squares. Expanding
these linear maps on coordinate vectors allows arbitrary endpoint polynomials on a separate
block of variables. Evaluation recovers the value of the specialized `blueWall` or `redWall`,
not just its zero locus. The direct and affine-linear versions have total degrees ≤ 10 and 14.
-/

namespace Erdos1083.ZoneChart
open BareWitness Matrix MvPolynomial
open scoped BigOperators Matrix
noncomputable section

variable {A B k : ℕ}

/-- The endpoint slots, in positive, first negative, and residual negative block order. -/
abbrev LabelVar (A k : ℕ) := Fin A ⊕ Fin A ⊕ Fin (k+1)

/-- Flatten the three blocks of a label without adding any dummy coordinates. -/
def labelCoords (A k : ℕ) : ZLabel A k ≃ₗ[ℝ] Vec (LabelVar A k) :=
  ((LinearEquiv.refl ℝ (Vec (Fin A))).prodCongr
    (LinearEquiv.sumArrowLequivProdArrow (Fin A) (Fin (k+1)) ℝ ℝ).symm).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin A) _ ℝ ℝ).symm

section LinearEquations

private abbrev Covec (k : ℕ) (d : Pivot A) := ZLabel A k →ₗ[ℝ] ChartPoly k d

private def slotL (d : Pivot A) (j : LabelVar A k) : Covec k d :=
  (Algebra.linearMap ℝ _).comp ((LinearMap.proj j).comp (labelCoords A k).toLinearMap)

private def dotL {ι : Type*} [Fintype ι] {d : Pivot A} (v : ι → ChartPoly k d)
    (L : ι → Covec k d) : Covec k d := ∑ i, v i • L i

private lemma dotL_apply {ι : Type*} [Fintype ι] {d : Pivot A} (v : ι → ChartPoly k d)
    (L : ι → Covec k d) (b : ZLabel A k) : dotL v L b = v ⬝ᵥ fun i => L i b := by
  simp only [dotL, dotProduct, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

private def angularL (k : ℕ) (K : ChartKey A) : Covec k K.pivot :=
  dotL (numPoly k K) (fun i => slotL K.pivot (.inr (.inr i)))

private lemma angularL_apply (K : ChartKey A) (b : ZLabel A k) :
    angularL k K b = angularPoly K b.2.2 := by rw [angularL, dotL_apply]; rfl

private def posL (d : Pivot A) (j : Fin A → LabelVar A k) (T : Covec k d) (r : Aug A) :
    Covec k d := r.elim T (fun i => denPoly k d • slotL d (j i))

private lemma posL_apply (d : Pivot A) (j : Fin A → LabelVar A k) (T : Covec k d) (r : Aug A)
    (b : ZLabel A k) : posL d j T r b = posPoly k d (fun i => labelCoords A k b (j i)) (T b) r := by
  cases r <;> rfl

private def negL (k : ℕ) (K : ChartKey A) (r : Aug A) : Covec k K.pivot :=
  let L := posL K.pivot (fun i => .inr (.inl i)) (angularL k K) (Equiv.swap K.i K.j r)
  if K.flip = true ∧ r = K.i then -L else L

private lemma negL_apply (K : ChartKey A) (r : Aug A) (b : ZLabel A k) :
    negL k K r b = negPoly K b r := by
  let s := Equiv.swap K.i K.j r
  let L := posL K.pivot (fun i => .inr (.inl i)) (angularL k K) s
  let v := posPoly k K.pivot b.2.1 (angularPoly K b.2.2) s
  have h : L b = v := (posL_apply ..).trans (by rw [angularL_apply]; rfl)
  change (if K.flip = true ∧ r = K.i then -L else L) b =
    if K.flip = true ∧ r = K.i then -v else v
  split_ifs <;> simp only [LinearMap.neg_apply, h]

private def heightL (k : ℕ) (K : ChartKey A) : Covec k K.pivot :=
  dotL (matrixPoly k K.pivot none) (fun i => posL K.pivot Sum.inl 0 i + negL k K i) + negL k K none

private lemma heightL_apply (K : ChartKey A) (b : ZLabel A k) : heightL k K b = heightPoly K b := by
  simp only [heightL, LinearMap.add_apply, dotL_apply, posL_apply, LinearMap.zero_apply, negL_apply]
  rfl

private def residualL (d : Pivot A) (U W : Aug A → Covec k d) (r : Aug A) : Covec k d :=
  dotL (matrixPoly k d r) (U+W) - (U r - W r)

private lemma residualL_apply (d : Pivot A) (U W : Aug A → Covec k d) (r : Aug A) (b : ZLabel A k) :
    residualL d U W r b = residualPoly d (fun i => U i b) (fun i => W i b) r := by
  simp only [residualL, LinearMap.sub_apply, dotL_apply, Pi.add_apply, LinearMap.add_apply]
  rfl

/-- Each original blue equation as a linear functional of the endpoint with polynomial values. -/
def bluePolyLin (K : ChartKey A) (r : Fin (k+1) ⊕ Aug A) : ZLabel A k →ₗ[ℝ] ChartPoly k K.pivot :=
  Sum.elim (fun l => (denPoly k K.pivot)^2 • slotL K.pivot (.inr (.inr l)) -
    (numPoly k K l) • angularL k K)
    (residualL K.pivot (posL K.pivot Sum.inl 0) (negL k K)) r

@[simp] theorem bluePolyLin_apply (K : ChartKey A) (r : Fin (k+1) ⊕ Aug A) (b : ZLabel A k) :
    bluePolyLin K r b = bluePoly K b r := by
  cases r with
  | inl l =>
    change _ - numPoly k K l * angularL k K b = _ - angularPoly K b.2.2 * numPoly k K l
    rw [angularL_apply, mul_comm (numPoly k K l)]; rfl
  | inr i =>
    simp only [bluePolyLin, Sum.elim_inr, residualL_apply, posL_apply, LinearMap.zero_apply, negL_apply]
    rfl

/-- Each original red equation is endpoint-linear even after the scaled height was substituted. -/
def redPolyLin (K : ChartKey A) (r : Aug A) : ZLabel A k →ₗ[ℝ] ChartPoly k K.pivot :=
  residualL K.pivot (posL K.pivot Sum.inl (heightL k K)) (negL k K) r

@[simp] theorem redPolyLin_apply (K : ChartKey A) (r : Aug A) (q : ZLabel A k) :
    redPolyLin K r q = redPoly K q r := by
  simp only [redPolyLin, residualL_apply, posL_apply, heightL_apply, negL_apply]
  rfl

end LinearEquations

theorem card_labelVar (hAB : A ≤ B) : Fintype.card (LabelVar A (B-A)) = A+B+1 := by
  simp only [LabelVar, Fintype.card_sum, Fintype.card_fin]; omega

section Interpolation

variable {J σ τ ν I : Type*} [Fintype J]

/-- Interpolate a polynomial-valued linear functional on the standard basis; `ord` places
its polynomial variables in the witness block, independently of the endpoint substitution. -/
private def mixedEq (ord : τ → ν) (F : Vec J →ₗ[ℝ] MvPolynomial τ ℝ)
    (P : J → MvPolynomial σ ℝ) : MvPolynomial (σ ⊕ ν) ℝ :=
  ∑ j, rename Sum.inl (P j) * rename (Sum.inr ∘ ord) (F (Pi.basisFun ℝ J j))

private lemma eval_mixedEq (ord : τ → ν) (F : Vec J →ₗ[ℝ] MvPolynomial τ ℝ)
    (P : J → MvPolynomial σ ℝ) (t : Vec σ) (x : Vec ν) :
    eval (Sum.elim t x) (mixedEq ord F P) = eval (x ∘ ord) (F (eval t ∘ P)) := by
  let u := eval t ∘ P
  have hu : ∑ j, u j • Pi.basisFun ℝ J j = u := by
    simpa only [Pi.basisFun_repr] using (Pi.basisFun ℝ J).sum_repr u
  simp only [mixedEq, map_sum, map_mul, eval_rename]
  change (∑ j, u j * eval (x ∘ ord) (F (Pi.basisFun ℝ J j))) = eval (x ∘ ord) (F u)
  conv_rhs => rw [← hu, map_sum, map_sum]
  simp only [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, eval_C]

private lemma mixedEq_degree (ord : τ → ν) (F : Vec J →ₗ[ℝ] MvPolynomial τ ℝ)
    (P : J → MvPolynomial σ ℝ) {d n : ℕ} (hP : ∀ j, (P j).totalDegree ≤ d)
    (hF : ∀ u, (F u).totalDegree ≤ n) : (mixedEq ord F P).totalDegree ≤ d+n :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul ..).trans <| Nat.add_le_add
    ((totalDegree_rename_le ..).trans (hP j)) ((totalDegree_rename_le ..).trans (hF _))

variable [Fintype I]

private def mixedWall (ord : τ → ν) (F : I → Vec J →ₗ[ℝ] MvPolynomial τ ℝ)
    (P : J → MvPolynomial σ ℝ) : MvPolynomial (σ ⊕ ν) ℝ :=
  let G := fun r => mixedEq ord (F r) P
  G ⬝ᵥ G

private lemma eval_mixedWall (ord : τ → ν) (F : I → Vec J →ₗ[ℝ] MvPolynomial τ ℝ)
    (P : J → MvPolynomial σ ℝ) (t : Vec σ) (x : Vec ν) :
    eval (Sum.elim t x) (mixedWall ord F P) =
      eval (x ∘ ord) ((fun r => F r (eval t ∘ P)) ⬝ᵥ fun r => F r (eval t ∘ P)) := by
  simp only [mixedWall, dotProduct, map_sum, map_mul, eval_mixedEq]

private lemma mixedWall_degree (ord : τ → ν) (F : I → Vec J →ₗ[ℝ] MvPolynomial τ ℝ)
    (P : J → MvPolynomial σ ℝ) {d n : ℕ} (hP : ∀ j, (P j).totalDegree ≤ d)
    (hF : ∀ r u, (F r u).totalDegree ≤ n) : (mixedWall ord F P).totalDegree ≤ 2*(d+n) := by
  rw [two_mul]
  exact totalDegree_finsetSum_le fun r _ => (totalDegree_mul ..).trans <| Nat.add_le_add
    (mixedEq_degree ord (F r) P hP (hF r)) (mixedEq_degree ord (F r) P hP (hF r))

end Interpolation

variable {σ : Type*}

/-- Joint blue wall after arbitrary polynomial substitutions in all endpoint slots. The
variables `σ` of those polynomials and the `Fin (A+B-1)` chart variables are disjoint. -/
def blueWallSubst (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (P : LabelVar A (B-A) → MvPolynomial σ ℝ) : MvPolynomial (σ ⊕ Fin (A+B-1)) ℝ :=
  mixedWall (chartOrder hA hAB K.pivot)
    (fun r => (bluePolyLin K r).comp (labelCoords A (B-A)).symm.toLinearMap) P

/-- Joint red wall with the same variable convention as `blueWallSubst`. -/
def redWallSubst (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (P : LabelVar A (B-A) → MvPolynomial σ ℝ) : MvPolynomial (σ ⊕ Fin (A+B-1)) ℝ :=
  mixedWall (chartOrder hA hAB K.pivot)
    (fun r => (redPolyLin K r).comp (labelCoords A (B-A)).symm.toLinearMap) P

@[simp] theorem eval_blueWallSubst (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (P : LabelVar A (B-A) → MvPolynomial σ ℝ) (t : Vec σ) (x : Vec (Fin (A+B-1))) :
    eval (Sum.elim t x) (blueWallSubst hA hAB K P) =
      eval x (blueWall hA hAB K ((labelCoords A (B-A)).symm (eval t ∘ P))) := by
  simp only [blueWallSubst, eval_mixedWall, LinearMap.comp_apply, LinearEquiv.coe_coe,
    bluePolyLin_apply, blueWall, eval_rename]

@[simp] theorem eval_redWallSubst (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (P : LabelVar A (B-A) → MvPolynomial σ ℝ) (t : Vec σ) (x : Vec (Fin (A+B-1))) :
    eval (Sum.elim t x) (redWallSubst hA hAB K P) =
      eval x (redWall hA hAB K ((labelCoords A (B-A)).symm (eval t ∘ P))) := by
  simp only [redWallSubst, eval_mixedWall, LinearMap.comp_apply, LinearEquiv.coe_coe,
    redPolyLin_apply, redWall, eval_rename]

theorem blueWallSubst_degree (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (P : LabelVar A (B-A) → MvPolynomial σ ℝ) {d : ℕ} (hP : ∀ j, (P j).totalDegree ≤ d) :
    (blueWallSubst hA hAB K P).totalDegree ≤ 2*(d+4) :=
  mixedWall_degree _ _ P hP (fun r u => by simpa using bluePoly_degree K ((labelCoords _ _).symm u) r)

theorem redWallSubst_degree (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (P : LabelVar A (B-A) → MvPolynomial σ ℝ) {d : ℕ} (hP : ∀ j, (P j).totalDegree ≤ d) :
    (redWallSubst hA hAB K P).totalDegree ≤ 2*(d+6) :=
  mixedWall_degree _ _ P hP (fun r u => by simpa using redPoly_degree K ((labelCoords _ _).symm u) r)

/-- One blue polynomial in the endpoint coordinates themselves and the chart coordinates. -/
def jointBlueWall (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) :
    MvPolynomial (LabelVar A (B-A) ⊕ Fin (A+B-1)) ℝ := blueWallSubst hA hAB K X

/-- One red polynomial in the endpoint coordinates themselves and the chart coordinates. -/
def jointRedWall (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) :
    MvPolynomial (LabelVar A (B-A) ⊕ Fin (A+B-1)) ℝ := redWallSubst hA hAB K X

@[simp] theorem eval_jointBlueWall (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (b : ZLabel A (B-A)) (x : Vec (Fin (A+B-1))) :
    eval (Sum.elim (labelCoords A _ b) x) (jointBlueWall hA hAB K) = eval x (blueWall hA hAB K b) := by
  simp [jointBlueWall, Function.comp_def]

@[simp] theorem eval_jointRedWall (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (q : ZLabel A (B-A)) (x : Vec (Fin (A+B-1))) :
    eval (Sum.elim (labelCoords A _ q) x) (jointRedWall hA hAB K) = eval x (redWall hA hAB K q) := by
  simp [jointRedWall, Function.comp_def]

theorem jointBlueWall_degree (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) :
    (jointBlueWall hA hAB K).totalDegree ≤ 10 :=
  blueWallSubst_degree hA hAB K X (d := 1) (fun j => (totalDegree_X j).le)

theorem jointRedWall_degree (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) :
    (jointRedWall hA hAB K).totalDegree ≤ 14 :=
  redWallSubst_degree hA hAB K X (d := 1) (fun j => (totalDegree_X j).le)

/-- Evaluate on an arbitrary unsplit joint tuple (e.g. a family variable for QE). -/
theorem eval_jointBlueWall_at (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (u : Vec (LabelVar A (B-A) ⊕ Fin (A+B-1))) : eval u (jointBlueWall hA hAB K) =
      eval (u ∘ Sum.inr) (blueWall hA hAB K ((labelCoords A _).symm (u ∘ Sum.inl))) := by
  simpa only [LinearEquiv.apply_symm_apply, Sum.elim_comp_inl_inr] using
    eval_jointBlueWall hA hAB K ((labelCoords A _).symm (u ∘ Sum.inl)) (u ∘ Sum.inr)

theorem eval_jointRedWall_at (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (u : Vec (LabelVar A (B-A) ⊕ Fin (A+B-1))) : eval u (jointRedWall hA hAB K) =
      eval (u ∘ Sum.inr) (redWall hA hAB K ((labelCoords A _).symm (u ∘ Sum.inl))) := by
  simpa only [LinearEquiv.apply_symm_apply, Sum.elim_comp_inl_inr] using
    eval_jointRedWall hA hAB K ((labelCoords A _).symm (u ∘ Sum.inl)) (u ∘ Sum.inr)

private lemma eval_bindPair {J H : Type*} (P : J → MvPolynomial σ ℝ) (V : H → MvPolynomial σ ℝ)
    (f : MvPolynomial (J ⊕ H) ℝ) (t : Vec σ) : eval t (bind₁ (Sum.elim P V) f) =
      eval (Sum.elim (eval t ∘ P) (eval t ∘ V)) f := by
  have he : eval t ∘ Sum.elim P V = Sum.elim (eval t ∘ P) (eval t ∘ V) := by
    funext j; cases j <;> rfl
  rw [← he]; exact eval₂Hom_bind₁ (RingHom.id ℝ) t (Sum.elim P V) f

/-- The polynomial readout really is simultaneous substitution in the direct joint wall. -/
theorem blueWallSubst_eq_bind₁ (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (P : LabelVar A (B-A) → MvPolynomial σ ℝ) : blueWallSubst hA hAB K P =
      bind₁ (Sum.elim (rename Sum.inl ∘ P) (X ∘ Sum.inr)) (jointBlueWall hA hAB K) := by
  apply MvPolynomial.funext; intro u
  conv_lhs => rw [← Sum.elim_comp_inl_inr u, eval_blueWallSubst]
  rw [eval_bindPair, eval_jointBlueWall_at]
  simp only [Function.comp_def, eval_X, eval_rename, Sum.elim_inr, Sum.elim_inl]

theorem redWallSubst_eq_bind₁ (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (P : LabelVar A (B-A) → MvPolynomial σ ℝ) : redWallSubst hA hAB K P =
      bind₁ (Sum.elim (rename Sum.inl ∘ P) (X ∘ Sum.inr)) (jointRedWall hA hAB K) := by
  apply MvPolynomial.funext; intro u
  conv_lhs => rw [← Sum.elim_comp_inl_inr u, eval_redWallSubst]
  rw [eval_bindPair, eval_jointRedWall_at]
  simp only [Function.comp_def, eval_X, eval_rename, Sum.elim_inr, Sum.elim_inl]

/-- Fixing the endpoint gives the very same polynomial in the witness variables. -/
theorem specialize_jointBlueWall (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (b : ZLabel A (B-A)) :
    bind₁ (Sum.elim (C ∘ labelCoords A _ b) X) (jointBlueWall hA hAB K) = blueWall hA hAB K b := by
  apply MvPolynomial.funext; intro x
  simp only [eval_bindPair, Function.comp_def, eval_X, eval_C, eval_jointBlueWall]

theorem specialize_jointRedWall (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (q : ZLabel A (B-A)) :
    bind₁ (Sum.elim (C ∘ labelCoords A _ q) X) (jointRedWall hA hAB K) = redWall hA hAB K q := by
  apply MvPolynomial.funext; intro x
  simp only [eval_bindPair, Function.comp_def, eval_X, eval_C, eval_jointRedWall]

/-- Incidence using only the two joint families, without any specialized polynomial as input. -/
theorem flag_iff_jointWalls (hA : 2 ≤ A) (hAB : A ≤ B) {q b : ZLabel A (B-A)}
    (hcert : q.1 ⬝ᵥ q.1 ≤ q.2.1 ⬝ᵥ q.2.1)
    (hn : b.1 ⬝ᵥ b.1 = b.2.1 ⬝ᵥ b.2.1 + b.2.2 ⬝ᵥ b.2.2) (hx : b.1 ≠ 0) :
    b.1 ⬝ᵥ q.1 = b.2.1 ⬝ᵥ q.2.1 + b.2.2 ⬝ᵥ q.2.2 ↔
      ∃ K : ChartKey A, ∃ x : Vec (Fin (A+B-1)),
        eval (Sum.elim (labelCoords A _ b) x) (jointBlueWall hA hAB K) = 0 ∧
        eval (Sum.elim (labelCoords A _ q) x) (jointRedWall hA hAB K) = 0 := by
  simpa only [eval_jointBlueWall, eval_jointRedWall] using flag_iff_walls hA hAB hcert hn hx

section Readout

variable {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]

/-- The slots of `offset + L w` as degree-one polynomials in the raw basis coordinates of `w`.
Use `Pi.basisFun ℝ ι` for an input tuple `ι → ℝ` and `offset = 0` for a linear readout. -/
def affineLabelPolys (e : Module.Basis ι ℝ W) (L : W →ₗ[ℝ] ZLabel A k) (offset : ZLabel A k)
    (r : LabelVar A k) : MvPolynomial ι ℝ :=
  C (labelCoords A k offset r) + ∑ i, X i * C (labelCoords A k (L (e i)) r)

theorem eval_affineLabelPolys (e : Module.Basis ι ℝ W) (L : W →ₗ[ℝ] ZLabel A k)
    (offset : ZLabel A k) (t : Vec ι) : eval t ∘ affineLabelPolys e L offset =
      labelCoords A k (offset + L (e.equivFun.symm t)) := by
  funext r
  simp [affineLabelPolys, Function.comp_apply, Module.Basis.equivFun_symm_apply,
    map_sum, Finset.sum_apply, smul_eq_mul]

theorem affineLabelPolys_degree (e : Module.Basis ι ℝ W) (L : W →ₗ[ℝ] ZLabel A k)
    (offset : ZLabel A k) (r : LabelVar A k) : (affineLabelPolys e L offset r).totalDegree ≤ 1 :=
  (totalDegree_add ..).trans (max_le (by simp) (totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul ..).trans (by simp)))

/-- Joint blue wall in raw coordinates for an affine or linear readout of normalized labels. -/
def blueWallAffine (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (e : Module.Basis ι ℝ W)
    (L : W →ₗ[ℝ] ZLabel A (B-A)) (offset : ZLabel A (B-A)) : MvPolynomial (ι ⊕ Fin (A+B-1)) ℝ :=
  blueWallSubst hA hAB K (affineLabelPolys e L offset)

/-- Joint red wall in raw coordinates for an affine or linear readout of normalized labels. -/
def redWallAffine (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (e : Module.Basis ι ℝ W)
    (L : W →ₗ[ℝ] ZLabel A (B-A)) (offset : ZLabel A (B-A)) : MvPolynomial (ι ⊕ Fin (A+B-1)) ℝ :=
  redWallSubst hA hAB K (affineLabelPolys e L offset)

@[simp] theorem eval_blueWallAffine (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (e : Module.Basis ι ℝ W) (L : W →ₗ[ℝ] ZLabel A (B-A)) (offset : ZLabel A (B-A))
    (t : Vec ι) (x : Vec (Fin (A+B-1))) : eval (Sum.elim t x) (blueWallAffine hA hAB K e L offset) =
      eval x (blueWall hA hAB K (offset + L (e.equivFun.symm t))) := by
  rw [blueWallAffine, eval_blueWallSubst, eval_affineLabelPolys, LinearEquiv.symm_apply_apply]

@[simp] theorem eval_redWallAffine (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (e : Module.Basis ι ℝ W) (L : W →ₗ[ℝ] ZLabel A (B-A)) (offset : ZLabel A (B-A))
    (t : Vec ι) (x : Vec (Fin (A+B-1))) : eval (Sum.elim t x) (redWallAffine hA hAB K e L offset) =
      eval x (redWall hA hAB K (offset + L (e.equivFun.symm t))) := by
  rw [redWallAffine, eval_redWallSubst, eval_affineLabelPolys, LinearEquiv.symm_apply_apply]

theorem blueWallAffine_degree (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (e : Module.Basis ι ℝ W)
    (L : W →ₗ[ℝ] ZLabel A (B-A)) (offset : ZLabel A (B-A)) :
    (blueWallAffine hA hAB K e L offset).totalDegree ≤ 10 :=
  blueWallSubst_degree hA hAB K _ (affineLabelPolys_degree e L offset)

theorem redWallAffine_degree (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (e : Module.Basis ι ℝ W)
    (L : W →ₗ[ℝ] ZLabel A (B-A)) (offset : ZLabel A (B-A)) :
    (redWallAffine hA hAB K e L offset).totalDegree ≤ 14 :=
  redWallSubst_degree hA hAB K _ (affineLabelPolys_degree e L offset)

end Readout
end
end Erdos1083.ZoneChart
