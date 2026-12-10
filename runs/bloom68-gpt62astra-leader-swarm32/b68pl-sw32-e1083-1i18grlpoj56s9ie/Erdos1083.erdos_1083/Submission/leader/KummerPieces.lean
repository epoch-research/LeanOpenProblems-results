import FormalConjecturesUtil

/-!
# Residue pieces for coordinate power maps

Given positive integers `w i`, separate a polynomial into its residue classes
of exponents modulo `w i`. This turns ordinary-degree data upstairs into
weighted-degree data downstairs, including vanishing on full fibers.
-/

namespace Erdos1083.KummerPieces
noncomputable section
open MvPolynomial
open scoped Classical
variable {σ K : Type*} [Fintype σ] [CommSemiring K]

/-- The exponent homomorphism `m i ↦ w i * m i` for each coordinate. -/
def raiseExp (w : σ → ℕ) : (σ →₀ ℕ) →+ (σ →₀ ℕ) where
  toFun m := Finsupp.equivFunOnFinite.symm (fun i => w i * m i)
  map_zero' := by ext; exact Nat.mul_zero _
  map_add' m n := by ext; exact Nat.mul_add _ _ _

@[simp] theorem raiseExp_apply (w : σ → ℕ) (m : σ →₀ ℕ) (i : σ) :
    raiseExp w m i = w i * m i := rfl

/-- Pullback by the map `z ↦ (z i ^ w i)_i`. -/
def lift (w : σ → ℕ) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  AddMonoidAlgebra.mapDomainAlgHom K K (raiseExp w)

@[simp] theorem lift_monomial (w : σ → ℕ) (m : σ →₀ ℕ) (c : K) :
    lift w (monomial m c) = monomial (raiseExp w m) c :=
  AddMonoidAlgebra.mapDomain_single

@[simp] theorem eval_lift (w : σ → ℕ) (z : σ → K) (f : MvPolynomial σ K) :
    eval z (lift w f) = eval (fun i => z i ^ w i) f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial m c =>
    rw [lift_monomial, eval_monomial, eval_monomial]
    rw [Finsupp.prod_fintype (raiseExp w m) (fun i k => z i ^ k) (fun i => pow_zero _),
      Finsupp.prod_fintype m (fun i k => (z i ^ w i) ^ k) (fun i => pow_zero _)]
    simp [pow_mul]

/-- Coordinatewise integer quotients of exponents; this is not additive. -/
def contract (w : σ → ℕ) (m : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m i / w i)

/-- Residue classes indexing the Kummer pieces. -/
abbrev Index (w : σ → ℕ) := (i : σ) → Fin (w i)

/-- Coordinatewise remainders. -/
def residue (w : σ → ℕ) (hw : ∀ i, 0 < w i) (m : σ →₀ ℕ) : Index w :=
  fun i => ⟨m i % w i, Nat.mod_lt _ (hw i)⟩

/-- The bounded exponent vector represented by an index. -/
def pad {w : σ → ℕ} (e : Index w) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (e i).val)

@[simp] theorem pad_apply {w : σ → ℕ} (e : Index w) (i : σ) : pad e i = e i := rfl

@[simp] theorem pad_residue_add (w : σ → ℕ) (hw : ∀ i, 0 < w i) (m : σ →₀ ℕ) :
    pad (residue w hw m) + raiseExp w (contract w m) = m := by
  ext i
  exact Nat.mod_add_div _ _

/-- The `e`-residue portion, with its monomial factor removed and remaining
exponents divided by `w`. This polynomial has the *downstairs* variables. -/
def piece (w : σ → ℕ) (hw : ∀ i, 0 < w i) (e : Index w) (f : MvPolynomial σ K) :
    MvPolynomial σ K :=
  ∑ m ∈ f.support, if residue w hw m = e then monomial (contract w m) (coeff m f) else 0

/-- Reconstruction by multiplying each lifted downstairs piece by its residual monomial. -/
theorem reconstruct (w : σ → ℕ) (hw : ∀ i, 0 < w i) (f : MvPolynomial σ K) :
    ∑ e : Index w, monomial (pad e) 1 * lift w (piece w hw e f) = f := by
  classical
  simp_rw [piece, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [f.as_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp [apply_ite (lift w), mul_ite, monomial_mul]

/-- The ordinary degree upstairs pays the weighted degree downstairs, including
the cost of the residual monomial. -/
theorem piece_weight_le (w : σ → ℕ) (hw : ∀ i, 0 < w i) (e : Index w)
    (f : MvPolynomial σ K) {m : σ →₀ ℕ} (hm : m ∈ (piece w hw e f).support) :
    (∑ i, (e i).val) + ∑ i, w i * m i ≤ f.totalDegree := by
  classical
  unfold piece at hm
  obtain ⟨k, hk, hkm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  split at hkm
  next h =>
    subst e
    have hcm : contract w k = m := by
      by_contra hn
      simp [support_monomial, Ne.symm hn, MvPolynomial.mem_support_iff.mp hk] at hkm
    subst m
    rw [← Finset.sum_add_distrib]
    change (∑ i, (k i % w i + w i * (k i / w i))) ≤ f.totalDegree
    simp only [Nat.mod_add_div]
    exact (Finsupp.sum_fintype k (fun _ n => n) (by simp)).symm ▸ MvPolynomial.le_totalDegree hk
  next => simp at hkm

private lemma pad_injective (w : σ → ℕ) : Function.Injective (pad (w := w)) := by
  intro a b h
  funext i
  apply Fin.ext
  exact congrArg (fun m : σ →₀ ℕ => m i) h

/-- Polynomial recording the values of all the residue pieces above the base point `y`. -/
def fiberPolynomial (w : σ → ℕ) (hw : ∀ i, 0 < w i) (y : σ → K) (f : MvPolynomial σ K) :
    MvPolynomial σ K :=
  ∑ e : Index w, monomial (pad e) (eval y (piece w hw e f))

@[simp] theorem fiberPolynomial_coeff (w : σ → ℕ) (hw : ∀ i, 0 < w i) (y : σ → K)
    (f : MvPolynomial σ K) (e : Index w) :
    coeff (pad e) (fiberPolynomial w hw y f) = eval y (piece w hw e f) := by
  classical
  simp [fiberPolynomial, coeff_sum, coeff_monomial, (pad_injective w).eq_iff]

theorem fiberPolynomial_eval (w : σ → ℕ) (hw : ∀ i, 0 < w i) {y z : σ → K}
    (hz : ∀ i, z i ^ w i = y i) (f : MvPolynomial σ K) :
    eval z (fiberPolynomial w hw y f) = eval z f := by
  classical
  conv_rhs => rw [← reconstruct w hw f]
  simp [fiberPolynomial, eval_monomial, hz, mul_comm]

theorem fiberPolynomial_degreeOf_lt (w : σ → ℕ) (hw : ∀ i, 0 < w i) (y : σ → K)
    (f : MvPolynomial σ K) (i : σ) : degreeOf i (fiberPolynomial w hw y f) < w i := by
  classical
  apply Nat.lt_of_le_pred (hw i)
  apply degreeOf_le_iff.mpr
  intro m hm
  unfold fiberPolynomial at hm
  obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  by_cases h : eval y (piece w hw e f) = 0
  · simp [h] at he
  · have heq : m = pad e := by simpa [support_monomial, h] using he
    subst m
    exact Nat.le_pred_of_lt (e i).isLt

section Field
variable {k : Type*} [Field k]

/-- Over a full fiber of the coordinate power map (one with all its distinct
roots present), vanishing upstairs is equivalent to simultaneous vanishing of
the residue pieces downstairs. -/
theorem vanishes_on_fiber_iff (w : σ → ℕ) (hw : ∀ i, 0 < w i) (y : σ → k)
    (S : σ → Finset k) (hsize : ∀ i, w i ≤ (S i).card)
    (hpow : ∀ i, ∀ z ∈ S i, z ^ w i = y i) (f : MvPolynomial σ k) :
    (∀ z : σ → k, (∀ i, z i ∈ S i) → eval z f = 0) ↔
      ∀ e : Index w, eval y (piece w hw e f) = 0 := by
  classical
  constructor
  · intro h e
    have hzero : fiberPolynomial w hw y f = 0 :=
      MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ S
        (fun i => (fiberPolynomial_degreeOf_lt w hw y f i).trans_le (hsize i))
        (fun z hz => (fiberPolynomial_eval w hw (fun i => hpow i (z i) (hz i)) f).trans (h z hz))
    rw [← fiberPolynomial_coeff w hw y f e, hzero, coeff_zero]
  · intro h z hz
    rw [← fiberPolynomial_eval w hw (fun i => hpow i (z i) (hz i)) f]
    simp [fiberPolynomial, h]

/-- The descent theorem on the étale torus of an algebraically closed field
of characteristic zero. -/
theorem eval_piece_iff [IsAlgClosed k] [CharZero k]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (y : σ → k) (hy : ∀ i, y i ≠ 0)
    (f : MvPolynomial σ k) :
    (∀ z : σ → k, (∀ i, z i ^ w i = y i) → eval z f = 0) ↔
      ∀ e : Index w, eval y (piece w hw e f) = 0 := by
  classical
  let S (i : σ) := Polynomial.nthRootsFinset (w i) (y i)
  have hs (i : σ) : (S i).card = w i := by
    have : NeZero ((w i : ℕ) : k) := ⟨Nat.cast_ne_zero.mpr (hw i).ne'⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (w i)
    unfold S Polynomial.nthRootsFinset
    rw [← Multiset.toFinset_eq (hζ.nthRoots_nodup (hy i)), Finset.card_mk,
      hζ.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq (y i) (hw i))]
  simpa [S, Polynomial.mem_nthRootsFinset (hw _) _] using
    vanishes_on_fiber_iff w hw y S (fun i => (hs i).ge)
      (fun i z hz => (Polynomial.mem_nthRootsFinset (hw i) (y i)).mp hz) f

end Field
end
end Erdos1083.KummerPieces

#print axioms Erdos1083.KummerPieces.reconstruct
#print axioms Erdos1083.KummerPieces.piece_weight_le
#print axioms Erdos1083.KummerPieces.eval_piece_iff
