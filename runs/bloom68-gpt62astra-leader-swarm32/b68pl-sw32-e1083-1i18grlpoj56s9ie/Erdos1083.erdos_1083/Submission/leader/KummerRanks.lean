import Submission.KummerPieces

/-! # Exact filtered interpolation ranks under coordinate power maps -/

namespace Erdos1083.KummerPieces
noncomputable section
open MvPolynomial Module
open scoped Classical
variable {σ k : Type*} [Fintype σ] [Field k]

/-- Coordinatewise power map. -/
def powerMap (w : σ → ℕ) (z : σ → k) : σ → k := fun i => z i ^ w i

/-- Evaluation on an arbitrary point set (not required to be finite). -/
def evalSet (Y : Set (σ → k)) : MvPolynomial σ k →ₐ[k] (Y → k) :=
  AlgHom.pi (fun y : Y => MvPolynomial.aeval (y.val : σ → k))

omit [Fintype σ] in
@[simp] theorem evalSet_apply (Y : Set (σ → k)) (f : MvPolynomial σ k) (y : Y) :
    evalSet Y f y = eval (y.val : σ → k) f := by
  change aeval (y.val : σ → k) f = _
  rfl

/-- An exponent limit with weights `w` and a fixed budget `b` already spent. -/
def weightedSpace (w : σ → ℕ) (b D : ℕ) : Submodule k (MvPolynomial σ k) :=
  restrictSupport k {m | b + ∑ i, w i * m i ≤ D}

theorem weightedSpace_le (w : σ → ℕ) (hw : ∀ i, 0 < w i) (b D : ℕ) :
    weightedSpace (k:=k) w b D ≤ restrictTotalDegree σ k D := by
  apply restrictSupport_mono
  intro m hm
  change b + ∑ i, w i * m i ≤ D at hm
  change m.sum (fun _ n => n) ≤ D
  rw [Finsupp.sum_fintype m _ (by simp)]
  exact (Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_left (m i) (hw i)).trans (by omega)

/-- Weighted evaluation space on `Y` using overall bound `D` and reserved budget `b`. -/
def weightedValues (Y : Set (σ → k)) (w : σ → ℕ) (b D : ℕ) : Submodule k (Y → k) :=
  (weightedSpace w b D).map (evalSet Y).toLinearMap

/-- Ordinary filtered evaluation space. -/
def ordinaryValues (Y : Set (σ → k)) (D : ℕ) : Submodule k (Y → k) :=
  (restrictTotalDegree σ k D).map (evalSet Y).toLinearMap

instance (Y : Set (σ → k)) (D : ℕ) : FiniteDimensional k (ordinaryValues Y D) := by
  unfold ordinaryValues; infer_instance

theorem finite_weightedValues (Y : Set (σ → k)) (w : σ → ℕ) (hw : ∀ i, 0 < w i) (b D : ℕ) :
    FiniteDimensional k (weightedValues Y w b D) :=
  Submodule.finiteDimensional_of_le (S₂ := ordinaryValues Y D)
    (Submodule.map_mono (weightedSpace_le w hw b D))

/-- Total norm of a residual exponent. -/
def spent {w : σ → ℕ} (e : Index w) : ℕ := ∑ i, (e i).val

theorem piece_mem_weighted {w : σ → ℕ} (hw : ∀ i, 0 < w i) (D : ℕ) (e : Index w)
    {f : MvPolynomial σ k} (hf : f.totalDegree ≤ D) :
    piece w hw e f ∈ weightedSpace w (spent e) D :=
  fun _ hm => (piece_weight_le w hw e f hm).trans hf

theorem residual_lift_mem {w : σ → ℕ} (D : ℕ) (e : Index w) {f : MvPolynomial σ k}
    (hf : f ∈ weightedSpace w (spent e) D) :
    monomial (pad e) 1 * lift w f ∈ restrictTotalDegree σ k D := by
  classical
  rw [f.as_sum]
  rw [map_sum, Finset.mul_sum]
  apply Submodule.sum_mem
  intro m hm
  rw [lift_monomial, monomial_mul, restrictTotalDegree, monomial_mem_restrictSupport]
  left
  change (pad e + raiseExp w m).sum (fun _ n => n) ≤ D
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Finsupp.add_apply, pad_apply, raiseExp_apply, Finset.sum_add_distrib]
  exact hf hm

/-- Distinct bounded residue monomials stay independent on a full fiber. -/
theorem independent_residues [IsAlgClosed k] [CharZero k]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (y : σ → k) (hy : ∀ i, y i ≠ 0)
    (c : Index w → k) (hc : ∀ z : σ → k, powerMap w z = y →
      (∑ e : Index w, eval z (monomial (pad e) (1 : k)) * c e) = 0) :
    ∀ e, c e = 0 := by
  classical
  let P : MvPolynomial σ k := ∑ e : Index w, monomial (pad e) (c e)
  let S (i : σ) := Polynomial.nthRootsFinset (w i) (y i)
  have hs (i : σ) : (S i).card = w i := by
    have : NeZero ((w i : ℕ) : k) := ⟨Nat.cast_ne_zero.mpr (hw i).ne'⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (w i)
    unfold S Polynomial.nthRootsFinset
    rw [Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup (hy i)),
      hζ.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq (y i) (hw i))]
  have hz : P = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P S
    · intro i
      rw [hs]
      apply Nat.lt_of_le_pred (hw i)
      apply degreeOf_le_iff.mpr
      intro m hm
      obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum (f := fun e : Index w => monomial (pad e) (c e)) hm)
      by_cases h : c e = 0
      · simp [h] at he
      · have heq : m = pad e := by simpa [support_monomial, h] using he
        subst m
        exact Nat.le_pred_of_lt (e i).isLt
    · intro z hmem
      have hyz : powerMap w z = y := by
        funext i
        change z i ^ w i = y i
        exact (Polynomial.mem_nthRootsFinset (x := z i) (hw i) (y i)).mp (hmem i)
      simpa [P, eval_monomial, mul_comm] using hc z hyz
  have hi : Function.Injective (pad (w:=w)) := by
    intro a b he; funext i; apply Fin.ext; exact congrArg (fun t : σ →₀ ℕ => t i) he
  intro e
  have h := congrArg (coeff (pad e)) hz
  simpa [P, coeff_sum, coeff_monomial, hi.eq_iff] using h

/-- Put all residue pieces into a single function upstairs. -/
def synthesis (Y : Set (σ → k)) (w : σ → ℕ) (D : ℕ) :
    ((e : Index w) → weightedValues Y w (spent e) D) →ₗ[k] ((powerMap w ⁻¹' Y) → k) where
  toFun v z := ∑ e : Index w, eval z.val (monomial (pad e) 1) * (v e).val ⟨powerMap w z.val, z.property⟩
  map_add' _ _ := by ext z; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by ext z; simp [Finset.mul_sum, mul_left_comm]

theorem range_synthesis_eq (Y : Set (σ → k)) (w : σ → ℕ) (hw : ∀ i, 0 < w i) (D : ℕ) :
    (synthesis Y w D).range = ordinaryValues (powerMap w ⁻¹' Y) D := by
  classical
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hf (e : Index w) : ∃ p ∈ weightedSpace w (spent e) D, evalSet Y p = (v e).val := (v e).property
    choose p hp hv using hf
    refine ⟨∑ e, monomial (pad e) 1 * lift w (p e),
      Submodule.sum_mem _ (fun e _ => residual_lift_mem D e (hp e)), ?_⟩
    funext z
    change eval z.val _ = _
    simp [synthesis, ← hv]
    rfl
  · rintro _ ⟨f, hf, rfl⟩
    have hdeg := (mem_restrictTotalDegree _ _ _).mp hf
    let v (e : Index w) : weightedValues Y w (spent e) D :=
      ⟨evalSet Y (piece w hw e f), ⟨_, piece_mem_weighted hw D e hdeg, rfl⟩⟩
    refine ⟨v, ?_⟩
    funext z
    change _ = eval z.val f
    conv_rhs => rw [← reconstruct w hw f]
    simp [synthesis, v]
    rfl

theorem synthesis_injective [IsAlgClosed k] [CharZero k]
    (Y : Set (σ → k)) (w : σ → ℕ) (hw : ∀ i, 0 < w i) (hY : ∀ y ∈ Y, ∀ i, y i ≠ 0) (D : ℕ) :
    Function.Injective (synthesis Y w D) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  funext e
  apply Subtype.ext
  funext y
  apply independent_residues w hw y.val (hY y.val y.property) (fun e => (v e).val y) _ e
  intro z hz
  have hz' : z ∈ powerMap w ⁻¹' Y := by change powerMap w z ∈ Y; rw [hz]; exact y.property
  have heq : (⟨powerMap w z, hz'⟩ : Y) = y := Subtype.ext hz
  have H := congrFun hv (⟨z, hz'⟩ : powerMap w ⁻¹' Y)
  simpa [synthesis, heq] using H

/-- Exact identity of ordinary upstairs and weighted downstairs filtered Hilbert
functions on any torus subset; no dimension or irreducibility conditions. -/
theorem finrank_lift_eq_sum [IsAlgClosed k] [CharZero k]
    (Y : Set (σ → k)) (w : σ → ℕ) (hw : ∀ i, 0 < w i) (hY : ∀ y ∈ Y, ∀ i, y i ≠ 0) (D : ℕ) :
    finrank k (ordinaryValues (powerMap w ⁻¹' Y) D) =
      ∑ e : Index w, finrank k (weightedValues Y w (spent e) D) := by
  classical
  have (e : Index w) : FiniteDimensional k (weightedValues Y w (spent e) D) :=
    finite_weightedValues _ _ hw _ _
  rw [← range_synthesis_eq Y w hw, ← Module.finrank_pi_fintype k]
  exact (LinearEquiv.ofInjective _ (synthesis_injective Y w hw hY D)).finrank_eq.symm

/-- Upper half of the filtered Hilbert comparison. -/
theorem finrank_lift_le (Y : Set (σ → k)) (w : σ → ℕ) (hw : ∀ i, 0 < w i) (D : ℕ) :
    finrank k (ordinaryValues (powerMap w ⁻¹' Y) D) ≤
      (∏ i, w i) * finrank k (weightedValues Y w 0 D) := by
  classical
  have (e : Index w) : FiniteDimensional k (weightedValues Y w (spent e) D) :=
    finite_weightedValues _ _ hw _ _
  have : FiniteDimensional k (weightedValues Y w 0 D) := finite_weightedValues _ _ hw _ _
  rw [← range_synthesis_eq Y w hw]
  apply (synthesis Y w D).finrank_range_le.trans
  rw [finrank_pi_fintype]
  calc
    _ ≤ ∑ _ : Index w, finrank k (weightedValues Y w 0 D) := by
      apply Finset.sum_le_sum
      intro e _
      apply Submodule.finrank_mono
      apply Submodule.map_mono
      apply restrictSupport_mono
      intro m hm
      have : spent e + ∑ i, w i * m i ≤ D := hm
      change 0 + ∑ i, w i * m i ≤ D
      omega
    _ = _ := by simp [Index, Fintype.card_pi]

/-- Lower comparison, with the one-time cost of all residual exponents.
This is useful for preserving multiplicities under finite power maps. -/
theorem mul_finrank_weighted_le_lift [IsAlgClosed k] [CharZero k]
    (Y : Set (σ → k)) (w : σ → ℕ) (hw : ∀ i, 0 < w i) (hY : ∀ y ∈ Y, ∀ i, y i ≠ 0)
    (D : ℕ) : (∏ i, w i) * finrank k (weightedValues Y w 0 D) ≤
      finrank k (ordinaryValues (powerMap w ⁻¹' Y) (D + ∑ i, (w i - 1))) := by
  classical
  rw [finrank_lift_eq_sum _ _ hw hY]
  calc
    _ = ∑ _ : Index w, finrank k (weightedValues Y w 0 D) := by simp [Index, Fintype.card_pi]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro e _
      have : FiniteDimensional k (weightedValues Y w (spent e) (D + ∑ i, (w i - 1))) :=
        finite_weightedValues _ _ hw _ _
      apply Submodule.finrank_mono
      apply Submodule.map_mono
      apply restrictSupport_mono
      intro m hm
      have hs : spent e ≤ ∑ i, (w i - 1) := Finset.sum_le_sum fun i _ =>
        Nat.le_pred_of_lt (e i).isLt
      have hm' : 0 + ∑ i, w i * m i ≤ D := hm
      change spent e + ∑ i, w i * m i ≤ D + ∑ i, (w i - 1)
      omega

end
end Erdos1083.KummerPieces
