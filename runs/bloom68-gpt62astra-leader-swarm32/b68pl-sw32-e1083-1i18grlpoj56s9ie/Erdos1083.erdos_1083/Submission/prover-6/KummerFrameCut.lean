import Submission.DistanceEstimateImports

/-! # Kummer Frame Cut and its supporting estimates -/

section File_FiberRank31
/-  # Lower bound for polynomial-image Hilbert functions from independent generic-fiber jets -/
open MvPolynomial
namespace Erdos1083.FiberRank
noncomputable section
variable {K L A W σ τ ι : Type*} [Field K] [Field L] [Algebra K L]
  [CommRing A] [Algebra K A] [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
lemma subst_totalDegree_le (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (f : MvPolynomial τ K) : ((MvPolynomial.aeval b) f).totalDegree ≤ f.totalDegree := by
  classical
  have mon (a : τ →₀ ℕ) (c : K) : ((aeval b) (monomial a c)).totalDegree ≤ a.sum (fun _ x => x) := by
    change ((bind₁ b) (monomial a c)).totalDegree ≤ _
    rw [bind₁_monomial]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (totalDegree_finsetProd _ _).trans
    exact Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans <| by
      have := Nat.mul_le_mul_left (a j) (hb j)
      simpa [mul_comm] using this
  conv_lhs => rw [as_sum f, map_sum]
  apply (totalDegree_finsetSum _ _).trans
  exact Finset.sup_le fun j hj => (mon j _).trans (le_totalDegree hj)
lemma eval_with_base (φ : MvPolynomial σ K →ₐ[K] A) (J : A →ₗ[K] W)
    (b : τ → MvPolynomial σ K) (u : τ → L)
    (hcomm : ∀ j x, J (φ (b j) * x) = u j • J x)
    (f : MvPolynomial τ K) (x : A) : J (φ (aeval b f) * x) = (aeval u f) • J x := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [← Algebra.smul_def, algebraMap_smul]
  | add f g hf hg => simp only [map_add, add_mul, hf, hg, add_smul]
  | mul_X f j hf =>
    simp only [map_mul, aeval_X]
    rw [mul_comm (φ _) (φ (b j)), mul_assoc, hcomm, hf, mul_smul, smul_comm]
theorem finrank_slice_lower [Finite σ] [Fintype ι] [Finite τ]
    (φ : MvPolynomial σ K →ₐ[K] A) (J : A →ₗ[K] W)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u)
    (hcomm : ∀ j x, J (φ (b j) * x) = u j • J x)
    (v : ι → MvPolynomial σ K) (s t : ℕ) (hv : ∀ i, (v i).totalDegree ≤ s)
    (hi : LinearIndependent L (fun i => J (φ (v i)))) :
    Fintype.card ι * Module.finrank K (restrictTotalDegree τ K t) ≤
      Module.finrank K ((restrictTotalDegree σ K (s+t)).map φ.toLinearMap) := by
  classical
  let F : (ι → restrictTotalDegree τ K t) →ₗ[K] A :=
    { toFun := fun p => ∑ i, φ (aeval b (p i).1) * φ (v i)
      map_add' := by intro p q; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c p; simp [Finset.smul_sum] }
  have hm (p : ι → restrictTotalDegree τ K t) :
      F p ∈ (restrictTotalDegree σ K (s+t)).map φ.toLinearMap := by
    change ∑ i, _ ∈ _
    apply Submodule.sum_mem
    intro i _
    refine ⟨(aeval b (p i).1) * v i, (mem_restrictTotalDegree _ _ _).mpr ?_, map_mul φ _ _⟩
    exact (totalDegree_mul _ _).trans <| by
      have h1 := (subst_totalDegree_le b hb (p i).1).trans ((mem_restrictTotalDegree _ _ _).mp (p i).2)
      exact (Nat.add_le_add h1 (hv i)).trans_eq (Nat.add_comm _ _)
  have hF : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    have hj := congrArg J hp
    change J (∑ i, φ (aeval b (p i).1) * φ (v i)) = J 0 at hj
    simp only [map_sum, map_zero, eval_with_base φ J b u hcomm] at hj
    funext i
    apply Subtype.ext
    change (p i).1 = 0
    exact (algebraicIndependent_iff_injective_aeval.mp hu) <|
      (Fintype.linearIndependent_iff.mp hi _ hj i).trans (map_zero (aeval u)).symm
  let F' := F.codRestrict ((restrictTotalDegree σ K (s+t)).map φ.toLinearMap) hm
  have hF' : Function.Injective F' := fun _ _ h => hF (congrArg Subtype.val h)
  simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
    LinearMap.finrank_le_finrank_of_injective hF'
private lemma some_sum_nat (e : Option τ →₀ ℕ) :
    (e.sum fun _ a => a) = e none + e.some.sum (fun _ a => a) :=
  Finsupp.sum_option_index _ _ (by simp) (by simp)
private def exponentsEquiv (τ : Type*) [DecidableEq τ] (t : ℕ) :
    {m : τ →₀ ℕ // m.sum (fun _ x => x) ≤ t} ≃ Sym (Option τ) t where
  toFun m :=
    ⟨(m.1.optionElim (t - m.1.sum (fun _ a => a))).toMultiset, by
      rw [Finsupp.card_toMultiset]
      change (m.1.optionElim (t - m.1.sum (fun _ a => a))).sum (fun _ a => a) = t
      rw [some_sum_nat, Finsupp.optionElim_apply_none, Finsupp.some_optionElim]
      exact Nat.sub_add_cancel m.2⟩
  invFun m := ⟨m.1.toFinsupp.some, by
    calc
      _ ≤ m.1.toFinsupp none + m.1.toFinsupp.some.sum (fun _ a => a) := Nat.le_add_left _ _
      _ = m.1.toFinsupp.sum (fun _ a => a) := (some_sum_nat _).symm
      _ = m.1.card := Multiset.toFinsupp_sum_eq _
      _ = t := m.2⟩
  left_inv m := by simp
  right_inv m := by
    apply Subtype.ext
    change (m.1.toFinsupp.some.optionElim (t - _)).toMultiset = m.1
    have ht : t = m.1.toFinsupp none + m.1.toFinsupp.some.sum (fun _ a => a) := by
      calc
        t = m.1.card := m.2.symm
        _ = m.1.toFinsupp.sum (fun _ a => a) := (Multiset.toFinsupp_sum_eq _).symm
        _ = _ := some_sum_nat _
    have hsl : t - m.1.toFinsupp.some.sum (fun _ a => a) = m.1.toFinsupp none := by omega
    rw [hsl, Finsupp.optionElim_some, Multiset.toFinsupp_toMultiset]
theorem finrank_restrictTotalDegree (K τ : Type*) [Field K] [Fintype τ] (t : ℕ) :
    Module.finrank K (restrictTotalDegree τ K t) = (Fintype.card τ + t).choose t := by
  classical
  let S : Set (τ →₀ ℕ) := {m | m.sum (fun _ a => a) ≤ t}
  let e : S ≃ Sym (Option τ) t := exponentsEquiv τ t
  let : Fintype S := Fintype.ofEquiv (Sym (Option τ) t) e.symm
  change Module.finrank K (restrictSupport K S) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport K S), Fintype.card_congr e,
    Sym.card_sym_eq_choose, Fintype.card_option, Nat.succ_add_sub_one]
theorem choose_slice_lower [Finite σ] [Fintype ι] [Fintype τ]
    (φ : MvPolynomial σ K →ₐ[K] A) (J : A →ₗ[K] W)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u)
    (hcomm : ∀ j x, J (φ (b j) * x) = u j • J x)
    (v : ι → MvPolynomial σ K) (s t : ℕ) (hv : ∀ i, (v i).totalDegree ≤ s)
    (hi : LinearIndependent L (fun i => J (φ (v i)))) :
    Fintype.card ι * (Fintype.card τ + t).choose t ≤
      Module.finrank K ((restrictTotalDegree σ K (s+t)).map φ.toLinearMap) := by
  rw [← finrank_restrictTotalDegree K τ]
  exact finrank_slice_lower φ J b hb u hu hcomm v s t hv hi
end
end Erdos1083.FiberRank
end File_FiberRank31

section File_KummerPieces
/-  # Residue pieces for coordinate power maps -/
namespace Erdos1083.KummerPieces
noncomputable section
open MvPolynomial
variable {σ K : Type*} [Fintype σ] [CommSemiring K]
def raiseExp (w : σ → ℕ) : (σ →₀ ℕ) →+ (σ →₀ ℕ) where
  toFun m := Finsupp.equivFunOnFinite.symm (fun i => w i * m i)
  map_zero' := by ext; exact Nat.mul_zero _
  map_add' m n := by ext; exact Nat.mul_add _ _ _
@[simp] theorem raiseExp_apply (w : σ → ℕ) (m : σ →₀ ℕ) (i : σ) :
    raiseExp w m i = w i * m i := rfl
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
def contract (w : σ → ℕ) (m : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m i / w i)
abbrev Index (w : σ → ℕ) := (i : σ) → Fin (w i)
def residue (w : σ → ℕ) (hw : ∀ i, 0 < w i) (m : σ →₀ ℕ) : Index w :=
  fun i => ⟨m i % w i, Nat.mod_lt _ (hw i)⟩
def pad {w : σ → ℕ} (e : Index w) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (e i).val)
@[simp] theorem pad_apply {w : σ → ℕ} (e : Index w) (i : σ) : pad e i = e i := rfl
@[simp] theorem pad_residue_add (w : σ → ℕ) (hw : ∀ i, 0 < w i) (m : σ →₀ ℕ) :
    pad (residue w hw m) + raiseExp w (contract w m) = m := by
  ext i
  exact Nat.mod_add_div _ _
def piece (w : σ → ℕ) (hw : ∀ i, 0 < w i) (e : Index w) (f : MvPolynomial σ K) :
    MvPolynomial σ K :=
  ∑ m ∈ f.support, if residue w hw m = e then monomial (contract w m) (coeff m f) else 0
open scoped Classical in
theorem reconstruct (w : σ → ℕ) (hw : ∀ i, 0 < w i) (f : MvPolynomial σ K) :
    ∑ e : Index w, monomial (pad e) 1 * lift w (piece w hw e f) = f := by
  classical
  simp_rw [piece, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [f.as_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp [apply_ite (lift w), mul_ite, monomial_mul]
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
open scoped Classical in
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
end Field
end
end Erdos1083.KummerPieces
end File_KummerPieces

section File_KummerRanks
/-  # Exact filtered interpolation ranks under coordinate power maps -/
namespace Erdos1083.KummerPieces
noncomputable section
open MvPolynomial Module
variable {σ k : Type*} [Fintype σ] [Field k]
def powerMap (w : σ → ℕ) (z : σ → k) : σ → k := fun i => z i ^ w i
def evalSet (Y : Set (σ → k)) : MvPolynomial σ k →ₐ[k] (Y → k) :=
  AlgHom.pi (fun y : Y => MvPolynomial.aeval (y.val : σ → k))
omit [Fintype σ] in
@[simp] theorem evalSet_apply (Y : Set (σ → k)) (f : MvPolynomial σ k) (y : Y) :
    evalSet Y f y = eval (y.val : σ → k) f := by
  change aeval (y.val : σ → k) f = _
  rfl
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
def weightedValues (Y : Set (σ → k)) (w : σ → ℕ) (b D : ℕ) : Submodule k (Y → k) :=
  (weightedSpace w b D).map (evalSet Y).toLinearMap
def ordinaryValues (Y : Set (σ → k)) (D : ℕ) : Submodule k (Y → k) :=
  (restrictTotalDegree σ k D).map (evalSet Y).toLinearMap
instance (Y : Set (σ → k)) (D : ℕ) : FiniteDimensional k (ordinaryValues Y D) := by
  unfold ordinaryValues; infer_instance
theorem finite_weightedValues (Y : Set (σ → k)) (w : σ → ℕ) (hw : ∀ i, 0 < w i) (b D : ℕ) :
    FiniteDimensional k (weightedValues Y w b D) :=
  Submodule.finiteDimensional_of_le (S₂ := ordinaryValues Y D)
    (Submodule.map_mono (weightedSpace_le w hw b D))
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
open scoped Classical in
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
open scoped Classical in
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
end
end Erdos1083.KummerPieces
end File_KummerRanks

section File_KummerEtale
/-  # The étale locus of the coordinate power map -/
namespace Erdos1083.KummerPieces
noncomputable section
open MvPolynomial Module
variable {σ k : Type*} [Fintype σ] [Field k] [IsAlgClosed k] [CharZero k]
def offBranch (w : σ → ℕ) (y : σ → k) : Prop := ∀ i, w i ≠ 1 → y i ≠ 0
open scoped Classical in
theorem independent_residues_offBranch (w : σ → ℕ) (hw : ∀ i, 0 < w i) (y : σ → k)
    (hy : offBranch w y) (c : Index w → k) (hc : ∀ z : σ → k, powerMap w z = y →
      (∑ e : Index w, eval z (monomial (pad e) (1 : k)) * c e) = 0) : ∀ e, c e = 0 := by
  classical
  let y' (i : σ) := if w i = 1 then (1 : k) else y i
  have hy' (i : σ) : y' i ≠ 0 := by
    by_cases h : w i = 1
    · simp [y', h]
    · simpa only [y', if_neg h] using hy i h
  apply independent_residues w hw y' hy' c
  intro z hz
  let z' (i : σ) := if w i = 1 then y i else z i
  have hz' : powerMap w z' = y := by
    funext i
    by_cases h : w i = 1
    · simp [powerMap, z', h]
    · simpa only [powerMap, z', y', if_neg h] using congrFun hz i
  rw [← hc z' hz']
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ (fun i t => z i ^ t) (by simp),
    Finsupp.prod_fintype _ (fun i t => z' i ^ t) (by simp)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : w i = 1
  · have he := (e i).isLt
    have : (e i).val = 0 := by omega
    simp [this]
  · simp [z', h]
theorem synthesis_injective_offBranch
    (Y : Set (σ → k)) (w : σ → ℕ) (hw : ∀ i, 0 < w i) (hY : ∀ y ∈ Y, offBranch w y) (D : ℕ) :
    Function.Injective (synthesis Y w D) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  funext e
  apply Subtype.ext
  funext y
  apply independent_residues_offBranch w hw y.val (hY y.val y.property) (fun e => (v e).val y) _ e
  intro z hz
  have hz' : z ∈ powerMap w ⁻¹' Y := by change powerMap w z ∈ Y; rw [hz]; exact y.property
  have heq : (⟨powerMap w z, hz'⟩ : Y) = y := Subtype.ext hz
  have H := congrFun hv (⟨z, hz'⟩ : powerMap w ⁻¹' Y)
  simpa [synthesis, heq] using H
open scoped Classical in
theorem finrank_lift_eq_sum_offBranch
    (Y : Set (σ → k)) (w : σ → ℕ) (hw : ∀ i, 0 < w i) (hY : ∀ y ∈ Y, offBranch w y) (D : ℕ) :
    finrank k (ordinaryValues (powerMap w ⁻¹' Y) D) =
      ∑ e : Index w, finrank k (weightedValues Y w (spent e) D) := by
  classical
  have (e : Index w) : FiniteDimensional k (weightedValues Y w (spent e) D) :=
    finite_weightedValues _ _ hw _ _
  rw [← range_synthesis_eq Y w hw, ← Module.finrank_pi_fintype k]
  exact (LinearEquiv.ofInjective _ (synthesis_injective_offBranch Y w hw hY D)).finrank_eq.symm
theorem mul_finrank_weighted_le_lift_offBranch
    (Y : Set (σ → k)) (w : σ → ℕ) (hw : ∀ i, 0 < w i) (hY : ∀ y ∈ Y, offBranch w y)
    (D : ℕ) : (∏ i, w i) * finrank k (weightedValues Y w 0 D) ≤
      finrank k (ordinaryValues (powerMap w ⁻¹' Y) (D + ∑ i, (w i - 1))) := by
  classical
  rw [finrank_lift_eq_sum_offBranch _ _ hw hY]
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
end File_KummerEtale

section File_KummerDegreeLower
/-  # Lower bounds for degree under full coordinate-power pullbacks -/
namespace Erdos1083.KummerPieces
noncomputable section
open MvPolynomial Module
variable {σ k : Type*} [Fintype σ] [Field k]
theorem raiseExp_injective {w : σ → ℕ} (hw : ∀ i, 0 < w i) :
    Function.Injective (raiseExp w) := by
  intro a b hab
  ext i
  exact Nat.eq_of_mul_eq_mul_left (hw i) (congrArg (fun m : σ →₀ ℕ => m i) hab)
theorem mem_weightedSpace_iff {w : σ → ℕ} (hw : ∀ i, 0 < w i) (D : ℕ) (p : MvPolynomial σ k) :
    p ∈ weightedSpace w 0 D ↔ (lift w p).totalDegree ≤ D := by
  classical
  have supp : (lift w p).support = p.support.image (raiseExp w) :=
    Finsupp.mapDomain_support_of_injective (raiseExp_injective hw) _
  rw [← mem_restrictTotalDegree _ _ _]
  constructor
  · intro hp m hm
    change m ∈ (lift w p).support at hm
    rw [supp] at hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    change (raiseExp w n).sum (fun _ l => l) ≤ D
    rw [Finsupp.sum_fintype _ _ (by simp)]
    have H : 0 + ∑ i, w i * n i ≤ D := hp hn
    simpa only [zero_add, raiseExp_apply] using H
  · intro hp m hm
    have hh : raiseExp w m ∈ (lift w p).support := supp ▸ Finset.mem_image_of_mem _ hm
    have H : (raiseExp w m).sum (fun _ l => l) ≤ D := hp hh
    rw [Finsupp.sum_fintype _ _ (by simp)] at H
    change 0 + ∑ i, w i * m i ≤ D
    simpa only [zero_add, raiseExp_apply] using H
@[simp] theorem lift_X (w : σ → ℕ) (i : σ) : lift w (X i : MvPolynomial σ k) = X i ^ w i := by
  rw [X_pow_eq_monomial]
  change lift w (monomial (Finsupp.single i 1) 1) = _
  rw [lift_monomial]
  have H : raiseExp w (Finsupp.single i 1) = Finsupp.single i (w i) := by
    ext j
    by_cases h : i = j
    · subst j; simp
    · simp [h]
  rw [H]
section FieldTower
variable {F L τ ι : Type*} [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L]
variable [IsScalarTower k F L] [Fintype τ] [Fintype ι]
theorem choose_weighted_slice_lower (ψ : MvPolynomial σ k →ₐ[k] L) (Y : Set (σ → k))
    (hker : RingHom.ker (evalSet Y).toRingHom ≤ RingHom.ker ψ.toRingHom)
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (b : τ → MvPolynomial σ k)
    (hb : ∀ j, (lift w (b j)).totalDegree ≤ 1) (u : τ → F) (hu : AlgebraicIndependent k u)
    (hbu : ∀ j, ψ (b j) = algebraMap F L (u j)) (v : ι → MvPolynomial σ k) (s t : ℕ)
    (hv : ∀ i, (lift w (v i)).totalDegree ≤ s) (hi : LinearIndependent F (fun i => ψ (v i))) :
    Fintype.card ι * (Fintype.card τ + t).choose t ≤ finrank k (weightedValues Y w 0 (s+t)) := by
  classical
  have : FiniteDimensional k (weightedValues Y w 0 (s+t)) := finite_weightedValues _ _ hw _ _
  let G : (ι → restrictTotalDegree τ k t) →ₗ[k] MvPolynomial σ k :=
    { toFun := fun a => ∑ i, aeval b (a i).val * v i
      map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [Finset.smul_sum] }
  have hm (a : ι → restrictTotalDegree τ k t) : G a ∈ weightedSpace w 0 (s+t) := by
    apply Submodule.sum_mem
    intro i _
    apply (mem_weightedSpace_iff hw _ _).mpr
    rw [map_mul]
    have he := DFunLike.congr_fun (MvPolynomial.comp_aeval b (lift w)) (a i).val
    change lift w (aeval b (a i).val) = _ at he
    rw [he]
    apply (totalDegree_mul _ _).trans
    have h1 := (FiberRank.subst_totalDegree_le _ hb (a i).val).trans
      ((mem_restrictTotalDegree _ _ _).mp (a i).property)
    exact (Nat.add_le_add h1 (hv i)).trans_eq (Nat.add_comm t s)
  let G' := ((evalSet Y).toLinearMap.comp G).codRestrict (weightedValues Y w 0 (s+t))
    (fun a => ⟨_, hm a, rfl⟩)
  have hG' : Function.Injective G' := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have hz : ψ (G a) = 0 := hker (show G a ∈ RingHom.ker (evalSet Y).toRingHom from
      congrArg Subtype.val ha)
    have hc : ψ.comp (aeval b) = (IsScalarTower.toAlgHom k F L).comp (aeval u) := by
      ext i
      simpa using hbu i
    change ψ (∑ i, _) = 0 at hz
    have he (i : ι) : ψ (aeval b (a i).val) = algebraMap F L (aeval u (a i).val) :=
      DFunLike.congr_fun hc _
    simp only [map_sum, map_mul, he, ← Algebra.smul_def] at hz
    funext i
    apply Subtype.ext
    exact hu.eq_zero_of_aeval_eq_zero _ (Fintype.linearIndependent_iff.mp hi _ hz i)
  simpa only [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    FiberRank.finrank_restrictTotalDegree k τ] using LinearMap.finrank_le_finrank_of_injective hG'
theorem choose_lift_slice_lower [IsAlgClosed k] [CharZero k]
    (ψ : MvPolynomial σ k →ₐ[k] L) (Y : Set (σ → k))
    (hker : RingHom.ker (evalSet Y).toRingHom ≤ RingHom.ker ψ.toRingHom)
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (hY : ∀ y ∈ Y, offBranch w y) (b : τ → MvPolynomial σ k)
    (hb : ∀ j, (lift w (b j)).totalDegree ≤ 1) (u : τ → F) (hu : AlgebraicIndependent k u)
    (hbu : ∀ j, ψ (b j) = algebraMap F L (u j)) (v : ι → MvPolynomial σ k)
    (hi : LinearIndependent F (fun i => ψ (v i))) :
    ∃ offset : ℕ, ∀ t : ℕ, ((∏ i, w i) * Fintype.card ι) * (Fintype.card τ + t).choose t ≤
      finrank k (ordinaryValues (powerMap w ⁻¹' Y) (t+offset)) := by
  classical
  let s := Finset.univ.sup (fun i => (lift w (v i)).totalDegree)
  have hs (i : ι) : (lift w (v i)).totalDegree ≤ s :=
    Finset.le_sup (f := fun i => (lift w (v i)).totalDegree) (Finset.mem_univ i)
  refine ⟨s + ∑ i, (w i-1), fun t => ?_⟩
  rw [Nat.mul_assoc, ← Nat.add_assoc, Nat.add_comm t s]
  exact (Nat.mul_le_mul_left _ (choose_weighted_slice_lower ψ Y hker w hw b hb u hu hbu v s t hs hi)).trans
    (mul_finrank_weighted_le_lift_offBranch Y w hw hY (s+t))
end FieldTower
theorem finrank_ordinaryValues_mono {U V : Set (σ → k)} (hUV : U ⊆ V) (D : ℕ) :
    finrank k (ordinaryValues U D) ≤ finrank k (ordinaryValues V D) := by
  let M := LinearMap.funLeft k k (Set.inclusion hUV)
  have h : ordinaryValues U D = Submodule.map M (ordinaryValues V D) := by
    unfold ordinaryValues
    rw [← Submodule.map_comp]
    rfl
  rw [h]
  exact Submodule.finrank_map_le _ _
theorem ker_offBranch_locus [IsAlgClosed k] (I : Ideal (MvPolynomial σ k)) [hI : I.IsPrime]
    (w : σ → ℕ) (hIw : ∀ i, w i ≠ 1 → X i ∉ I) :
    RingHom.ker (evalSet (zeroLocus k I ∩ {x | offBranch w x})).toRingHom = I := by
  classical
  let S := Finset.univ.filter (fun i => w i ≠ 1)
  let B : MvPolynomial σ k := ∏ i ∈ S, X i
  have hB : B ∉ I := by
    intro h
    obtain ⟨i, hi, hxi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hIw i (Finset.mem_filter.mp hi).2 hxi
  ext p
  constructor
  · intro hp
    have hmem : p * B ∈ vanishingIdeal k (zeroLocus k I) := by
      intro y hy
      rw [map_mul]
      by_cases h : offBranch w y
      · apply mul_eq_zero_of_left
        exact congrFun (show evalSet _ p = 0 from hp) ⟨y, hy, h⟩
      · unfold offBranch at h
        push Not at h
        obtain ⟨i, hi, hzero⟩ := h
        apply mul_eq_zero_of_right
        change (aeval y) (∏ j ∈ S, X j) = 0
        simp only [map_prod, aeval_X]
        exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) hzero
    rw [IsPrime.vanishingIdeal_zeroLocus] at hmem
    exact (hI.mem_or_mem hmem).resolve_right hB
  · intro hp
    change evalSet _ p = 0
    funext y
    exact y.property.1 p hp
section Prime
variable {F L τ : Type*} [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L]
variable [IsScalarTower k F L] [Fintype τ]
variable (I : Ideal (MvPolynomial σ k)) [I.IsPrime]
variable [Algebra (MvPolynomial σ k ⧸ I) L] [IsScalarTower k (MvPolynomial σ k ⧸ I) L]
variable [IsFractionRing (MvPolynomial σ k ⧸ I) L]
noncomputable abbrev genericEval :=
  (IsScalarTower.toAlgHom k (MvPolynomial σ k ⧸ I) L).comp (Ideal.Quotient.mkₐ k I)
omit [Fintype σ] in
theorem exists_polynomial_basis (F : Type*) [Field F] [Algebra F L] [FiniteDimensional F L] :
    ∃ v : Fin (finrank F L) → MvPolynomial σ k,
      LinearIndependent F (fun i => genericEval (L:=L) I (v i)) := by
  classical
  let A := MvPolynomial σ k ⧸ I
  let e := Module.finBasis F L
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) e
  have h (i : Fin (finrank F L)) : ∃ a : A, algebraMap A L a = (d.val : A) • e i := hd i
  choose a ha using h
  choose v hv using fun i => Ideal.Quotient.mkₐ_surjective k I (a i)
  use v
  let m := LinearMap.mul F L (algebraMap A L d.val)
  have hm : Function.Injective m :=
    mul_right_injective₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property)
  have heq : (fun i => genericEval (L:=L) I (v i)) = m ∘ e := by
    funext i
    change algebraMap A L (Ideal.Quotient.mkₐ k I (v i)) = _
    rw [hv, ha, Algebra.smul_def]
    rfl
  rw [heq]
  exact e.linearIndependent.map' m (LinearMap.ker_eq_bot.mpr hm)
theorem zeroLocus_map_lift (J : Ideal (MvPolynomial σ k)) (w : σ → ℕ) :
    zeroLocus k (J.map (lift w).toRingHom) = powerMap w ⁻¹' zeroLocus k J := by
  ext z
  change J.map _ ≤ RingHom.ker (aeval z).toRingHom ↔ J ≤ RingHom.ker (aeval (powerMap w z)).toRingHom
  rw [Ideal.map_le_iff_le_comap]
  have hh : Ideal.comap (lift (K:=k) w).toRingHom (RingHom.ker (aeval z).toRingHom) =
      RingHom.ker (aeval (powerMap w z)).toRingHom := by
    ext p
    change eval z (lift w p) = 0 ↔ eval (powerMap w z) p = 0
    rw [eval_lift]
    rfl
  rw [hh]
theorem finite_extension_lift_lower [IsAlgClosed k] [CharZero k] [FiniteDimensional F L]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (hIw : ∀ i, w i ≠ 1 → X i ∉ I)
    (b : τ → MvPolynomial σ k) (hb : ∀ j, (lift w (b j)).totalDegree ≤ 1)
    (u : τ → F) (hu : AlgebraicIndependent k u)
    (hbu : ∀ j, genericEval (L:=L) I (b j) = algebraMap F L (u j)) :
    ∃ s : ℕ, ∀ t : ℕ, ((∏ i, w i) * finrank F L) * (Fintype.card τ + t).choose t ≤
      finrank k (ordinaryValues (zeroLocus k (I.map (lift w).toRingHom)) (t+s)) := by
  let Y := zeroLocus k I ∩ {x | offBranch w x}
  let ψ := genericEval (L:=L) I
  have hker : RingHom.ker (evalSet Y).toRingHom ≤ RingHom.ker ψ.toRingHom := by
    rw [show RingHom.ker (evalSet Y).toRingHom = I from ker_offBranch_locus I w hIw]
    intro p hp
    change algebraMap (MvPolynomial σ k ⧸ I) L (Ideal.Quotient.mk I p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  obtain ⟨v, hv⟩ := exists_polynomial_basis (L:=L) I F
  obtain ⟨s, hs⟩ := choose_lift_slice_lower ψ Y hker w hw (fun _ hy => hy.2) b hb u hu hbu v hv
  refine ⟨s, fun t => ?_⟩
  rw [zeroLocus_map_lift]
  exact (by simpa only [Fintype.card_fin] using hs t : ((∏ i, w i) * finrank F L) * _ ≤ _).trans
    (finrank_ordinaryValues_mono (Set.preimage_mono (Set.inter_subset_left (s := zeroLocus k I))) _)
noncomputable abbrev lightBase (b : τ → MvPolynomial σ k) : IntermediateField k L :=
  IntermediateField.adjoin k (Set.range (fun j => genericEval (L:=L) I (b j)))
theorem lightBase_lift_lower [IsAlgClosed k] [CharZero k]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (hIw : ∀ i, w i ≠ 1 → X i ∉ I)
    (b : τ → MvPolynomial σ k) (hb : ∀ j, (lift w (b j)).totalDegree ≤ 1)
    (hu : AlgebraicIndependent k (fun j => genericEval (L:=L) I (b j)))
    [FiniteDimensional (lightBase (L:=L) I b) L] :
    ∃ s : ℕ, ∀ t : ℕ, ((∏ i, w i) * finrank (lightBase (L:=L) I b) L) *
      (t + Fintype.card τ).choose (Fintype.card τ) ≤
        finrank k (ordinaryValues (zeroLocus k (I.map (lift w).toRingHom)) (t+s)) := by
  let B := lightBase (L:=L) I b
  let u : τ → B := fun j => ⟨genericEval (L:=L) I (b j), IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hi : AlgebraicIndependent k u := AlgebraicIndependent.of_comp B.val hu
  obtain ⟨s, hs⟩ := finite_extension_lift_lower (L:=L) I w hw hIw b hb u hi (fun _ => rfl)
  use s
  intro t
  simpa only [Nat.add_comm t (Fintype.card τ), Nat.choose_symm_add (a := Fintype.card τ) (b := t)] using hs t
end Prime
end
end Erdos1083.KummerPieces
end File_KummerDegreeLower

section File_PolynomialFrameDerivation
/-  Extending a derivation to coordinates of a moving algebraic frame. -/
namespace Erdos1083.FrameDerivation
open MvPolynomial
noncomputable section
variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]
def onCoeffs (d : Derivation k K K) : MvPolynomial σ K →ₗ[k] MvPolynomial σ K :=
  (AddMonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ Finsupp.mapRange.linearMap d.toLinearMap
    ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
@[simp] theorem coeff_onCoeffs (d : Derivation k K K) (m : σ →₀ ℕ) (p : MvPolynomial σ K) :
    coeff m (onCoeffs d p) = d (coeff m p) := rfl
@[simp] theorem onCoeffs_monomial (d : Derivation k K K) (m : σ →₀ ℕ) (a : K) :
    onCoeffs d (monomial m a) = monomial m (d a) := by
  classical
  ext s
  by_cases h : m = s <;> simp [h, coeff_monomial]
@[simp] theorem onCoeffs_one (d : Derivation k K K) :
    onCoeffs d (1 : MvPolynomial σ K) = 0 := by
  rw [MvPolynomial.one_def, onCoeffs_monomial, d.map_one_eq_zero, map_zero]
theorem onCoeffs_leibniz (d : Derivation k K K) (p q : MvPolynomial σ K) :
    onCoeffs d (p * q) = p • onCoeffs d q + q • onCoeffs d p := by
  simp only [smul_eq_mul]
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' => rw [add_mul, map_add, map_add, add_mul, mul_add, hp, hp']; abel
  | monomial m a =>
    induction q using MvPolynomial.induction_on' with
    | add q q' hq hq' => rw [mul_add, map_add, map_add, mul_add, add_mul, hq, hq']; abel
    | monomial n b =>
      simp only [monomial_mul, onCoeffs_monomial, d.leibniz, smul_eq_mul, map_add]
      rw [add_comm n m]
def coeffDer (d : Derivation k K K) : Derivation k (MvPolynomial σ K) (MvPolynomial σ K) where
  toLinearMap := onCoeffs d
  map_one_eq_zero' := onCoeffs_one d
  leibniz' := onCoeffs_leibniz d
@[simp] theorem coeffDer_apply (d : Derivation k K K) (p : MvPolynomial σ K) :
    coeffDer d p = onCoeffs d p := rfl
def lift (d : Derivation k K K) (v : σ → MvPolynomial σ K) :
    Derivation k (MvPolynomial σ K) (MvPolynomial σ K) :=
  coeffDer d + (mkDerivation K v).restrictScalars k
@[simp] theorem lift_C (d : Derivation k K K) (v : σ → MvPolynomial σ K) (a : K) :
    lift d v (C a) = C (d a) := by
  simp only [lift, Derivation.add_apply, coeffDer_apply, Derivation.restrictScalars_apply,
    derivation_C, add_zero]
  exact onCoeffs_monomial d 0 a
@[simp] theorem lift_X (d : Derivation k K K) (v : σ → MvPolynomial σ K) (i : σ) :
    lift d v (X i) = v i := by
  simp only [lift, Derivation.add_apply, coeffDer_apply, Derivation.restrictScalars_apply,
    mkDerivation_X]
  rw [X, onCoeffs_monomial, d.map_one_eq_zero, map_zero, zero_add]
theorem chain_rule {F : Type*} [Field F] [Algebra K F] [Algebra k F] [IsScalarTower k K F]
    (d : Derivation k K K) (d' : Derivation k F F)
    (hd : ∀ c : K, d' (algebraMap K F c) = algebraMap K F (d c))
    (v : σ → MvPolynomial σ K) (z : σ → F) (hz : ∀ i, d' (z i) = aeval z (v i))
    (p : MvPolynomial σ K) : aeval z (lift d v p) = d' (aeval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hd]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [Derivation.leibniz, smul_eq_mul, hz, hp]
theorem weight_mkDerivation_monomial_le (w : σ → ℕ) (v : σ → MvPolynomial σ K) (B : ℕ)
    (hv : ∀ i, weightedTotalDegree w (v i) ≤ w i + B)
    (a : σ →₀ ℕ) (c : K) (b : σ →₀ ℕ)
    (hb : b ∈ (mkDerivation K v (monomial a c)).support) :
    Finsupp.weight w b ≤ Finsupp.weight w a + B := by
  classical
  rw [mkDerivation_monomial] at hb
  have hs := MvPolynomial.support_smul hb
  obtain ⟨i, hi, hb⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
  change b ∈ ((monomial (a - Finsupp.single i 1) (a i : K)) * v i).support at hb
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hb)
  have ha : Finsupp.single i 1 ≤ a := Finsupp.single_le_iff.mpr <| by
    have := Finsupp.mem_support_iff.mp hi
    omega
  have hb1 : b₁ = a - Finsupp.single i 1 := Finset.mem_singleton.mp
    (MvPolynomial.support_monomial_subset hb₁)
  have H := congrArg (Finsupp.weight w) (tsub_add_cancel_of_le ha)
  simp only [map_add, Finsupp.weight_single, one_smul] at H
  have := (le_weightedTotalDegree w hb₂).trans (hv i)
  rw [map_add, hb1]
  omega
theorem weightedTotalDegree_lift (d : Derivation k K K) (w : σ → ℕ)
    (v : σ → MvPolynomial σ K) (B : ℕ) (hv : ∀ i, weightedTotalDegree w (v i) ≤ w i + B)
    (p : MvPolynomial σ K) :
    weightedTotalDegree w (lift d v p) ≤ weightedTotalDegree w p + B := by
  classical
  apply Finset.sup_le
  intro m hm
  rw [p.as_sum, map_sum] at hm
  obtain ⟨a, ha, hm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  simp only [lift, Derivation.add_apply, coeffDer_apply, onCoeffs_monomial,
    Derivation.restrictScalars_apply] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · have hma : m = a := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h)
    exact hma ▸ le_trans (le_weightedTotalDegree w ha) (Nat.le_add_right ..)
  · exact (weight_mkDerivation_monomial_le w v B hv a _ m h).trans
      (Nat.add_le_add_right (le_weightedTotalDegree w ha) B)
end
end Erdos1083.FrameDerivation
end File_PolynomialFrameDerivation

section File_DifferentialDescent
/-  Coefficient-wise invariant ideals descend to the joint constant field. -/
namespace Erdos1083.DifferentialDescent
open MvPolynomial
variable {σ K τ : Type*} [Field K]
def CoeffStable (D : τ → K → K) (L : Submodule K (MvPolynomial σ K)) : Prop :=
  ∀ i : τ, ∀ p ∈ L, ∃ q ∈ L, ∀ m, coeff m q = D i (coeff m p)
theorem le_of_coeffStable (D : τ → K → K) (D0 : ∀ i, D i 0 = 0)
    (D1 : ∀ i, D i 1 = 0) (L M : Submodule K (MvPolynomial σ K))
    (hs : CoeffStable D L)
    (hconst : ∀ p ∈ L, (∀ i m, D i (coeff m p) = 0) → p ∈ M) : L ≤ M := by
  classical
  intro p hp
  induction hn : p.support.card using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hz : p = 0
    · simp [hz]
    obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.mpr hz
    have hpa : coeff a p ≠ 0 := MvPolynomial.mem_support_iff.mp ha
    let w : MvPolynomial σ K := (coeff a p)⁻¹ • p
    have hwL : w ∈ L := L.smul_mem _ hp
    have hwa : coeff a w = 1 := by simp [w, coeff_smul, hpa]
    by_cases hw : ∀ i m, D i (coeff m w) = 0
    · have hwm := M.smul_mem (coeff a p) (hconst w hwL hw)
      simpa [w, smul_smul, hpa] using hwm
    push Not at hw
    obtain ⟨i, b, hb⟩ := hw
    obtain ⟨q, hqL, hq⟩ := hs i w hwL
    have hqa : coeff a q = 0 := by rw [hq a, hwa, D1]
    have hqb : coeff b q ≠ 0 := by rwa [hq b]
    have hsub : q.support ⊆ p.support := by
      intro m hm
      by_contra hmp
      have hpm : coeff m p = 0 := notMem_support_iff.mp hmp
      have hqm := MvPolynomial.mem_support_iff.mp hm
      simp [hq m, w, coeff_smul, hpm, D0] at hqm
    have hqc := Finset.card_lt_card <| (Finset.ssubset_iff_of_subset hsub).mpr
      ⟨a, ha, notMem_support_iff.mpr hqa⟩
    have hqM : q ∈ M := ih q.support.card (hn ▸ hqc) hqL rfl
    let c : K := coeff b p / coeff b q
    let v : MvPolynomial σ K := p - c • q
    have hvL : v ∈ L := L.sub_mem hp (L.smul_mem c hqL)
    have hvb : coeff b v = 0 := by simp [v, c, coeff_sub, coeff_smul, div_mul_cancel₀ _ hqb]
    have hvs : v.support ⊆ p.support :=
      (MvPolynomial.support_sub σ _ _).trans (Finset.union_subset (fun _ h ↦ h)
        (MvPolynomial.support_smul.trans hsub))
    have hvc := Finset.card_lt_card <| (Finset.ssubset_iff_of_subset hvs).mpr
      ⟨b, hsub (MvPolynomial.mem_support_iff.mpr hqb), notMem_support_iff.mpr hvb⟩
    have hvM : v ∈ M := ih v.support.card (hn ▸ hvc) hvL rfl
    simpa [v] using M.add_mem hvM (M.smul_mem c hqM)
theorem ideal_map_comap_eq {C : Type*} [Field C] (j : C →+* K)
    (I : Ideal (MvPolynomial σ K)) (D : τ → K → K)
    (D0 : ∀ i, D i 0 = 0) (D1 : ∀ i, D i 1 = 0)
    (hker : ∀ c : K, (∀ i, D i c = 0) → c ∈ Set.range j)
    (hs : CoeffStable D (I.restrictScalars K)) :
    Ideal.map (MvPolynomial.map j) (Ideal.comap (MvPolynomial.map j) I) = I := by
  classical
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl)
  change I.restrictScalars K ≤ (Ideal.map (MvPolynomial.map j)
    (Ideal.comap (MvPolynomial.map j) I)).restrictScalars K
  apply le_of_coeffStable D D0 D1 _ _ hs
  intro p hp hpconst
  obtain ⟨q, rfl⟩ : p ∈ Set.range (MvPolynomial.map j) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    change c ∈ p.coeffs at hc
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hc
    exact hker _ (fun i ↦ hpconst i m)
  exact Ideal.mem_map_of_mem _ hp
theorem coeff_lift_derivation {k : Type*} [Field k] [Algebra k K]
    (d : Derivation k K K) (d' : Derivation k (MvPolynomial σ K) (MvPolynomial σ K))
    (hC : ∀ c : K, d' (C c) = C (d c)) (hX : ∀ i : σ, d' (X i) = 0)
    (p : MvPolynomial σ K) (m : σ →₀ ℕ) : coeff m (d' p) = d (coeff m p) := by
  classical
  induction p using MvPolynomial.induction_on generalizing m with
  | C c => by_cases hm : 0 = m <;> simp [hC, coeff_C, hm]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [d'.leibniz, hX, smul_zero, zero_add, smul_eq_mul, mul_comm (X i)]
    by_cases hm : i ∈ m.support <;> simp [coeff_mul_X', hm, hp]
theorem ideal_map_comap_derivations {k : Type*} [Field k] [Algebra k K]
    (d : τ → Derivation k K K)
    (hker : ∀ c : K, (∀ i, d i c = 0) → c ∈ Set.range (algebraMap k K))
    (d' : τ → Derivation k (MvPolynomial σ K) (MvPolynomial σ K))
    (hC : ∀ i c, d' i (C c) = C (d i c)) (hX : ∀ i a, d' i (X a) = 0)
    (I : Ideal (MvPolynomial σ K)) (hI : ∀ i p, p ∈ I → d' i p ∈ I) :
    (I.comap (MvPolynomial.map (algebraMap k K))).map (MvPolynomial.map (algebraMap k K)) = I := by
  apply ideal_map_comap_eq _ _ (fun i ↦ d i) (fun i ↦ (d i).map_zero)
    (fun i ↦ (d i).map_one_eq_zero) hker
  intro i p hp
  exact ⟨_, hI i p hp, coeff_lift_derivation (d i) (d' i) (hC i) (hX i) p⟩
end Erdos1083.DifferentialDescent
end File_DifferentialDescent

section File_TranslationFrame
/-  The moving translation chart for points and whole angular rays, in any dimensions. -/
namespace Erdos1083.TranslationFrame
open MvPolynomial FrameDerivation
noncomputable section
variable {A B K k : Type*} [Field K] [Fintype A]
abbrev Pol (A B K : Type*) [CommSemiring K] := MvPolynomial (B ⊕ A) K
def hiddenLinear (c : A → K) : Pol A B K := ∑ j, C (c j) * X (.inr j)
@[simp] theorem hiddenLinear_neg (c : A → K) :
    hiddenLinear (B := B) (-c) = -hiddenLinear c := by simp [hiddenLinear, Finset.sum_neg_distrib]
def shear (M : B → A → K) : Pol A B K →ₐ[K] Pol A B K :=
  aeval (Sum.elim (fun i ↦ X (.inl i) + hiddenLinear (M i)) (fun j ↦ X (.inr j)))
@[simp] theorem shear_hidden (M : B → A → K) (j : A) :
    shear M (X (.inr j)) = X (.inr j) := by simp [shear]
@[simp] theorem shear_visible (M : B → A → K) (i : B) :
    shear M (X (.inl i)) = X (.inl i) + hiddenLinear (M i) := by simp [shear]
@[simp] theorem shear_hiddenLinear (M : B → A → K) (c : A → K) :
    shear M (hiddenLinear c) = hiddenLinear c := by simp [hiddenLinear]
@[simp] theorem shear_neg_comp (M : B → A → K) :
    (shear M).comp (shear (-M)) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  rintro (i|j)
  · simp
  · simp
def equi (M : B → A → K) : Pol A B K ≃ₐ[K] Pol A B K :=
  AlgEquiv.ofAlgHom (shear M) (shear (-M)) (shear_neg_comp M)
    (by simpa only [neg_neg] using shear_neg_comp (-M))
variable [Field k] [Algebra k K]
def velocity (d : Derivation k K K) (M : B → A → K) : B ⊕ A → Pol A B K :=
  Sum.elim (fun i ↦ - hiddenLinear (fun j ↦ d (M i j))) (fun _ ↦ 0)
@[simp] theorem lift_hiddenLinear (d : Derivation k K K) (M : B → A → K) (c : A → K) :
    lift d (velocity d M) (hiddenLinear c) = hiddenLinear (fun j ↦ d (c j)) := by
  simp [hiddenLinear, Derivation.leibniz, velocity, mul_comm, smul_eq_mul]
theorem commute_shear (d : Derivation k K K) (M : B → A → K) (p : Pol A B K) :
    lift d (velocity d M) (shear M p) = shear M (lift d 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    have hx : lift d (velocity d M) (shear M (X i)) = 0 := by
      cases i with
      | inl i => rw [shear_visible, map_add, lift_X, lift_hiddenLinear]; exact neg_add_cancel _
      | inr j => simp [velocity]
    simp [Derivation.leibniz, smul_eq_mul, hx, hp]
def weight (A B : Type*) (R : ℕ) : B ⊕ A → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ R)
omit [Field k] [Algebra k K] in
lemma hiddenLinear_weight (R : ℕ) (c : A → K) :
    weightedTotalDegree (weight A B R) (hiddenLinear c) ≤ R := by
  classical
  apply Finset.sup_le
  intro m hm
  obtain ⟨j, _, h⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  change m ∈ (C (c j) * X (Sum.inr j : B ⊕ A)).support at h
  rw [← MvPolynomial.smul_eq_C_mul] at h
  have hi := MvPolynomial.support_smul h
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hi
  rw [hi, Finsupp.weight_single]
  simp [weight]
theorem weightedTotalDegree_frame (d : Derivation k K K) (M : B → A → K) (R : ℕ) (p : Pol A B K) :
    weightedTotalDegree (weight A B R) (lift d (velocity d M) p) ≤
      weightedTotalDegree (weight A B R) p + R := by
  apply weightedTotalDegree_lift
  rintro (i|j)
  · change weightedTotalDegree _ (-hiddenLinear _) ≤ 1 + R
    change _root_.Finset.sup ((-hiddenLinear (B:=B) (fun j ↦ d (M i j))).support) _ ≤ _
    rw [MvPolynomial.support_neg]
    exact (hiddenLinear_weight R _).trans (Nat.le_add_left ..)
  · simp [velocity, MvPolynomial.weightedTotalDegree_zero]
variable {F : Type*} [Field F] [Algebra K F]
def sample (M : B → A → K) (a : A → F) (b : B → F) : B ⊕ A → F :=
  Sum.elim (fun i ↦ b i - ∑ j, algebraMap K F (M i j) * a j) a
@[simp] theorem eval_hiddenLinear (M : B → A → K) (a : A → F) (b : B → F) (c : A → K) :
    aeval (sample M a b) (hiddenLinear c) = ∑ j, algebraMap K F (c j) * a j := by
  simp [hiddenLinear, sample]
theorem eval_shear (M : B → A → K) (a : A → F) (b : B → F) (p : Pol A B K) :
    aeval (sample M a b) (shear M p) = aeval (Sum.elim b a) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add _ _ hp hq => simp [hp, hq]
  | mul_X _ i hp =>
    simp only [map_mul,hp]
    congr 1
    cases i with
    | inl i => rw [shear_visible, map_add, eval_hiddenLinear, aeval_X, aeval_X]; simp [sample]
    | inr j => simp [sample]
variable [Algebra k F] [IsScalarTower k K F]
theorem chain_rule_at_sample (d : Derivation k K K) (D : Derivation k F F)
    (hd : ∀ a : K, D (algebraMap K F a) = algebraMap K F (d a))
    (M : B → A → K) (a : A → F) (b : B → F)
    (ha : ∀ j, D (a j) = 0) (hb : ∀ i, D (b i) = 0) (p : Pol A B K) :
    aeval (sample M a b) (lift d (velocity d M) p) = D (aeval (sample M a b) p) := by
  apply chain_rule _ _ hd
  rintro (i|j)
  · change D (b i - ∑ j, algebraMap K F (M i j) * a j) = aeval (sample M a b) (-hiddenLinear (fun j ↦ d (M i j)))
    rw [map_neg]
    simp only [map_sub, map_sum, Derivation.leibniz, smul_eq_mul, hd, ha, hb, mul_zero,
      zero_add, zero_sub]
    rw [eval_hiddenLinear]
    simp only [mul_comm]
  · simp [sample, velocity, ha]
theorem invariant_chart_descends {τ : Type*} (ders : τ → Derivation k K K)
    (hker : ∀ c : K, (∀ i, ders i c = 0) → c ∈ Set.range (algebraMap k K))
    (M : B → A → K) (I : Ideal (Pol A B K))
    (hst : ∀ i p, p ∈ I → lift (ders i) (velocity (ders i) M) p ∈ I) :
    ∃ J : Ideal (Pol A B k), (J.map (MvPolynomial.map (algebraMap k K))).map (shear M) = I := by
  let P := I.comap (shear M)
  have hP : ∀ i p, p ∈ P → lift (ders i) 0 p ∈ P := by
    intro i p hp
    change shear M (lift (ders i) 0 p) ∈ I
    exact (commute_shear (ders i) M p) ▸ hst i (shear M p) hp
  let j := MvPolynomial.map (σ:=B⊕A) (algebraMap k K)
  refine ⟨P.comap j, ?_⟩
  have hmap := DifferentialDescent.ideal_map_comap_derivations ders hker
    (fun i ↦ lift (σ:=B⊕A) (ders i) 0) (fun i c ↦ lift_C _ _ _) (fun i x ↦ lift_X _ _ _) P hP
  change ((P.comap j).map j).map (shear M) = I
  rw [show (P.comap j).map j = P from hmap]
  exact Ideal.map_comap_of_surjective (shear M) (equi M).surjective I
end
end Erdos1083.TranslationFrame
end File_TranslationFrame

section File_KummerFrameCut
/-  Weighted frame cuts for finite power maps.  All coordinates of weight greater than -/
namespace Erdos1083.KummerFrameCut
open MvPolynomial KummerPieces
noncomputable section
variable {σ K : Type*} [Fintype σ] [Field K]
local notation "R" => MvPolynomial σ K
@[simp] theorem lift_var (w : σ → ℕ) (i : σ) :
    lift w (X i : R) = X i ^ w i := by
  classical
  have h : raiseExp w (Finsupp.single i 1) = Finsupp.single i (w i) := by
    ext j
    by_cases hj : i = j <;> simp [hj]
  rw [X_pow_eq_monomial]
  exact (lift_monomial w (Finsupp.single i 1) (1 : K)).trans (congrArg (fun m ↦ monomial m 1) h)
def up (w : σ → ℕ) (v : σ → R) : σ → R :=
  fun i ↦ if w i = 1 then lift w (v i) else 0
section Derivative
variable {k : Type*} [Field k] [Algebra k K]
theorem commute (d : Derivation k K K) (w : σ → ℕ) (v : σ → R)
    (hv : ∀ i, w i ≠ 1 → v i = 0) (f : R) :
    FrameDerivation.lift d (up w v) (lift w f) = lift w (FrameDerivation.lift d v f) := by
  have hx (i : σ) : FrameDerivation.lift d (up w v) (lift w (X i)) = lift w (v i) := by
    rw [lift_var]
    by_cases h : w i = 1
    · simp [h, up]
    · simp [Derivation.leibniz_pow, h, hv i h, up]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf => simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add,
      FrameDerivation.lift_X, hf, hx]
theorem nonstable_above (d : Derivation k K K) (w : σ → ℕ) (v : σ → R)
    (hv : ∀ i, w i ≠ 1 → v i = 0) {P Q : Ideal R} (hPQ : P = Q.comap (lift w))
    {g : R} (hg : g ∈ P) (hdg : FrameDerivation.lift d v g ∉ P) :
    lift w g ∈ Q ∧ FrameDerivation.lift d (up w v) (lift w g) ∉ Q := by
  rw [commute d w v hv]
  subst P
  exact ⟨hg,hdg⟩
end Derivative
theorem wt_piece_le (w : σ → ℕ) (hw : ∀ i, 0 < w i) (e : Index w) (F : R) :
    weightedTotalDegree w (piece w hw e F) ≤ F.totalDegree := by
  apply Finset.sup_le
  intro m hm
  have h := piece_weight_le w hw e F hm
  rw [Finsupp.weight_apply, Finsupp.sum_fintype m _ (by simp)]
  simpa only [smul_eq_mul, mul_comm] using (Nat.le_add_left _ _).trans h
section Prime
variable [IsAlgClosed K] [CharZero K]
omit [Fintype σ] in
private theorem grid (w : σ → ℕ) (hw : ∀ i, 0 < w i) (y : σ → K)
    (hy : ∀ i, w i ≠ 1 → y i ≠ 0) :
    ∃ S : σ → Finset K, (∀ i, w i ≤ (S i).card) ∧ (∀ i, ∀ z ∈ S i, z ^ w i = y i) := by
  classical
  let S (i : σ) := if w i = 1 then {y i} else Polynomial.nthRootsFinset (w i) (y i)
  refine ⟨S, ?_, ?_⟩
  · intro i
    by_cases h : w i = 1
    · simp [S,h]
    · have : NeZero ((w i : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr (hw i).ne'⟩
      obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (w i)
      simp only [S, h, if_false, Polynomial.nthRootsFinset]
      rw [← Multiset.toFinset_eq (hζ.nthRoots_nodup (hy i h)), Finset.card_mk,
        hζ.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq (y i) (hw i))]
  · intro i z hz
    by_cases h : w i = 1
    · simpa [S,h] using hz
    · exact (Polynomial.mem_nthRootsFinset (hw i) (y i)).mp (by simpa [S,h] using hz)
theorem piece_mem_of_mem_radical (w : σ → ℕ) (hw : ∀ i, 0 < w i) (P : Ideal R)
    [hp : P.IsPrime] (hX : ∀ i, w i ≠ 1 → X i ∉ P) {F : R}
    (hF : F ∈ (P.map (lift w)).radical) (e : Index w) : piece w hw e F ∈ P := by
  classical
  let S := Finset.univ.filter (fun i ↦ w i ≠ 1)
  let H : R := ∏ i ∈ S, X i
  have hH : H ∉ P := fun h ↦ by
    obtain ⟨i,hi,hi'⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hX i (Finset.mem_filter.mp hi).2 hi'
  apply (hp.mem_or_mem (x := H) (y := piece w hw e F) ?_).resolve_left hH
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := K) P]
  apply mem_vanishingIdeal_iff.mpr
  intro y hy
  rw [map_mul, aeval_eq_eval]
  by_cases h : eval y H = 0
  · simp [h]
  apply mul_eq_zero_of_right
  have hy0 (i : σ) (hi : w i ≠ 1) : y i ≠ 0 := by
    intro h0
    apply h
    simp only [H, map_prod, eval_X]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩) h0
  obtain ⟨A,hA,hpow⟩ := grid w hw y hy0
  apply (vanishes_on_fiber_iff w hw y A hA hpow F).1 _ e
  intro z hz
  have heq : (fun i ↦ z i ^ w i) = y := funext fun i ↦ hpow i _ (hz i)
  have hle : P.map (lift w) ≤ RingHom.ker (eval z) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    change eval z (lift w f) = 0
    rw [eval_lift, heq]
    exact (mem_zeroLocus_iff.mp hy) f hf
  have : F ∈ (RingHom.ker (eval z)).radical := Ideal.radical_mono hle hF
  rwa [(RingHom.ker_isPrime (eval z)).radical] at this
theorem exists_weighted_transverse {k : Type*} [Field k] [Algebra k K]
    (d : Derivation k K K) (w : σ → ℕ) (hw : ∀ i, 0 < w i) (v : σ → R)
    (hv : ∀ i, w i ≠ 1 → v i = 0) (P Q : Ideal R) [P.IsPrime]
    (hX : ∀ i, w i ≠ 1 → X i ∉ P) (hPQ : P ≤ Q.comap (lift w)) {F : R}
    (hF : F ∈ (P.map (lift w)).radical) (hQ : FrameDerivation.lift d (up w v) F ∉ Q) :
    ∃ g ∈ P, weightedTotalDegree w g ≤ F.totalDegree ∧ FrameDerivation.lift d v g ∉ P := by
  classical
  by_contra! h
  apply hQ
  rw [← reconstruct w hw F, map_sum]
  apply Ideal.sum_mem
  intro e _
  have hg := piece_mem_of_mem_radical w hw P hX hF e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, commute d w v hv]
  exact Q.add_mem (Q.mul_mem_left _ (hPQ (h _ hg (wt_piece_le w hw e F))))
    (Q.mul_mem_right _ (hPQ hg))
end Prime
end
end Erdos1083.KummerFrameCut
end File_KummerFrameCut

