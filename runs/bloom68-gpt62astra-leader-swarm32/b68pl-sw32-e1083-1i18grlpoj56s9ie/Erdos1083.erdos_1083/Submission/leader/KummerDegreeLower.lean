import Submission.KummerEtale
import Submission.FiberRank31

/-! # Lower bounds for degree under full coordinate-power pullbacks

Light coordinates whose generic values are algebraically independent amplify the weighted
filtered rank by an entire polynomial degree simplex. Full fibers then contribute the exact
Kummer index as a second factor.
-/

namespace Erdos1083.KummerPieces
noncomputable section

open MvPolynomial Module
open scoped Classical

variable {σ k : Type*} [Fintype σ] [Field k]

/-- Positive integral coordinate powers preserve distinctness of exponents. -/
theorem raiseExp_injective {w : σ → ℕ} (hw : ∀ i, 0 < w i) :
    Function.Injective (raiseExp w) := by
  intro a b hab
  ext i
  exact Nat.eq_of_mul_eq_mul_left (hw i) (congrArg (fun m : σ →₀ ℕ => m i) hab)

/-- Ordinary total degree upstairs imposes exactly the weight constraint downstairs. -/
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

/-- The pullback of one variable is the given coordinate power. -/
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

/-- Affine-linear forms using only light coordinates have cost at most one. -/
theorem totalDegree_lift_light (w : σ → ℕ) (a : k) (c : σ → k) (hc : ∀ i, w i ≠ 1 → c i = 0) :
    (lift w (C a + ∑ i, c i • X i)).totalDegree ≤ 1 := by
  rw [map_add, map_sum]
  apply (totalDegree_add _ _).trans
  apply max_le
  · simp
  · apply (totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro i _
    by_cases h : w i = 1
    · simp only [map_smul, lift_X, h, pow_one]
      exact (totalDegree_smul_le _ _).trans (totalDegree_X _).le
    · simp [hc i h]

section FieldTower
variable {F L τ ι : Type*} [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L]
variable [IsScalarTower k F L] [Fintype τ] [Fintype ι]

/-- Distinct generic fiber vectors remain independent when multiplied by all light
parameter polynomials of degree at most `t`. Vanishing on `Y` need only imply vanishing
at the supplied generic evaluation `ψ`. -/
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

/-- The ordinary Hilbert function of the full power preimage carries the fiber count
`∏ i, w i` times the number of independent generic vectors, at a fixed additive cost. -/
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

/-- Hilbert function of a subset is bounded by that of the original locus. -/
theorem finrank_ordinaryValues_mono {U V : Set (σ → k)} (hUV : U ⊆ V) (D : ℕ) :
    finrank k (ordinaryValues U D) ≤ finrank k (ordinaryValues V D) := by
  let M := LinearMap.funLeft k k (Set.inclusion hUV)
  have h : ordinaryValues U D = Submodule.map M (ordinaryValues V D) := by
    unfold ordinaryValues
    rw [← Submodule.map_comp]
    rfl
  rw [h]
  exact Submodule.finrank_map_le _ _

/-- On a prime not contained in any heavy coordinate hyperplane, testing vanishing on
just the unramified locus gives the full prime ideal. -/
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

/-- Polynomial evaluation into any model of the generic field of the prime. -/
noncomputable abbrev genericEval :=
  (IsScalarTower.toAlgHom k (MvPolynomial σ k ⧸ I) L).comp (Ideal.Quotient.mkₐ k I)

omit [Fintype σ] in
/-- The full finite field extension is spanned by independent coordinate polynomials.
Clear a common denominator on the finite field basis. -/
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

/-- Pointwise form of the pullback of an ideal under coordinate powers. -/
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

/-- For a prime meeting the unramified locus, the ordinary Hilbert function of its
full lift is at least the product of the Kummer index, the field degree over the
normalization, and a binomial of parameter degree, up to a fixed additive degree offset. -/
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

/-- Use the actual intermediate field on the generic light parameters. -/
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
