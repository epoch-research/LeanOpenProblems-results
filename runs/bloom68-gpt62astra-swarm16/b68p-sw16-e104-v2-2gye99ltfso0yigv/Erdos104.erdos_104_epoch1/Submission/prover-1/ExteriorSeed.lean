import Submission.SupportContactCover
namespace Erdos104.ExteriorSeed
noncomputable section
open Polynomial IntermediateField SplitFoldJet SupportMonodromy UnaryCurve
open scoped IntermediateField
universe u
variable {k : Type u} [Field k]
structure Seed (f : Plane k) where
  K : Type u
  [instField : Field K]
  [instAlgebra : Algebra k K]
  [instCharZero : CharZero K]
  [instIsAlgClosed : IsAlgClosed K]
  z : K
  w : K
  t : K
  D : Derivation k K K
  dt : D t = 1
  onCurve : val f z w = 0
  tangent : val (dw f) z w = t^2 * val (dz f) z w
  smooth : val (dw f) z w ≠ 0
  trans_z : Transcendental k z
  w_not_mem : w ∉ k⟮z⟯
  constants : ∀ u : K, D u = 0 → ∃ c : k, u = algebraMap k K c
attribute [instance] Seed.instField Seed.instAlgebra Seed.instCharZero Seed.instIsAlgClosed
theorem nest_dw (g : Plane k) : nest k (dw g) = (nest k g).derivative := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [dw, MvPolynomial.pderiv_C, map_zero,
      show nest k (MvPolynomial.C a) = C (C a) from (nest k).commutes a, derivative_C]
  | add g h hg hh => rw [dw, map_add, map_add, map_add, derivative_add, hg, hh]
  | mul_X g i h =>
    rw [dw, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, map_mul, derivative_mul, h]
    fin_cases i <;> simp
theorem dw_ne {L : Type*} [Field L] [Algebra k L] [CharZero k]
    {g : Plane k} (hg : Irreducible g) (hd : 0 < (nest k g).natDegree)
    {x y : L} (hx : Transcendental k x) (hxy : val g x y = 0) : val (dw g) x y ≠ 0 := by
  have hn := (MulEquiv.irreducible_iff (nest k)).2 hg
  have h : OnCurve (nest k g) x y := (eval_nest g x y).trans hxy
  intro he
  have hdvd := (onCurve_iff_dvd _ hn hd hx h _).1 ((eval_nest (dw g) x y).trans he)
  rw [nest_dw] at hdvd
  exact not_dvd_of_natDegree_lt (derivative_ne_zero.mpr hd.ne') (natDegree_derivative_lt hd.ne') hdvd
private theorem image_v_not_mem {p : k[X][X]} [Fact (Irreducible (genericPoly p))]
    {L : Type*} [Field L] [Algebra k L] (j : A p →ₐ[k] L) (hd : 2 ≤ p.natDegree) :
    j (v p) ∉ k⟮j (u p)⟯ := by
  intro h
  have e : k⟮u p⟯.map j = k⟮j (u p)⟯ := by rw [adjoin_map, Set.image_singleton]
  rw [← e, map_mem_map] at h
  have H : k⟮u p, v p⟯ ≤ k⟮u p⟯ := adjoin_le_iff.mpr
    (Set.insert_subset (mem_adjoin_simple_self k _) (Set.singleton_subset_iff.mpr h))
  rw [adjoin_uv_eq_top] at H
  have h1 := finrank_eq_one_iff_eq_top.mpr (top_unique H)
  rw [finrank_adjoin_u] at h1
  omega
private theorem derivation_at_X (L : Type*) [Field L] [Algebra k L] [Algebra k[X] L]
    [IsScalarTower k k[X] L] [Algebra.FormallyEtale k[X] L] :
    ∃ δ : Derivation k L L, δ (algebraMap k[X] L X) = 1 := by
  let d := Polynomial.mkDerivation k (1 : L)
  let h := KaehlerDifferential.isBaseChange_of_formallyEtale k k[X] L
  let δ := (h.lift d.liftKaehlerDifferential).compDer (KaehlerDifferential.D k L)
  refine ⟨δ, ?_⟩
  change h.lift d.liftKaehlerDifferential (KaehlerDifferential.D k L (algebraMap k[X] L X)) = 1
  rw [← KaehlerDifferential.map_D k k k[X] L, h.lift_eq, d.liftKaehlerDifferential_comp_D]
  exact mkDerivation_X k (1 : L)
private theorem generic_derivation [CharZero k] (p : k[X][X]) [Fact (Irreducible (genericPoly p))] :
    ∃ δ : Derivation k (AlgebraicClosure (A p)) (AlgebraicClosure (A p)),
      δ (algebraMap (A p) (AlgebraicClosure (A p)) (u p)) = 1 := by
  let L := AlgebraicClosure (A p)
  have : Algebra.FormallyEtale (RatFunc k) L := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale k[X] (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors k[X])
  have : Algebra.FormallyEtale k[X] L := Algebra.FormallyEtale.comp _ (RatFunc k) _
  obtain ⟨δ, hd⟩ := derivation_at_X (k := k) L
  refine ⟨δ, ?_⟩
  change δ (algebraMap (A p) L (algebraMap (RatFunc k) (A p) RatFunc.X)) = 1
  rwa [← IsScalarTower.algebraMap_apply (RatFunc k) (A p) L, ← RatFunc.algebraMap_X,
    ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) L]
private theorem curve_trdeg (p : k[X][X]) [Fact (Irreducible (genericPoly p))] :
    Algebra.trdeg k (AlgebraicClosure (A p)) = 1 := by
  have : Algebra.IsAlgebraic k[X] (RatFunc k) := IsLocalization.isAlgebraic _ (nonZeroDivisors k[X])
  rw [← trdeg_add_eq k (RatFunc k), trdeg_eq_zero (R := RatFunc k), add_zero,
    ← trdeg_add_eq k k[X], Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero]
private theorem curve_constants [IsAlgClosed k] {L : Type*} [Field L] [Algebra k L] [CharZero L]
    (h1 : Algebra.trdeg k L = 1) (δ : Derivation k L L) {z : L} (hz : δ z ≠ 0) :
    ∀ a : L, δ a = 0 → ∃ c : k, a = algebraMap k L c := by
  let F : IntermediateField k L := {
    carrier := {x | δ x = 0}
    zero_mem' := map_zero δ
    one_mem' := δ.map_one_eq_zero
    add_mem' := fun {x y} hx hy => show δ (x + y) = 0 by rw [map_add, hx, hy, add_zero]
    mul_mem' := fun {x y} hx hy => show δ (x * y) = 0 by
      rw [δ.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
    algebraMap_mem' := δ.map_algebraMap
    inv_mem' := fun x hx => show δ x⁻¹ = 0 by rw [δ.leibniz_inv, hx, smul_zero] }
  let d : Derivation F L L := {
    toFun := δ
    map_add' := δ.map_add
    map_smul' := fun c x => by
      change δ ((c : L) * x) = (c : L) * δ x
      rw [δ.leibniz, show δ (c : L) = 0 from c.property, smul_zero, add_zero, smul_eq_mul]
    map_one_eq_zero' := δ.map_one_eq_zero
    leibniz' := δ.leibniz }
  have ht : Transcendental F z := transcendental_of_derivation d hz
  have hrel : Algebra.trdeg F L ≠ 0 := fun h => ht ((trdeg_eq_zero_iff.mp h).isAlgebraic z)
  have hF : Algebra.trdeg k F = 0 := by
    by_contra h
    have H := add_le_add (Cardinal.one_le_iff_ne_zero.mpr h) (Cardinal.one_le_iff_ne_zero.mpr hrel)
    rw [trdeg_add_eq, h1] at H
    norm_num at H
  have : Algebra.IsAlgebraic k F := trdeg_eq_zero_iff.mp hF
  intro a ha
  have haF : a ∈ F := ha
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic F, mem_bot] at haF
  obtain ⟨c, hc⟩ := haF
  exact ⟨c, hc.symm⟩
private theorem normalize_seed {L : Type u} [Field L] [Algebra k L] [CharZero L] [IsAlgClosed L]
    {f : Plane k} {z w : L} (hz : Transcendental k z) (hw : w ∉ k⟮z⟯)
    (hxy : val f z w = 0) (hs : val (dw f) z w ≠ 0) (δ : Derivation k L L) (hδz : δ z = 1)
    (hc : ∀ a : L, δ a = 0 → ∃ c : k, a = algebraMap k L c) : Nonempty (Seed f) := by
  have hδw : δ w ≠ 0 := by
    intro h
    obtain ⟨c, he⟩ := hc w h
    exact hw (he ▸ k⟮z⟯.algebraMap_mem c)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-(δ w)⁻¹) zero_lt_two
  have hprod : t^2 * δ w = -1 := by rw [ht, neg_mul, inv_mul_cancel₀ hδw]
  have e := congrArg δ hxy
  rw [chain, map_zero, hδz, mul_one] at e
  have htan : val (dw f) z w = t^2 * val (dz f) z w := by
    linear_combination val (dw f) z w * hprod - t^2 * e
  have hδt : δ t ≠ 0 := by
    intro h
    obtain ⟨c, he⟩ := hc t h
    have h0 : δ (w * t^2 + z) = 0 := by simp [h, hδz, smul_eq_mul, hprod]
    obtain ⟨b, hb⟩ := hc _ h0
    have ht0 : t ≠ 0 := by rintro rfl; simp at hprod
    have ew : w = (algebraMap k L b - z) / t^2 :=
      (eq_div_iff (pow_ne_zero _ ht0)).mpr (by linear_combination hb)
    apply hw
    rw [ew, he]
    exact div_mem (sub_mem (k⟮z⟯.algebraMap_mem _) (mem_adjoin_simple_self k z))
      (pow_mem (k⟮z⟯.algebraMap_mem _) _)
  refine ⟨{ K := L, z := z, w := w, t := t, D := (δ t)⁻¹ • δ,
            dt := inv_mul_cancel₀ hδt, onCurve := hxy, tangent := htan, smooth := hs,
            trans_z := hz, w_not_mem := hw, constants := ?_ }⟩
  intro a ha
  exact hc a ((mul_eq_zero.mp (show (δ t)⁻¹ * δ a = 0 from ha)).resolve_left (inv_ne_zero hδt))
theorem exists_seed [CharZero k] [IsAlgClosed k] {f : Plane k}
    (hf : Irreducible f) (hd : 2 ≤ (nest k f).natDegree) : Nonempty (Seed f) := by
  let p := nest k f
  have hp : Irreducible p := (MulEquiv.irreducible_iff (nest k)).2 hf
  have hdp : 0 < (nest k f).natDegree := by omega
  have := genericFact hp hdp
  let L := AlgebraicClosure (A p)
  let j := IsScalarTower.toAlgHom k (A p) L
  let z := j (u p)
  let w := j (v p)
  have hz : Transcendental k z :=
    (transcendental_algebraMap_iff (algebraMap (A p) L).injective).2 (transcendental_u p)
  have hxy : val f z w = 0 := by
    change val f (j _) (j _) = 0
    rw [← map_val, map_eq_zero]
    exact (eval_nest f _ _).symm.trans (onCurve_generic p)
  obtain ⟨δ, hδz⟩ := generic_derivation p
  exact normalize_seed hz (image_v_not_mem j hd) hxy (dw_ne hf hdp hz hxy) δ hδz
    (curve_constants (curve_trdeg p) δ (hδz.trans_ne one_ne_zero))
end
end Erdos104.ExteriorSeed
