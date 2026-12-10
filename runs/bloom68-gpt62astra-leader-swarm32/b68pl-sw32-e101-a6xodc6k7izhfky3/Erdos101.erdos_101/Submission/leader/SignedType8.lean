import Submission.PrimaryType8
/-! Carry the complete ordered type of primary labels along reroots. Only finite
sign constraints are realized jointly in the reals, not the entire order. -/
namespace Erdos101.PrimaryType8
open Filter MvPolynomial
open scoped Classical nonZeroDivisors
noncomputable section

structure Signs {ι : Type*} (D : Diagram ι) where
  nonnegative : Set (Poly ι)
  realize : ∀ U : Finset (Poly ι), ∃ w : ι → ℝ, ∀ p ∈ U,
    (aeval w p = 0 ↔ p ∈ D.zeroSet) ∧ (0 ≤ aeval w p ↔ p ∈ nonnegative)

namespace Signs
variable {ι : Type*} {D : Diagram ι} (S : Signs D)
private abbrev Stage (ι : Type*) := Finset (Poly ι)
private abbrev G (ι : Type*) := Germ (atTop : Filter (Stage ι)) ℝ
private def w (u : Stage ι) : ι → ℝ := (S.realize u).choose
private def v (p : Poly ι) (u : Stage ι) : ℝ := aeval (S.w u) p
private theorem evt (p : Poly ι) : ∀ᶠ u in atTop,
    (S.v p u = 0 ↔ p ∈ D.zeroSet) ∧ (0 ≤ S.v p u ↔ p ∈ S.nonnegative) := by
  filter_upwards [eventually_ge_atTop ({p} : Stage ι)] with u h
  exact (S.realize u).choose_spec p (h (by simp))
private def test : Poly ι →+* G ι :=
  (Germ.coeRingHom atTop).comp (RingHom.pi fun t => (aeval (S.w t)).toRingHom)
private def testA : D.CoordRing →+* G ι := Ideal.Quotient.lift D.I S.test (by
  intro p hp
  exact Germ.coe_eq.mpr ((S.evt p).mono fun t h => h.1.mpr hp))
private theorem unitA (q : D.CoordRing⁰) : IsUnit (S.testA q.val) := by
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective q.val
  rw [← hp]
  have hn : p ∉ D.zeroSet := fun h => nonZeroDivisors.ne_zero q.property (hp ▸ Ideal.Quotient.eq_zero_iff_mem.mpr h)
  apply IsUnit.of_mul_eq_one (↑(S.v p)⁻¹ : G ι)
  change (S.v p : G ι) * (↑(S.v p)⁻¹ : G ι) = 1
  rw [← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
  filter_upwards [S.evt p] with t h
  exact mul_inv_cancel₀ (mt h.1.mp hn)
private def testF : D.CoordField →+* G ι := IsLocalization.lift S.unitA
private theorem testF_eval (p : Poly ι) : S.testF (aeval D.x p) = ↑(S.v p) := by
  rw [D.eval_x, testF, IsLocalization.lift_eq]; rfl
private theorem testF_frac (p q : Poly ι) (hq : aeval D.x q ≠ 0) :
    S.testF (aeval D.x p / aeval D.x q) = ↑(S.v p / S.v q) := by
  apply ((isUnit_iff_ne_zero.mpr hq).map S.testF).mul_right_cancel
  rw [← S.testF.map_mul, div_mul_cancel₀ _ hq, testF_eval, testF_eval, ← Germ.coe_mul, Germ.coe_eq]
  filter_upwards [S.evt q] with t h
  exact (div_mul_cancel₀ _ (fun hz => hq ((D.eval_x_zero q).mpr (h.1.mp hz)))).symm

private def pG : Subsemiring (G ι) where
  carrier := {a | Germ.LiftPred (0 ≤ ·) a}
  one_mem' := Germ.liftPred_const zero_le_one
  add_mem' {a b} := Germ.inductionOn₂ a b fun _ _ ha hb => (ha.and hb).mono (fun _ h => add_nonneg h.1 h.2)
  zero_mem' := Germ.liftPred_const le_rfl
  mul_mem' {a b} := Germ.inductionOn₂ a b fun _ _ ha hb => (ha.and hb).mono (fun _ h => mul_nonneg h.1 h.2)

def cone : RingCone D.CoordField where
  __ := pG.comap S.testF
  eq_zero_of_mem_of_neg_mem' {a} ha hb := by
    apply S.testF.injective
    rw [map_zero]
    change Germ.LiftPred (0 ≤ ·) (S.testF a) at ha
    change Germ.LiftPred (0 ≤ ·) (S.testF (-a)) at hb
    rw [map_neg] at hb
    generalize S.testF a = u at *
    induction u using Germ.inductionOn with
    | h g =>
      apply Germ.coe_eq.mpr
      filter_upwards [ha,hb] with j hj hk
      exact le_antisymm (nonpos_of_neg_nonneg hk) hj

/-- The sign of any rational expression has an explicit *unary* code: a
single sign decision on the labels, independent of the representatives. -/
theorem frac_mem (p q : Poly ι) (hq : aeval D.x q ≠ 0) :
    aeval D.x p / aeval D.x q ∈ S.cone ↔ p*q ∈ S.nonnegative := by
  change Germ.LiftPred (0 ≤ ·) (S.testF _) ↔ _
  rw [testF_frac _ _ _ hq, Germ.liftPred_coe]
  have ht : ∀ᶠ j in atTop, (0 ≤ (S.v p / S.v q) j) ↔ p*q ∈ S.nonnegative := by
    filter_upwards [S.evt (p*q)] with j hj
    rw [← hj.2, v, map_mul]; exact div_nonneg_iff.trans mul_nonneg_iff.symm
  exact ⟨fun h => (ht.and h).exists.elim (fun _ ⟨H,H'⟩ => H.mp H'),
    fun h => ht.mono fun _ hh => hh.mpr h⟩


instance : HasMemOrNegMem S.cone where
  mem_or_neg_mem a := by
    obtain ⟨p,q,hq,rfl⟩ := D.rational a
    rw [← neg_div, ← map_neg (aeval D.x) p, S.frac_mem _ _ hq, S.frac_mem _ _ hq]
    obtain ⟨j,h1,h2⟩ := ((S.evt (p*q)).and (S.evt ((-p)*q))).exists
    rw [← h1.2, ← h2.2]
    rcases le_total 0 (S.v (p*q) j) with h|h
    · exact .inl h
    · right; simpa only [v, neg_mul, map_neg, neg_nonneg] using h

/-- The order of the true primary type; in general NOT archimedean. -/
@[instance_reducible] def order : LinearOrder D.CoordField := .mkOfAddGroupCone S.cone

theorem strictOrdered : letI := S.order; IsStrictOrderedRing D.CoordField := by
  let _ := S.order
  have : IsOrderedRing D.CoordField := IsOrderedRing.mkOfCone S.cone
  exact IsOrderedRing.toIsStrictOrderedRing _

@[simp] theorem order_le_iff (x y : D.CoordField) : S.order.le x y ↔ y-x ∈ S.cone := Iff.rfl

theorem poly_nonneg (p : Poly ι) : S.order.le 0 (aeval D.x p) ↔ p ∈ S.nonnegative := by
  rw [S.order_le_iff, sub_zero]
  simpa only [map_one, div_one, mul_one] using S.frac_mem p 1 (by simp)

variable {κ : Type*} {E : Diagram κ} (T : Signs E) (e : ι ≃ κ) (h : D.Preserves E e)

private theorem eval_relabel (p : Poly ι) : D.relabel E e h (aeval D.x p) = aeval E.x (rename e p) := by
  have hh : (D.relabel E e h).toAlgHom.comp (aeval D.x) = (aeval E.x).comp (rename e) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, rename_X, AlgEquiv.coe_toAlgHom, D.relabel_x]
  exact DFunLike.congr_fun hh p

/-- The canonical field reindexing also preserves the primary order whenever
its polynomial sign bits match. No arbitrary real embedding is used. -/
theorem relabel_le (hh : ∀ p : Poly ι, p ∈ S.nonnegative ↔ rename e p ∈ T.nonnegative)
    (x y : D.CoordField) : T.order.le (D.relabel E e h x) (D.relabel E e h y) ↔ S.order.le x y := by
  simp only [order_le_iff, ← map_sub]
  obtain ⟨p,q,hq,hpq⟩ := D.rational (y-x)
  rw [← hpq, map_div₀, eval_relabel, eval_relabel]
  have hq' : aeval E.x (rename e q) ≠ 0 := by
    rw [← eval_relabel e h]; exact (map_ne_zero _).mpr hq
  rw [T.frac_mem _ _ hq', S.frac_mem _ _ hq, hh, map_mul]

end Signs
end
end Erdos101.PrimaryType8
