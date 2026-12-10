import Submission.E101.Analysis.RidgeFourSlopes

/-! # A whole-plane zero-one law for three transverse strips

The sets of offsets need not be intervals, periodic, or of finite measure.
The intersections agree only modulo null sets, and no prescribed slice is used.
-/

namespace E101.FitLaw
open MeasureTheory Measure Filter Set
open scoped Topology Pointwise
open E101.Ridge (normal normalChart aeShift)
noncomputable section

abbrev Plane := E101.Ridge.Plane

/-- Periods of a set modulo Lebesgue-null sets. The exceptional set can
change with the period. -/
def aePeriods (B : Set ℝ) : AddSubgroup ℝ where
  carrier := {d | ∀ᵐ y, y + d ∈ B ↔ y ∈ B}
  zero_mem' := by simp
  add_mem' := by
    intro d e hd he
    change ∀ᵐ y, y + d ∈ B ↔ y ∈ B at hd
    change ∀ᵐ y, y + e ∈ B ↔ y ∈ B at he
    change ∀ᵐ y, y + (d+e) ∈ B ↔ y ∈ B
    filter_upwards [aeShift he d, hd] with y h₁ h₂
    simpa only [← add_assoc] using h₁.trans h₂
  neg_mem' := by
    intro d hd
    change ∀ᵐ y, y + d ∈ B ↔ y ∈ B at hd
    change ∀ᵐ y, y + -d ∈ B ↔ y ∈ B
    filter_upwards [aeShift hd (-d)] with y hy
    simpa only [neg_add_cancel_right] using hy.symm

/-- A measurable non-null set preserved mod null by every translation is conull. -/
theorem conull_of_all_aePeriods {B : Set ℝ} (mB : MeasurableSet B) (pos : volume B ≠ 0)
    (per : ∀ d, d ∈ aePeriods B) : ∀ᵐ y, y ∈ B := by
  have H : ∀ᵐ d : ℝ, ∀ᵐ y : ℝ, y+d ∈ B ↔ y ∈ B := ae_of_all _ per
  have hm : MeasurableSet {p : Plane | p.2+p.1 ∈ B ↔ p.2 ∈ B} :=
    (mB.preimage (by fun_prop)).iff (mB.preimage measurable_snd)
  obtain ⟨y, hy, h⟩ := ((frequently_ae_mem_iff.mpr pos).and_eventually ((ae_ae_comm hm).mp H)).exists
  filter_upwards [aeShift h (-y)] with z hz
  simpa only [add_neg_cancel_comm_assoc] using hz.mpr hy

/-- Coordinate form: the strips have offset coordinates `x`, `y`, `x+y`.
This is a statement about the *entire* additive group, not a rectangle. -/
theorem conull_of_pair_strips_add {E : Set Plane} {A B C : Set ℝ}
    (mA : MeasurableSet A) (mB : MeasurableSet B) (pos : volume E ≠ 0)
    (ab : ∀ᵐ p, p ∈ E ↔ p.1 ∈ A ∧ p.2 ∈ B)
    (ac : ∀ᵐ p, p ∈ E ↔ p.1 ∈ A ∧ p.1 + p.2 ∈ C)
    (bc : ∀ᵐ p, p ∈ E ↔ p.2 ∈ B ∧ p.1 + p.2 ∈ C) : ∀ᵐ p, p ∈ E := by
  have posA : ∃ᵐ x, x ∈ A := by
    intro h
    apply pos; apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ab, quasiMeasurePreserving_fst.ae h] with p hp hn using fun he ↦ hn (hp.mp he).1
  have posB : ∃ᵐ y, y ∈ B := by
    intro h
    apply pos; apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ab, quasiMeasurePreserving_snd.ae h] with p hp hn using fun he ↦ hn (hp.mp he).2
  let good (x : ℝ) := ∀ᵐ y, y ∈ B ↔ x+y ∈ C
  have slices : ∀ᵐ x : ℝ, x ∈ A → good x := by
    filter_upwards [ae_ae_of_ae_prod (ab.and ac)] with x hx ha
    filter_upwards [hx] with y ⟨h₁,h₂⟩
    simpa only [ha, true_and] using h₁.symm.trans h₂
  obtain ⟨N, hN, mN, zN⟩ := exists_measurable_superset_of_null (ae_iff.mp slices)
  let D := A \ N
  have hD {x} (hx : x ∈ D) : good x := by
    by_contra hn
    exact hx.2 (hN (fun h ↦ hn (h hx.1)))
  have posD : volume D ≠ 0 := frequently_ae_mem_iff.mp
    (posA.and_eventually (measure_eq_zero_iff_ae_notMem.mp zN))
  have hsub : D - D ⊆ aePeriods B := by
    intro d hd
    obtain ⟨x,hx,z,hz,rfl⟩ := Set.mem_sub.mp hd
    filter_upwards [hD hx, aeShift (hD hz) (x-z)] with y h₁ h₂
    rw [show z+(y+(x-z)) = x+y by ring] at h₂
    exact h₂.trans h₁.symm
  have op := (aePeriods B).isOpen_of_mem_nhds
    (mem_of_superset (sub_mem_nhds_zero_of_addHaar_pos volume D (mA.diff mN) (pos_iff_ne_zero.mpr posD)) hsub)
  have full := IsClopen.eq_univ ⟨(aePeriods B).isClosed_of_isOpen op, op⟩ ⟨0, (aePeriods B).zero_mem⟩
  have allB := conull_of_all_aePeriods mB (frequently_ae_mem_iff.mp posB)
    (fun d ↦ show d ∈ (aePeriods B : Set ℝ) by rw [full]; trivial)
  obtain ⟨x,hx⟩ := (frequently_ae_mem_iff.mpr posD).exists
  have allC : ∀ᵐ z, z ∈ C := by
    have hc : ∀ᵐ y, x+y ∈ C := by filter_upwards [allB,hD hx] with y hy hh using hh.mp hy
    simpa only [add_neg_cancel_comm_assoc] using aeShift hc (-x)
  have sumQMP : QuasiMeasurePreserving (fun p : Plane ↦ p.1+p.2) volume volume := by
    apply MeasureTheory.QuasiMeasurePreserving.prod_of_right (by fun_prop)
    exact ae_of_all _ fun x ↦ (measurePreserving_add_left volume x).quasiMeasurePreserving
  filter_upwards [bc, quasiMeasurePreserving_snd.ae allB, sumQMP.ae allC] with p hp hb hc using hp.mpr ⟨hb,hc⟩

private theorem linearQMP (T : Plane ≃ₗ[ℝ] Plane) : QuasiMeasurePreserving T volume volume :=
  Measure.LinearMap.quasiMeasurePreserving volume T.toLinearMap T.isUnit_det'.ne_zero

/-- **Transverse strip rigidity.** For distinct speeds, a set of positive area
which agrees a.e. with *each* two-strip intersection is conull in the plane. -/
theorem conull_of_pair_strips {v w k : ℝ} (hwv : w ≠ v) (hkw : k ≠ w) (hkv : k ≠ v)
    {E : Set Plane} {A B C : Set ℝ} (mA : MeasurableSet A) (mB : MeasurableSet B)
    (pos : volume E ≠ 0)
    (ab : ∀ᵐ q, q ∈ E ↔ normal v q ∈ A ∧ normal w q ∈ B)
    (ac : ∀ᵐ q, q ∈ E ↔ normal v q ∈ A ∧ normal k q ∈ C)
    (bc : ∀ᵐ q, q ∈ E ↔ normal w q ∈ B ∧ normal k q ∈ C) : ∀ᵐ q, q ∈ E := by
  let u := (w-k)/(w-v)
  let s := (k-v)/(w-v)
  let U := LinearEquiv.smulOfNeZero ℝ ℝ u (div_ne_zero (sub_ne_zero.mpr hkw.symm) (sub_ne_zero.mpr hwv))
  let S := LinearEquiv.smulOfNeZero ℝ ℝ s (div_ne_zero (sub_ne_zero.mpr hkv) (sub_ne_zero.mpr hwv))
  let T := (normalChart v w hwv).trans (U.prodCongr S)
  have xeq (p : Plane) : U.symm p.1 = normal v (T.symm p) := by
    apply U.injective; rw [U.apply_symm_apply]; exact (congrArg Prod.fst (T.apply_symm_apply p)).symm
  have yeq (p : Plane) : S.symm p.2 = normal w (T.symm p) := by
    apply S.injective; rw [S.apply_symm_apply]; exact (congrArg Prod.snd (T.apply_symm_apply p)).symm
  have sumEq (q : Plane) : (T q).1 + (T q).2 = normal k q := by
    change u * normal v q + s * normal w q = normal k q
    dsimp [u,s,normal]; field_simp [sub_ne_zero.mpr hwv]; ring
  have zeq (p : Plane) : p.1 + p.2 = normal k (T.symm p) := by simpa using sumEq (T.symm p)
  have pos' : volume (T.symm ⁻¹' E) ≠ 0 := by
    intro h; apply pos; apply measure_eq_zero_iff_ae_notMem.mpr
    simpa using (linearQMP T).ae (measure_eq_zero_iff_ae_notMem.mp h)
  have h := conull_of_pair_strips_add (A := U.symm ⁻¹' A) (B := S.symm ⁻¹' B) (C := C)
    (mA.preimage U.symm.toLinearMap.continuous_of_finiteDimensional.measurable)
    (mB.preimage S.symm.toLinearMap.continuous_of_finiteDimensional.measurable) pos'
    (by simpa only [mem_preimage,xeq,yeq] using (linearQMP T.symm).ae ab)
    (by simpa only [mem_preimage,xeq,zeq] using (linearQMP T.symm).ae ac)
    (by simpa only [mem_preimage,yeq,zeq] using (linearQMP T.symm).ae bc)
  simpa using (linearQMP T).ae h

/-- Any finite family of pairwise transverse covectors admits one speed
chart. In particular no vertical family is excluded by `conull_of_pair_strips`. -/
private theorem commonChart {I : Type*} [Finite I] [Nontrivial I] {N : I → Plane →ₗ[ℝ] ℝ}
    (trans : Pairwise fun i j ↦ ∀ c : ℝ, N i ≠ c • N j) :
    ∃ (T : Plane ≃ₗ[ℝ] Plane) (k v : I → ℝ), Function.Injective v ∧
      ∀ i q, N i (T q) = k i * normal (v i) q := by
  let bad (i : I) := -(N i (1,0)) / N i (0,1)
  obtain ⟨s,hs⟩ := (finite_range bad).exists_notMem
  have good (i : I) : N i (1,s) ≠ 0 := by
    intro hi
    rw [Ridge.linear_coordinates (N i) (1,s)] at hi
    simp only [smul_eq_mul,one_mul] at hi
    by_cases h : N i (0,1) = 0
    · have hz : N i (1,0) = 0 := by simpa [h] using hi
      obtain ⟨j,hj⟩ := exists_ne i
      apply trans hj.symm 0
      apply LinearMap.ext; intro q; rw [Ridge.linear_coordinates (N i) q,h,hz]; simp
    · apply hs ⟨i,(div_eq_iff h).mpr (by linarith)⟩
  let L := LinearEquiv.refl ℝ ℝ
  let T := (LinearEquiv.prodComm ℝ ℝ ℝ).trans (L.skewProd L (s • LinearMap.id))
  let M (i : I) := (N i).comp T.toLinearMap
  let k (i : I) := M i (0,1)
  let v (i : I) := -(M i (1,0)) / k i
  have hk (i : I) : k i ≠ 0 := by simpa [k,M,T,L,LinearEquiv.skewProd_apply] using good i
  have eqn (i : I) (q : Plane) : N i (T q) = k i * normal (v i) q := by
    change M i q = _; rw [Ridge.linear_coordinates (M i) q]
    change q.1 * M i (1,0) + q.2*k i = k i * (q.2-v i*q.1)
    dsimp only [v]; field_simp [hk i]; ring
  refine ⟨T,k,v,?_,eqn⟩
  intro i j he; by_contra hij; apply trans hij (k i/k j)
  apply LinearMap.ext; intro q; obtain ⟨p,rfl⟩ := T.surjective q
  rw [LinearMap.smul_apply,eqn i,eqn j,he,smul_eq_mul]; field_simp [hk j]

/-- **Intrinsic three-strip theorem.** Each strip is the preimage of a
measurable set by a real covector. No distinguished clock, slope bounds,
or common orientation are needed. Additive offset origins can be absorbed in `D`. -/
theorem conull_of_three_covectors {N : Fin 3 → Plane →ₗ[ℝ] ℝ} {D : Fin 3 → Set ℝ} {E : Set Plane}
    (trans : Pairwise fun i j ↦ ∀ c : ℝ, N i ≠ c • N j) (md : ∀ i, MeasurableSet (D i))
    (pos : volume E ≠ 0) (pair : ∀ i j, i < j → ∀ᵐ q, q ∈ E ↔ N i q ∈ D i ∧ N j q ∈ D j) :
    ∀ᵐ q, q ∈ E := by
  obtain ⟨T,k,v,hv,eqn⟩ := commonChart trans
  let B (i : Fin 3) := (k i * ·) ⁻¹' D i
  have mB (i) : MeasurableSet (B i) := (md i).preimage (measurable_const.mul measurable_id)
  have pos' : volume (T ⁻¹' E) ≠ 0 := by
    intro h; apply pos; apply measure_eq_zero_iff_ae_notMem.mpr
    simpa using (linearQMP T.symm).ae (measure_eq_zero_iff_ae_notMem.mp h)
  have H (i j) (hij : i < j) : ∀ᵐ q, q ∈ T ⁻¹' E ↔ normal (v i) q ∈ B i ∧ normal (v j) q ∈ B j := by
    simpa only [B,mem_preimage,eqn] using (linearQMP T).ae (pair i j hij)
  have h := conull_of_pair_strips (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))
    (mB 0) (mB 1) pos' (H 0 1 (by decide)) (H 0 2 (by decide)) (H 1 2 (by decide))
  simpa using (linearQMP T.symm).ae h

end
end E101.FitLaw
