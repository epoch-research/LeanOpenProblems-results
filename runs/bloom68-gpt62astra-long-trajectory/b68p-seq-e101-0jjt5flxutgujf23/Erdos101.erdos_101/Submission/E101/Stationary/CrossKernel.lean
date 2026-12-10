import Submission.E101.Stationary.CrossGeometry

/-! # Joint measurability of the actual sample product

There is no global s-finite-kernel assumption. On clipped slabs use the finite
product pi-system argument; exhaust pairs by disjoint measurable pieces. This
produces a measurable kernel version, equal **as a measure** off one null set.
-/

namespace E101.Stationary
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
noncomputable section

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  {v : A → ℝ} {w : B → ℝ}

/-- A pointwise finite restriction with *no* bound uniform in the sample. -/
private def localSlab (ν : Kernel Ω (ℝ × A)) (D : ℝ) : Kernel Ω (ℝ × A) := by
  classical
  exact { toFun := fun x => if ν x (offsetSlab (-D) D) < ∞ then (ν x).restrict (offsetSlab (-D) D) else 0
          measurable' := Measurable.ite (measurableSet_lt (ν.measurable_coe (measurableSet_offsetSlab _ _)) measurable_const)
            (ν.restrict (measurableSet_offsetSlab (-D) D)).measurable measurable_const }

private theorem localSlab_finite (ν : Kernel Ω (ℝ × A)) (D : ℝ) (x : Ω) : IsFiniteMeasure (localSlab ν D x) := by
  classical
  change IsFiniteMeasure (if _ then _ else _)
  split_ifs with h
  · exact isFiniteMeasure_restrict.mpr h.ne
  · infer_instance

private theorem measurable_sample_product {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Kernel Ω X) (Q : Kernel Ω Y) [∀ x, IsFiniteMeasure (P x)] [∀ x, IsFiniteMeasure (Q x)] :
    Measurable fun x => (P x).prod (Q x) := by
  apply Measure.measurable_of_measurable_coe; intro s hs
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    obtain ⟨s, hs, t, ht, rfl⟩ := hs
    simp only [Measure.prod_prod]; exact (P.measurable_coe hs).mul (Q.measurable_coe ht)
  | compl s hs ih =>
    simp_rw [measure_compl hs (measure_ne_top _ _), ← univ_prod_univ, Measure.prod_prod]
    exact ((P.measurable_coe .univ).mul (Q.measurable_coe .univ)).sub ih
  | iUnion f hd hf ih => simp_rw [measure_iUnion hd hf]; exact Measurable.tsum ih

variable [AddAction (ℤ × ℤ) Ω] {μ : Measure Ω} {ν : Kernel Ω (ℝ × A)} {κ : Kernel Ω (ℝ × B)}
  (K : IsStripKernel μ ν v) (L : IsStripKernel μ κ w)
include K L

theorem IsStripKernel.aemeasurable_wirePairs : AEMeasurable (fun x => (ν x).prod (κ x)) μ := by
  classical
  let S (i : ℕ) : Set (WirePairs A B) := offsetSlab (-i) i ×ˢ offsetSlab (-i) i
  have hm (i : ℕ) : MeasurableSet (S i) := (measurableSet_offsetSlab _ _).prod (measurableSet_offsetSlab _ _)
  let P (i : ℕ) := localSlab ν i; let Q (i : ℕ) := localSlab κ i
  let M (i : ℕ) : Kernel Ω (WirePairs A B) := by
    let _ : ∀ x, IsFiniteMeasure (P i x) := localSlab_finite _ _
    let _ : ∀ x, IsFiniteMeasure (Q i x) := localSlab_finite _ _
    exact ⟨fun x => (P i x).prod (Q i x), measurable_sample_product _ _⟩
  let J := Kernel.sum fun i => (M i).restrict (MeasurableSet.disjointed hm i)
  refine J.measurable.aemeasurable.congr ?_
  filter_upwards [K.ae_locallyFinite,L.ae_locallyFinite] with x hx hy
  let _ := sigmaFinite_of_offsetSlab hx; let _ := sigmaFinite_of_offsetSlab hy
  have he (i : ℕ) : M i x = ((ν x).prod (κ x)).restrict (S i) := by
    simp only [M, P, Q, localSlab, Kernel.coe_mk, hx, hy, if_true, Measure.prod_restrict, S]
  have hU : ⋃ i, S i = univ := by
    apply eq_univ_of_forall; intro p
    obtain ⟨i,hi⟩ := exists_nat_gt (max |p.1.1| |p.2.1|)
    obtain ⟨ha,hb⟩ := abs_lt.mp ((le_max_left ..).trans_lt hi)
    obtain ⟨hc,hd⟩ := abs_lt.mp ((le_max_right ..).trans_lt hi)
    exact mem_iUnion.mpr ⟨i,⟨ha.le,hb⟩,hc.le,hd⟩
  simp only [J, Kernel.sum_apply, Kernel.restrict_apply, he, Measure.restrict_restrict_of_subset (disjointed_subset S _),
    ← Measure.restrict_iUnion (disjoint_disjointed S) (MeasurableSet.disjointed hm), iUnion_disjointed, hU, Measure.restrict_univ]

theorem IsStripKernel.aemeasurable_crossing : AEMeasurable (fun x => crossing v w (ν x) (κ x)) μ :=
  (Measure.measurable_map _ (measurable_crossMap K.measurable_speed L.measurable_speed)).comp_aemeasurable (K.aemeasurable_wirePairs L)

theorem IsStripKernel.ae_crossShift (sep : Transverse v w) (g : ℤ × ℤ) : ∀ᵐ x ∂μ,
    crossing v w (ν (g +ᵥ x)) (κ (g +ᵥ x)) = (crossing v w (ν x) (κ x)).map (crossShift g) := by
  filter_upwards [K.map_shift g, L.map_shift g, K.ae_locallyFinite, L.ae_locallyFinite] with x h₁ h₂ hx hy
  let _ := sigmaFinite_of_offsetSlab hx; let _ := sigmaFinite_of_offsetSlab hy
  rw [h₁,h₂,crossing_shift K.measurable_speed L.measurable_speed sep]

end
end E101.Stationary
