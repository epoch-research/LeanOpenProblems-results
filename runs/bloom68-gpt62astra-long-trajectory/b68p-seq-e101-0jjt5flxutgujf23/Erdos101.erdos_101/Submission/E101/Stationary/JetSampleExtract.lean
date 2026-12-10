import Submission.E101.Stationary.JetSampleCompact

/-! # One whole-wire kernel over the entire offset axis

Window compactness is used only on the integer cells `[k,k+1)`. Paste their
regular conditional probabilities by `floor H`, then add adjacent cells and
cut at arbitrary real endpoints (the *limiting* offset marginal is diffuse).
-/
namespace E101.Stationary.JetSample
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Function
open scoped ENNReal ProbabilityTheory BoundedContinuousFunction
noncomputable section

abbrev Wire (A K : Type*) := (ℝ × A) × K

def slab {A K : Type*} (a b : ℝ) : Set (Wire A K) := Prod.fst ⁻¹' offsetSlab a b

theorem measurableSet_slab {A K : Type*} [MeasurableSpace A] [MeasurableSpace K] (a b : ℝ) :
    MeasurableSet (slab (A := A) (K := K) a b) := measurable_fst (measurableSet_offsetSlab a b)

variable {A K : Type*} [MeasurableSpace A] [MeasurableSpace K]

/-- Restriction on a base event commutes with adjoining marks. -/
theorem restrict_compProd_base {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (L : Kernel X Y) [IsSFiniteKernel L] {S : Set X} (hS : MeasurableSet S) :
    (μ ⊗ₘ L).restrict (Prod.fst ⁻¹' S) = (μ.restrict S) ⊗ₘ L := by
  apply Measure.ext_of_lintegral; intro f hf
  rw [← prod_univ, Measure.setLIntegral_compProd hf hS MeasurableSet.univ, Measure.lintegral_compProd hf]
  simp

def wireLaw (ρ : Measure A) (L : Kernel (ℝ × A) K) : Measure (Wire A K) := (volume.prod ρ) ⊗ₘ L

instance (ρ : Measure A) (L : Kernel (ℝ × A) K) : SFinite (wireLaw ρ L) := by unfold wireLaw; infer_instance

@[simp] theorem fst_wireLaw (ρ : Measure A) [SFinite ρ] (L : Kernel (ℝ × A) K) [IsMarkovKernel L] :
    (wireLaw ρ L).fst = volume.prod ρ := Measure.fst_compProd ..

theorem finite_static_slab (ρ : Measure A) [IsFiniteMeasure ρ] (a b : ℝ) :
    (volume.prod ρ) (offsetSlab a b) < ∞ := by
  rw [offsetSlab, ← prod_univ, Measure.prod_prod, Real.volume_Ico]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem finite_wireLaw_slab (ρ : Measure A) [IsFiniteMeasure ρ] (L : Kernel (ℝ × A) K) [IsMarkovKernel L]
    (a b : ℝ) : wireLaw ρ L (slab a b) < ∞ := by
  rw [slab, ← Measure.fst_apply (measurableSet_offsetSlab ..), fst_wireLaw]; exact finite_static_slab ..

/-- Data interface for a fixed sequence of extended lists. Only the static
marginals have a prescribed limit. `cell` is precisely a countable family
of finite-restriction tests as in `IsStripKernel.exists_localWeak_subseq`. -/
structure StaticLimit [TopologicalSpace A] (M : ℕ → Measure (Wire A K)) (ρ : Measure A) : Prop where
  finite : ∀ n a b, (M n).fst (offsetSlab a b) < ∞
  cell : ∀ (k : ℤ) (f : (ℝ × A) →ᵇ ℝ),
    Tendsto (fun n => ∫ x in offsetSlab k (k+1), f x ∂(M n).fst) atTop
      (𝓝 (∫ x in offsetSlab k (k+1), f x ∂volume.prod ρ))

theorem StaticLimit.finite_slab [TopologicalSpace A] {M : ℕ → Measure (Wire A K)} {ρ : Measure A}
    (h : StaticLimit M ρ) (n : ℕ) (a b : ℝ) : M n (slab a b) < ∞ := by
  rw [slab, ← Measure.fst_apply (measurableSet_offsetSlab ..)]; exact h.finite ..

theorem sigmaFinite_of_slab (m : Measure (Wire A K)) (hm : ∀ a b, m (slab a b) < ∞) : SigmaFinite m := by
  refine ⟨⟨⟨fun k : ℕ => slab (-k) k, fun _ => trivial, fun k => hm _ _, ?_⟩⟩⟩
  apply eq_univ_of_forall; intro p
  obtain ⟨k,hk⟩ := exists_nat_gt |p.1.1|
  exact mem_iUnion.mpr ⟨k, (abs_lt.mp hk).1.le, (abs_lt.mp hk).2⟩

/-- Tests retain the offset, the entire (possibly noncompact) code, and the
compact coefficient. All bounded offset windows share the same kernel. -/
def LocalWeak [TopologicalSpace A] [TopologicalSpace K] (M : ℕ → Measure (Wire A K)) (m : Measure (Wire A K)) :=
  ∀ (a b : ℝ) (f : Wire A K →ᵇ ℝ), Tendsto (fun n => ∫ x in slab a b, f x ∂M n) atTop (𝓝 (∫ x in slab a b, f x ∂m))

def windowMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) (h : μ S < ∞) : FiniteMeasure X :=
  ⟨μ.restrict S, isFiniteMeasure_restrict.mpr h.ne⟩

private def paste (L : ℤ → Kernel (ℝ × A) K) : Kernel (ℝ × A) K where
  toFun x := L ⌊x.1⌋ x
  measurable' := (measurable_from_prod_countable_left (f := fun p : (ℝ × A) × ℤ => L p.2 p.1)
    fun i => (L i).measurable).comp (measurable_id.prodMk (Int.measurable_floor.comp measurable_fst))

private instance (L : ℤ → Kernel (ℝ × A) K) [∀ i, IsMarkovKernel (L i)] : IsMarkovKernel (paste L) :=
  ⟨fun x => inferInstanceAs (IsProbabilityMeasure (L ⌊x.1⌋ x))⟩

private theorem split_window (m : Measure (Wire A K)) (hm : ∀ a b, m (slab a b) < ∞) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) : windowMeasure m _ (hm a c) = windowMeasure m _ (hm a b) + windowMeasure m _ (hm b c) := by
  apply FiniteMeasure.toMeasure_injective
  change m.restrict (slab a c) = m.restrict (slab a b) + m.restrict (slab b c)
  have hu : slab (A := A) (K := K) a c = slab a b ∪ slab b c :=
    congrArg ((fun p : Wire A K => p.1.1) ⁻¹' ·) (Ico_union_Ico_eq_Ico hab hbc).symm
  rw [hu]; exact Measure.restrict_union (Disjoint.preimage (fun p : Wire A K => p.1.1) Ico_disjoint_Ico_same) (measurableSet_slab ..)

variable [TopologicalSpace A] [PolishSpace A] [BorelSpace A]
  [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K] [BorelSpace K]

private theorem localWeak_of_cells (M : ℕ → Measure (Wire A K)) (ρ : Measure A) [IsFiniteMeasure ρ]
    (L : Kernel (ℝ × A) K) [IsMarkovKernel L] (hm : ∀ n a b, M n (slab a b) < ∞)
    (hc : ∀ k : ℤ, Tendsto (fun n => windowMeasure (M n) _ (hm n k (k+1))) atTop
      (𝓝 (windowMeasure (wireLaw ρ L) _ (finite_wireLaw_slab ρ L k (k+1))))) :
    LocalWeak M (wireLaw ρ L) := by
  let μ := wireLaw ρ L
  have hμ := finite_wireLaw_slab ρ L
  have hall (k : ℤ) (t : ℕ) : Tendsto (fun n => windowMeasure (M n) _ (hm n k (k+t))) atTop
      (𝓝 (windowMeasure μ _ (hμ k (k+t)))) := by
    induction t with
    | zero =>
      have h0 (m : Measure (Wire A K)) (hf : m (slab k (k+(0:ℕ))) < ∞) : windowMeasure m _ hf = (0 : FiniteMeasure (Wire A K)) := by
        apply FiniteMeasure.toMeasure_injective
        change m.restrict (slab k (k+(0:ℕ))) = 0
        simp [slab,offsetSlab]
      simp only [h0, tendsto_const_nhds]
    | succ t ih =>
      have h := ih.add (hc (k+t))
      push_cast at h ⊢
      have e (m : Measure (Wire A K)) (hm') := split_window m hm' (le_add_of_nonneg_right (Nat.cast_nonneg t) : (k:ℝ) ≤ k+t) (by linarith : (k:ℝ)+t ≤ k+t+1)
      simpa only [← add_assoc, e _ (hm _), e _ hμ, μ] using h
  intro a b f
  obtain ⟨k,hk⟩ := exists_int_lt a
  obtain ⟨t,ht⟩ := exists_nat_gt (b-k)
  have sub : slab (A := A) (K := K) a b ⊆ slab k (k+t) :=
    preimage_mono (preimage_mono (Ico_subset_Ico hk.le (by linarith)))
  have hbd : μ (frontier (slab a b)) = 0 := by
    unfold slab
    rw [← prod_univ]
    rw [frontier_prod_univ_eq, prod_univ, ← Measure.fst_apply isClosed_frontier.measurableSet, fst_wireLaw]
    rw [offsetSlab, ← prod_univ]
    rw [frontier_prod_univ_eq, Measure.prod_prod]
    by_cases hab : a < b
    · rw [frontier_Ico hab, (Set.toFinite ({a,b} : Set ℝ)).countable.measure_zero volume, zero_mul]
    · simp [Ico_eq_empty hab]
  have hh := CrossWeakTools.tendsto_cut (hall k t) (measurableSet_slab a b)
    (Measure.restrict_le_self.absolutelyContinuous hbd)
  simpa only [CrossWeakTools.cut, windowMeasure, FiniteMeasure.toMeasure_mk, Measure.restrict_restrict_of_subset sub] using
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hh f

/-- The whole-list extraction. For every role `i` the limiting static
marginal is *exactly* `volume.prod (ρ i)` (`fst_wireLaw`), even for a zero
role. Jets may vary arbitrarily with the list and with its scale. -/
theorem exists_local_kernel_subseq {I : Type*} [Countable I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, PolishSpace (E i)]
    [∀ i, BorelSpace (E i)] [Nonempty K]
    (M : ∀ i, ℕ → Measure (Wire (E i) K)) (ρ : ∀ i, Measure (E i)) [∀ i, IsFiniteMeasure (ρ i)]
    (h : ∀ i, StaticLimit (M i) (ρ i)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ L : ∀ i, Kernel (ℝ × E i) K, (∀ i, IsMarkovKernel (L i)) ∧
      ∀ i, LocalWeak (M i ∘ s) (wireLaw (ρ i) (L i)) := by
  let P (z : I × ℤ) n := windowMeasure (M z.1 n) _ ((h z.1).finite_slab n z.2 (z.2+1))
  let m (z : I × ℤ) := windowMeasure (volume.prod (ρ z.1)) _ (finite_static_slab _ z.2 (z.2+1))
  have hP (z) : Tendsto (fun n => (P z n).map Prod.fst) atTop (𝓝 (m z)) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr; intro f
    change Tendsto (fun n => ∫ x, f x ∂((M z.1 n).restrict (slab z.2 (z.2+1))).map Prod.fst) _ _
    simpa only [m, windowMeasure, FiniteMeasure.toMeasure_mk, Measure.fst,
      Measure.restrict_map measurable_fst (measurableSet_offsetSlab ..), slab] using (h z.1).cell z.2 f
  obtain ⟨s,hs,H⟩ := exists_joint_finite_subseq P m hP
  choose q hq hlim using H
  let := metrizableSpaceMetric K
  let L (i : I) (k : ℤ) := (q (i,k) : Measure (Wire (E i) K)).condKernel
  have (i : I) (k : ℤ) : IsMarkovKernel (L i k) := inferInstanceAs (IsMarkovKernel (Measure.condKernel _))
  refine ⟨s,hs,fun i => paste (L i),fun i => inferInstance, fun i => ?_⟩
  apply localWeak_of_cells _ _ _ (fun n => (h i).finite_slab (s n)); intro k
  change Tendsto (P (i,k) ∘ s) atTop _
  suffices e : windowMeasure (wireLaw (ρ i) (paste (L i))) _ (finite_wireLaw_slab _ _ k (k+1)) = q (i,k) by
    rw [e]; exact hlim _
  apply FiniteMeasure.toMeasure_injective
  change (wireLaw (ρ i) (paste (L i))).restrict (Prod.fst ⁻¹' offsetSlab k (k+1)) = _
  rw [wireLaw, restrict_compProd_base _ _ (measurableSet_offsetSlab ..)]
  refine (Measure.compProd_congr (η := L i k) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume.prod (ρ i)) (measurableSet_offsetSlab k (k+1))] with x hx
    change L i ⌊x.1⌋ x = L i k x
    rw [Int.floor_eq_on_Ico k _ hx]
  · change (m (i,k) : Measure _) ⊗ₘ L i k = _
    rw [← hq]; exact Measure.disintegrate ..

end
end E101.Stationary.JetSample
