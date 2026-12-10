import Submission.HN12.CycleShapes
import Submission.HN11.Connectivity

/-! Locate the missing fifth hue at a compact limit of fixed four-cycle
occurrences, using support assertions directly for the actual class fibers. -/
namespace HNShape
open Filter Set MeasureTheory Metric
open scoped Topology
noncomputable section
variable {K : Set ℂ} {c : ℂ → Hue} {a : ℕ → ℂ} {σ : Equiv.Perm Hue} {G : ℕ → SimpleGraph Hue}

/-- If unit graph traces at convergent roots have the same four-cycle, the
remaining hue is the only possible class with a null ball at the limit. -/
theorem quad_missing {x : ℂ} (ha : Tendsto a atTop (𝓝 x))
    (hs : ∀ n i j, (G n).Adj i j → a n ∈ (volume.restrict (c ⁻¹' {i})).support)
    (hσ : ∀ n, HasCycle (G n) .quad σ)
    (hx : ∃ i, ∃ r > 0, volume ((c ⁻¹' {i}) ∩ ball x r) = 0) :
    ∃ r > 0, ∀ᵐ y ∂volume, y ∈ ball x r → c y ≠ σ 4 := by
  obtain ⟨i,r,hr,hnull⟩ := hx
  have hact (j : Hue) (hj : j.val < 4) : x ∈ (volume.restrict (c ⁻¹' {σ j})).support := by
    apply Measure.isClosed_support.mem_of_tendsto ha
    apply Eventually.of_forall; intro n
    obtain ⟨k,hk⟩ := (hσ n).incident (i := j) hj
    exact hs n (σ j) k hk
  have heq : i = σ 4 := by
    by_contra hn
    have hne : σ.symm i ≠ 4 := fun h ↦ hn (by simpa only [σ.apply_symm_apply] using congrArg σ h)
    have hj : (σ.symm i).val < 4 := by
      have hl := (σ.symm i).isLt
      have hnv : (σ.symm i).val ≠ 4 := fun h ↦ hne (Fin.ext h)
      omega
    have hh := Metric.nhds_basis_ball.mem_measureSupport.mp (hact (σ.symm i) hj) r hr
    rw [σ.apply_symm_apply, Measure.restrict_apply isOpen_ball.measurableSet, inter_comm, hnull] at hh
    exact hh.false
  refine ⟨r,hr,?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy hball hcolor
  exact hy ⟨hcolor.trans heq.symm, hball⟩

/-- Extract both a common root and its fifth-free ball on one subsequence. -/
theorem quad_compact_missing (hK : IsCompact K) (ha : ∀ n, a n ∈ K)
    (hs : ∀ n i j, (G n).Adj i j → a n ∈ (volume.restrict (c ⁻¹' {i})).support)
    (hσ : ∀ n, HasCycle (G n) .quad σ)
    (hmiss : ∀ x ∈ K, ∃ i, ∃ r > 0, volume ((c ⁻¹' {i}) ∩ ball x r) = 0) :
    ∃ x ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 x) ∧
      ∃ r > 0, ∀ᵐ y ∂volume, y ∈ ball x r → c y ≠ σ 4 := by
  obtain ⟨x,hx,φ,hφ,hconv⟩ := hK.tendsto_subseq ha
  exact ⟨x,hx,φ,hφ,hconv,quad_missing hconv (fun n ↦ hs (φ n)) (fun n ↦ hσ (φ n)) (hmiss x hx)⟩

/-- A five-cycle would put all five actual class fibers in the essential germ
of a single root. Thus after the no-full-germ theorem it needs no separate
all-double test. -/
theorem no_pent_germ {x : ℂ} {G : SimpleGraph Hue}
    (hs : ∀ i j, G.Adj i j → x ∈ (volume.restrict (c ⁻¹' {i})).support)
    (hσ : HasCycle G .pent σ) (hx : ∃ i, ∃ r > 0, volume ((c ⁻¹' {i}) ∩ ball x r) = 0) : False := by
  obtain ⟨i,r,hr,hzero⟩ := hx
  obtain ⟨j,hj⟩ := hσ.incident (i := σ.symm i) (σ.symm i).isLt
  have ht := Metric.nhds_basis_ball.mem_measureSupport.mp (hs _ _ hj) r hr
  rw [σ.apply_symm_apply,Measure.restrict_apply isOpen_ball.measurableSet,inter_comm,hzero] at ht
  exact ht.false

/-- Stable original-hue alternatives of a sequence of proper physical traces.
This reindexes the centers and palettes by exactly the SAME strictly increasing
map. In the quadrilateral case the ball at the limit literally misses σ(4)
a.e.; the eventual four endpoint masses need not have any uniform lower bound. -/
theorem compact_alternative {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {P : ℕ → X → Palette} {δ : ℕ → ℝ} (hK : IsCompact K) (ha : ∀ n, a n ∈ K)
    (hT : ∀ n, Trace μ (G n) (P n) (δ n)) (hG : ∀ n, ¬(G n).IsAcyclic)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ n i j, (G n).Adj i j → a n ∈ (volume.restrict (c ⁻¹' {i})).support)
    (hmiss : ∀ x ∈ K, ∃ i, ∃ r > 0, volume ((c ⁻¹' {i}) ∩ ball x r) = 0) :
    ∃ (σ : Equiv.Perm Hue) (φ : ℕ → ℕ), StrictMono φ ∧ ∃ x ∈ K, Tendsto (a ∘ φ) atTop (𝓝 x) ∧
    (Tendsto (fun n ↦ μ.real (errors .tri σ (P (φ n)))) atTop (𝓝 0) ∨
     (Tendsto (fun n ↦ μ.real (errors .quad σ (P (φ n)))) atTop (𝓝 0) ∧
      ∃ r > 0, ∀ᵐ y ∂volume, y ∈ ball x r → c y ≠ σ 4)) := by
  obtain ⟨k,σ,φ,hφ,hc,he,_⟩ := classify_seq hT hG hδ
  obtain ⟨x,hx,ψ,hψ,hal⟩ := hK.tendsto_subseq (fun n ↦ ha (φ n))
  refine ⟨σ,φ ∘ ψ,hφ.comp hψ,x,hx,hal,?_⟩
  cases k with
  | tri => exact .inl (he.comp hψ.tendsto_atTop)
  | quad => exact .inr ⟨he.comp hψ.tendsto_atTop,
      quad_missing hal (fun n ↦ hs (φ (ψ n))) (fun n ↦ hc (ψ n)) (hmiss x hx)⟩
  | pent => exact (no_pent_germ (hs (φ 0)) (hc 0) (hmiss _ (ha _))).elim

end
end HNShape
