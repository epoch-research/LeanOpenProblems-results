import Submission.HN.HNDraft.Physical

namespace HNPhysical
open HNProfile HNFlat HNWidth Set MeasureTheory Metric Filter
open scoped Topology
noncomputable section

/-- Borel regions for a merely Lebesgue measurable coloring, chosen as
*subsets* (not arbitrary equivalent representatives) so every physical
point of a labeled region really does have the specified label. -/
structure Regions (c : ℂ → Fin 5) where
  S : Fin 5 → Set ℂ
  meas : ∀ i, MeasurableSet (S i)
  sub : ∀ i, S i ⊆ c ⁻¹' {i}
  aeClass : ∀ i, S i =ᵐ[volume] c ⁻¹' {i}

lemma regions_of_ae {c : ℂ → Fin 5} (hc : AEMeasurable c volume) : Nonempty (Regions c) := by
  choose S hs hm he using fun i : Fin 5 ↦ (hc.nullMeasurable (measurableSet_singleton i)).exists_measurable_subset_ae_eq
  exact ⟨⟨S,hm,hs,he⟩⟩

lemma Regions.total {c : ℂ → Fin 5} (R : Regions c) : ∀ᵐ z ∂volume, ∃! i, z ∈ R.S i := by
  filter_upwards [Filter.eventually_all.mpr R.aeClass] with z hz
  refine ⟨c z,?_,fun j hj ↦ (show c z = j from R.sub j hj).symm⟩
  exact (Iff.of_eq (hz (c z))).mpr (show z ∈ c ⁻¹' {c z} from rfl)

lemma Regions.indep {c : ℂ → Fin 5} (R : Regions c)
    (hc : ∀ x y, ‖x-y‖ = 1 → c x ≠ c y) (i : Fin 5) : UnitIndependent (R.S i) := by
  intro x y hx hy hxy
  exact hc x y (dist_eq_norm x y ▸ hxy) ((show c x = i from R.sub _ hx).trans (show c y = i from R.sub _ hy).symm)

lemma field_ae_eq {S T : Set ℂ} (h : S =ᵐ[volume] T) {r : ℝ} (hr : r ≠ 0) (x : ℂ) :
    field S r x =ᵐ[Bμ] field T r x := by
  have h' := (zoom_qmp x hr).tendsto_ae h
  filter_upwards [ae_restrict_mem (μ := volume) meas_B, ae_restrict_of_ae (s := B) h'] with z hz he
  have hab : zoom x r z ∈ S ↔ zoom x r z ∈ T := Iff.of_eq he
  by_cases hS : zoom x r z ∈ S
  · simp [field,hz,hS,hab.mp hS]
  · simp [field,hz,hS,mt hab.mpr hS]

/-- Disk cycle realized from a Lebesgue measurable proper coloring of the
whole physical plane. We provide Borel-subset representatives for applications
needing pointwise Borel and proper input, and also test convergence for the
fields of the original coloring itself. -/
theorem measurable_cycle (hconn : partitionData.PositiveConnected ang)
    (c : ℂ → Fin 5) (hc : AEMeasurable c volume) (hi : ∀ x y, ‖x-y‖ = 1 → c x ≠ c y)
    {err : ℝ} (he : 0<err) :
    ∃ R : Regions c, ∃ t>0, ∃ r : ℕ → ℝ, ∃ a : ℕ → ℂ, ∃ x ∈ HNMesh.Q, ∃ q : Partition,
      (∀ n, 0<r n) ∧ Tendsto r atTop (𝓝[>] 0) ∧ (∀ n, a n ∈ HNMesh.Q) ∧ Tendsto a atTop (𝓝 x) ∧
      (∀ i, Tests Bμ (fun n ↦ field (R.S i) (r n) (a n)) (q.f i)) ∧
      (∀ i, Tests Bμ (fun n ↦ field (c ⁻¹' {i}) (r n) (a n)) (q.f i)) ∧
      ¬(partitionData.robust ang q t err).IsAcyclic := by
  obtain ⟨R⟩ := regions_of_ae hc
  obtain ⟨t,ht,r,a,x,hx,q,hr,hr',ha,ha',hw,hbad⟩ := physical_cycle hconn R.S R.meas (R.indep hi) R.total he
  refine ⟨R,t,ht,r,a,x,hx,q,hr,hr',ha,ha',hw,?_,hbad⟩
  intro i w hw'
  apply (hw i w hw').congr
  intro n
  exact integral_congr_ae ((field_ae_eq (R.aeClass i) (hr n).ne' (a n)).mul (ae_eq_refl w))

end
end HNPhysical
