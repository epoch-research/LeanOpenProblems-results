import Submission.DensityDisk
/-! Borel independent representatives and the passage from three open supports to good centers. -/
open scoped Topology ENNReal
open Set Filter MeasureTheory Metric
namespace HN.DensityShell

lemma extract_classes {c d : ℂ → Fin 5} (hc : Measurable c) (hd : d =ᵐ[volume] c)
    (hproper : ∀ x y : ℂ, ‖x-y‖=1 → d x ≠ d y) :
    ∃ S : Fin 5 → Set ℂ, (∀ i, MeasurableSet (S i)) ∧ (∀ i, Independent (S i)) ∧
      (∀ᵐ x ∂volume, ∀ i, x∈S i ↔ d x=i) ∧
      ∀ i, volume.restrict (S i) = volume.restrict {x | c x=i} := by
  classical
  obtain ⟨D, hD, hDmeas, hD0⟩ := exists_measurable_superset_of_null (ae_iff.mp hd)
  have he : ∀ x ∉ D, d x = c x := by
    intro x hx; by_contra h; exact hx (hD h)
  have hnot : ∀ᵐ x ∂volume, x ∉ D := by rw [ae_iff]; simpa only [Classical.not_not,Set.ofPred_mem_eq] using hD0
  refine ⟨fun i ↦ {x | c x=i} \ D, fun i ↦ (measurableSet_preimage hc (.singleton i)).diff hDmeas, ?_, ?_, ?_⟩
  · intro i x y hx hy hxy
    exact hproper x y hxy ((he x hx.2).trans <| hx.1.trans <| hy.1.symm.trans (he y hy.2).symm)
  · filter_upwards [hnot] with x hx i; simp [hx, he x hx]
  · intro i
    apply Measure.restrict_congr_set
    filter_upwards [hnot] with x hx; exact propext ⟨And.left, fun h ↦ ⟨h,hx⟩⟩

def Good (S : Fin 5 → Set ℂ) (a b : Fin 5) (x : ℂ) : Prop :=
  ∀ i, i ≠ a → i ≠ b → absent (S i) x

lemma other_two : ∀ i j k : Fin 5, i ≠ j → j ≠ k → k ≠ i →
    ∃ a b : Fin 5, a ≠ b ∧ ∀ h, h ≠ a → h ≠ b → h=i ∨ h=j ∨ h=k := by decide

lemma aeGood_of_triple (S : Fin 5 → Set ℂ) (hm : ∀ i, MeasurableSet (S i))
    (hI : ∀ i, Independent (S i)) (i j k : Fin 5) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (h : (interior (volume.restrict (S i)).support ∩ interior (volume.restrict (S j)).support ∩
      interior (volume.restrict (S k)).support).Nonempty) :
    ∃ (a b : Fin 5) (U : Set ℂ), a ≠ b ∧ IsOpen U ∧ U.Nonempty ∧
      {p : U | ∀ᵐ u : Ang, Good S a b (p.val+dir u)} ∈ residual U := by
  let U := interior (volume.restrict (S i)).support ∩ interior (volume.restrict (S j)).support ∩
    interior (volume.restrict (S k)).support
  have hU : IsOpen U := (isOpen_interior.inter isOpen_interior).inter isOpen_interior
  obtain ⟨a,b,hab,ha⟩ := other_two i j k hij hjk hki
  have hcontain (t : Fin 5) (hta : t ≠ a) (htb : t ≠ b) : U ⊆ (volume.restrict (S t)).support := by
    intro z ⟨⟨hi,hj⟩,hk⟩; rcases ha t hta htb with h|h|h <;> subst t
    · exact interior_subset hi
    · exact interior_subset hj
    · exact interior_subset hk
  have hal (t : Fin 5) : ∀ᶠ p : U in residual U, t ≠ a → t ≠ b → ∀ᵐ u : Ang, absent (S t) (p.val+dir u) := by
    by_cases ha' : t = a
    · simp [ha']
    by_cases hb' : t = b
    · simp [hb']
    have hm' := residual_nearFull (s:=S t) hU (fun V hv hn hs ↦ by
      obtain ⟨v,hv'⟩ := hn
      have ht := ((volume.restrict (S t)).mem_support_iff_forall v).1 (hcontain t ha' hb' (hs hv')) V (hv.mem_nhds hv')
      simpa only [Measure.restrict_apply hv.measurableSet,inter_comm V] using ht)
    filter_upwards [hm'] with p hp _ _
    exact ae_absent_of_nearFull (hm t) (hI t) hp
  refine ⟨a,b,U,hab,hU,h,?_⟩
  filter_upwards [eventually_all.mpr hal] with p hp
  apply ae_all_iff.2; intro t
  by_cases ha' : t = a
  · simp [ha']
  by_cases hb' : t = b
  · simp [hb']
  filter_upwards [hp t ha' hb'] with u hu _ _; exact hu
end HN.DensityShell
