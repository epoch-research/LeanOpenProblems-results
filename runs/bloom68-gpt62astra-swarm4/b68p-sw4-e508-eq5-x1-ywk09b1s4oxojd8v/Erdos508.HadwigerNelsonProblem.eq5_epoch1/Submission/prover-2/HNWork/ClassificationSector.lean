import Submission.HNWork.ClassificationClosure
import Submission.HNWork.SubspaceRigidity

/-! # A common projection sector (§3)

Countably many closure implications suffice to realize the events as rational
submodule membership on a single conull set. Completing the family by the zero
submodule off a measurable conull core gives genuinely measurable membership. -/
noncomputable section
open Set MeasureTheory Filter
namespace HNWork.Classification
open HNWork.Stationary HNWork.Dual HNWork.Micro HNWork.SubspaceRigidity

variable {μ : Measure YΩ} [IsFiniteMeasure μ]

private theorem ae_is_subspace (hμ : RotationInvariant μ) :
    ∀ᵐ x ∂μ, ∃ S : Submodule ℚ Ω, ∀ t : Ω, t ∈ S ↔ x ∈ event μ t := by
  have hsub : ∀ᵐ x ∂μ, ∀ s t : Ω, x ∈ event μ s ∩ event μ t → x ∈ event μ (s-t) :=
    ae_all_iff.mpr fun s ↦ ae_all_iff.mpr fun t ↦ event_sub_ae hμ s t
  have hsat : ∀ᵐ x ∂μ, ∀ n : {k : ℕ // k ≠ 0}, ∀ t : Ω, x ∈ event μ (n.val • t) → x ∈ event μ t :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun t ↦ event_of_nsmul_ae hμ n.property t
  filter_upwards [event_zero_ae hμ, hsub, hsat] with x h0 hs hn
  let S := AddSubgroup.ofSub {t | x ∈ event μ t} ⟨0,h0⟩ (fun s hs' t ht ↦ by
    simpa only [mem_ofPred_eq, ← sub_eq_add_neg] using hs s t ⟨hs',ht⟩)
  have hq (q : ℚ) (t : Ω) (ht : t ∈ S) : q • t ∈ S := by
    apply hn ⟨q.den,q.den_nz⟩ (q • t)
    have he : q.den • (q • t) = q.num • t := by
      rw [← smul_assoc, nsmul_eq_mul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    rw [show (⟨q.den,q.den_nz⟩ : {k : ℕ // k ≠ 0}).val = q.den from rfl, he]
    exact S.zsmul_mem ht _
  exact ⟨{ S.toAddSubmonoid with smul_mem' := fun q {t} ht ↦ hq q t ht }, fun _ ↦ Iff.rfl⟩

/-- There is one measurable-membership field, with correctness simultaneous in
all indices. No measurable structure on the space of submodules is needed. -/
theorem exists_submodule_field (hμ : RotationInvariant μ) :
    ∃ W : YΩ → Submodule ℚ Ω, MeasurableMembership W ∧
      ∀ᵐ x ∂μ, ∀ t : Ω, t ∈ W x ↔ x ∈ event μ t := by
  classical
  obtain ⟨G,hG,hGm,hS⟩ := (ae_is_subspace hμ).exists_measurable_mem
  let W (x : YΩ) : Submodule ℚ Ω := if hx : x ∈ G then (hS x hx).choose else ⊥
  have hw (x : YΩ) (hx : x ∈ G) (t : Ω) : t ∈ W x ↔ x ∈ event μ t := by
    simpa only [W, dif_pos hx] using (hS x hx).choose_spec t
  refine ⟨W, fun t ↦ ?_, (show ∀ᵐ x ∂μ, x ∈ G from hG).mono hw⟩
  by_cases ht : t = 0
  · simp [ht]
  · have he : {x | t ∈ W x} = G ∩ event μ t := by
      ext x; by_cases hx : x ∈ G
      · simpa only [mem_ofPred_eq, mem_inter_iff, hx, true_and] using hw x hx t
      · simp [W,hx,ht]
    rw [he]; exact hGm.inter (measurableSet_event _ _)

/-- Every nonzero projection has the same atomic event, modulo the original law. -/
theorem event_ae_eq_one (hμ : RotationInvariant μ) {t : Ω} (ht : t ≠ 0) :
    event μ t =ᵐ[μ] event μ 1 := by
  obtain ⟨W,hm,hw⟩ := exists_submodule_field hμ
  have hr : RotationInvariantLaw μ W := by
    apply rotationInvariantLaw_of_reindex hm; intro u
    refine ⟨dualRotate u, hμ u, fun z ↦ ?_⟩
    filter_upwards [hw, (hμ u).quasiMeasurePreserving.ae hw] with x hx hrx
    have he : dualRotate u x ∈ event μ z ↔ x ∈ event μ ((u : Ω)*z) :=
      Set.ext_iff.mp (preimage_event_rotate hμ u z) x
    exact (hrx z).trans (he.trans (hx _).symm)
  filter_upwards [hw, ae_mem_iff_one hm hr ht] with x hx he
  exact propext ((hx t).symm.trans (he.trans (hx 1)))

theorem unit_ne_zero (u : U) : (u : Ω) ≠ 0 := by
  have h := mem_sphere_zero_iff_norm.mp u.property
  exact norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)

theorem preimage_event_one_ae (hμ : RotationInvariant μ) (u : U) :
    dualRotate u ⁻¹' event μ 1 =ᵐ[μ] event μ 1 := by
  rw [preimage_event_rotate hμ, mul_one]; exact event_ae_eq_one hμ (unit_ne_zero _)

end HNWork.Classification
