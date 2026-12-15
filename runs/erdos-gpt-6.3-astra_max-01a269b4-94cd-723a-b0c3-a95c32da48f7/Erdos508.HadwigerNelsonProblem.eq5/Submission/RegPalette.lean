import Mathlib
import Submission.RegOpen

/-!
Independence tested almost everywhere in the base point and the angle. We can
freely copy points of one independent palette to another when they do not
hit the latter: the added points are already independent of each other.
-/

open MeasureTheory Set Filter
open scoped Real

noncomputable section
namespace HN.Regular

def Apart (E F : Set ℂ) : Prop :=
  ∀ᵐ t ∂volume, ∀ᵐ x ∂volume, x ∈ E → x + dir t ∉ F

variable {E F : Set ℂ}

lemma apart_iff (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Apart E F ↔ ∀ᵐ x ∂volume, x ∈ E → x ∉ hit F := by
  have hm : MeasurableSet {p : ℂ × ℝ | p.1 ∈ E → p.1 + dir p.2 ∉ F} :=
    MeasurableSet.imp (measurable_fst hE)
      ((continuous_fst.add (dir_continuous.comp continuous_snd)).measurable hF).compl
  unfold Apart
  rw [← Measure.ae_ae_comm (p := fun x t ↦ x ∈ E → x + dir t ∉ F) hm]
  simp only [not_hit, eventually_imp_distrib_left]

lemma Apart.symm (h : Apart E F) : Apart F E := by
  filter_upwards [(measurePreserving_add_right volume π).quasiMeasurePreserving.ae h] with t ht
  filter_upwards [(measurePreserving_add_right volume (dir t)).quasiMeasurePreserving.ae ht] with x hx
  intro hxF hxE
  apply hx hxE
  simpa [dir_antipodal] using hxF

lemma Apart.mono {E' F' : Set ℂ} (h : Apart E F) (hE : E' ⊆ E) (hF : F' ⊆ F) : Apart E' F' := by
  filter_upwards [h] with t ht
  filter_upwards [ht] with x hx using fun he hf ↦ hx (hE he) (hF hf)

lemma Apart.mono_ae_right {G : Set ℂ} (h : Apart E F)
    (hG : ∀ᵐ x ∂volume, x ∈ G → x ∈ F) : Apart E G := by
  filter_upwards [h] with t ht
  filter_upwards [ht, (measurePreserving_add_right volume (dir t)).quasiMeasurePreserving.ae hG]
    with x hx hg using fun he hf ↦ hx he (hg hf)

lemma Apart.union (hE : Apart E E) (hF : Apart F F) (h : Apart E F) :
    Apart (E ∪ F) (E ∪ F) := by
  filter_upwards [hE, hF, h, h.symm] with t htE htF ht ht'
  filter_upwards [htE, htF, ht, ht'] with x hxE hxF hx hx'
  rintro (h₁ | h₁) (h₂ | h₂)
  · exact hxE h₁ h₂
  · exact hx h₁ h₂
  · exact hx' h₁ h₂
  · exact hxF h₁ h₂

lemma Apart.enlarge (hF : Apart F F) (hE : Apart E E)
    (hmF : MeasurableSet F) (hmE : MeasurableSet E) :
    Apart (F ∪ (E \ hit F)) (F ∪ (E \ hit F)) := by
  refine hF.union (hE.mono sdiff_subset sdiff_subset) (Apart.symm ?_)
  apply (apart_iff (hmE.diff (measurable_hit hmF)) hmF).mpr
  exact ae_of_all _ fun _ hx ↦ hx.2

lemma apart_of_small (h : ∀ x ∈ E, ∀ y ∈ E, dist x y < 1) : Apart E E := by
  refine ae_of_all _ fun t ↦ ae_of_all _ fun x hx hy ↦ ?_
  exact (h x hx _ hy).ne (by rw [dist_self_add_right, dir_norm])

/-- Open subsets of independent palettes are genuinely independent. -/
lemma Apart.no_unit (h : Apart E E) (hE : IsOpen E) {x y : ℂ}
    (hx : x ∈ E) (hy : y ∈ E) : dist x y ≠ 1 := by
  intro hd
  rw [dist_eq_norm_sub'] at hd
  have he : {t | x + dir t ∈ E}.Nonempty := by
    refine ⟨(y - x).arg, ?_⟩
    change x + dir _ ∈ E
    simpa [dir_arg hd] using hy
  obtain ⟨t, ht, hgood⟩ := (Measure.dense_of_ae h).inter_open_nonempty _
    (hE.preimage (continuous_const.add dir_continuous)) he
  obtain ⟨z, ⟨hz, hz'⟩, hgood'⟩ := (Measure.dense_of_ae hgood).inter_open_nonempty
    (E ∩ (fun w ↦ w + dir t) ⁻¹' E)
    (hE.inter (hE.preimage (continuous_id.add continuous_const))) ⟨x, hx, ht⟩
  exact hgood' hz hz'

end HN.Regular
