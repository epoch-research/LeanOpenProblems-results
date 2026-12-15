import Submission.Spectrum
import Submission.Transfer
import Submission.Projected

/-!
# From discrete colorings to continuous random paint

Each color is replaced by its own unit coordinate vector. Averages of those
vectors belong to the probability simplex. Applying the transfer lemma to
the spectral representation gives a continuous map from the plane to `L²`
with simplex-valued fibers and orthogonality across unit edges.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace HN.Harm

abbrev Pigment := EuclideanSpace ℝ (Fin 5)

def simplex : Set Pigment := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

@[fun_prop] lemma pigment_coord (i : Fin 5) : Continuous (fun p : Pigment => p i) :=
  PiLp.continuous_apply 2 _ _

lemma simplex_closed : IsClosed simplex := by
  rw [simplex,ofPred_and,ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (pigment_coord i)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ => pigment_coord i) continuous_const)

private lemma simplex_convex : Convex ℝ simplex := by
  rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩ a b ha hb h
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp',hq',mul_one,h]

abbrev Canvas (σ : Measure Config) := Lp Pigment 2 σ

def paintings (σ : Measure Config) : Set (Canvas σ) := {v | ∀ᵐ c ∂σ, v c ∈ simplex}

private lemma paintings_closed (σ : Measure Config) : IsClosed (paintings σ) := by
  apply isSeqClosed_iff_isClosed.mp
  intro f p hf ht
  obtain ⟨k,-,h⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have he : ∀ᵐ c ∂σ, ∀ n, f n c ∈ simplex := ae_all_iff.mpr hf
  filter_upwards [h,he] with c hc hs
  exact simplex_closed.mem_of_tendsto hc (.of_forall fun n => hs (k n))

private lemma paintings_convex (σ : Measure Config) : Convex ℝ (paintings σ) := by
  intro p hp q hq a b ha hb h
  filter_upwards [hp,hq,Lp.coeFn_add (a • p) (b • q),Lp.coeFn_smul a p,Lp.coeFn_smul b q]
    with c hc hd he hf hg
  rw [he,Pi.add_apply,hf,hg]
  exact simplex_convex hc hd ha hb h

private def tint (z : A) (c : Config) : Pigment := EuclideanSpace.single (c z) 1

private lemma tint_mem (z : A) (c : Config) : tint z c ∈ simplex := by
  constructor
  · intro i
    rw [tint,PiLp.single_apply]
    split <;> norm_num
  · simp [tint]

variable {σ : Measure Config} [IsProbabilityMeasure σ]

private lemma tint_memLp (σ : Measure Config) [IsProbabilityMeasure σ] (z : A) :
    MemLp (tint z) 2 σ := by
  have hc : Continuous (tint z) :=
    (continuous_of_discreteTopology (f := fun i : Fin 5 => (EuclideanSpace.single i 1 : Pigment))).comp
      (continuous_apply z : Continuous fun c : Config => c z)
  exact .of_bound hc.aestronglyMeasurable 1 (.of_forall fun c => by simp [tint])

private def color (σ : Measure Config) [IsProbabilityMeasure σ] (z : A) : Canvas σ :=
  (tint_memLp σ z).toLp _

private lemma color_ae (z : A) : (color σ z : Config → Pigment) =ᵐ[σ] tint z :=
  (tint_memLp σ z).coeFn_toLp

private lemma inner_color (σ : Measure Config) [IsProbabilityMeasure σ] (z w : A) :
    ⟪color σ z,color σ w⟫ = ∫ c, same w z c ∂σ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [color_ae z,color_ae w] with c h₁ h₂
  rw [h₁,h₂,tint,tint,EuclideanSpace.inner_single_left,PiLp.single_apply]
  simp [same,eq_comm]

theorem Model.picture {f : A → ℝ} (h : Model σ f) :
    ∃ G : ℂ → Canvas σ, Continuous G ∧ (∀ x, G x ∈ paintings σ) ∧
      ∀ x u : ℂ, ‖u‖ = 1 → ⟪G x,G (x+u)⟫ = 0 := by
  obtain ⟨μ,hμ,hr,he⟩ := h.spectrum
  have h0 : (∫ χ, ev 1 χ ∂μ) = 0 := by rw [he,h.unit_zero,Complex.ofReal_zero]
  obtain ⟨m,F,hc,ht,ho⟩ := hr.project h0
  have gram (z w : A) : ⟪color σ z,color σ w⟫ = ⟪mode μ z,mode μ w⟫ := by
    rw [inner_color,inner_mode,h.gram,he,Complex.ofReal_re]
  refine transfer gram (paintings_closed σ) (paintings_convex σ) ?_ hc ht ho
  intro z
  filter_upwards [color_ae z] with c h
  rw [h]
  exact tint_mem z c

end HN.Harm
