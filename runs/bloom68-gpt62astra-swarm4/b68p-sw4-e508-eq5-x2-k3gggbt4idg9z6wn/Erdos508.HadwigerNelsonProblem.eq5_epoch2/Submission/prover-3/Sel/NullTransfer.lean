import Submission.Sel.SharpTransfer
import Submission.Sel.SeamExact

/-! Transfer of a pure obstruction by a common planar translation. The origin can
be singular, so first move a finite certificate into the interior of the pure
mask. The angular exceptional sets then cost only a planar null set. -/
namespace HNSel
open Set Filter MeasureTheory
open scoped Topology

namespace NullTransfer
open Sharp

/-- Away from zero, parallel summands in an opposite-arc representation would
have to coincide, which is excluded even for different lifts of one angle. -/
lemma interior_of_ne_zero {s : Pure} {z : ℂ} (hz : z ∈ s.mask) (h₀ : z ≠ 0) :
    z ∈ interior s.mask := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hz
  apply inner_regular (b := true) ha hb
  rw [Seam.det_ph]
  intro hs
  have he : phase b = phase a * phase (b-a) := by rw [← ph_add]; congr 1; ring
  rcases Real.sin_eq_zero_iff_cos_eq.mp hs with hc | hc
  · have h : phase (b-a) = 1 := Complex.ext (by simp [hc]) (by simp [hs])
    rw [h, mul_one] at he
    exact disjoint_left.mp s.disjoint_sets ((Seam.arc_of_phase_eq s true he).mpr ha) hb
  · have h : phase (b-a) = -1 := Complex.ext (by simp [hc]) (by simp [hs])
    exact h₀ (by rw [he, h]; simp)

/-- Bend an antipodal pair slightly, staying in its two open arcs. Its sum
approaches zero through transverse (hence interior) sites. -/
lemma zero_mem_closure_interior {s : Pure} (hz : (0 : ℂ) ∈ s.mask) :
    (0 : ℂ) ∈ closure (interior s.mask) := by
  obtain ⟨a, ha, _⟩ := hz
  have hb : a + Real.pi ∈ s.neg := (arc_pi s true a).mpr ha
  let z (t : ℝ) := phase a + phase (a + Real.pi + t)
  have hz₀ : z 0 = 0 := by simp [z, ph_add, ph_pi]
  have hlim : Tendsto z (𝓝[>] 0) (𝓝 0) := by
    rw [← hz₀]; exact (show Continuous z by dsimp [z]; fun_prop).continuousAt.continuousWithinAt
  have ht : Tendsto (fun t : ℝ => a + Real.pi + t) (𝓝[>] 0) (𝓝 (a + Real.pi)) := by
    have H := (continuous_const_add (a + Real.pi)).tendsto (0 : ℝ)
    rw [add_zero] at H
    exact H.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto hlim
  filter_upwards [ht.eventually (s.neg_open.mem_nhds hb), self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (gt_mem_nhds Real.pi_pos).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with t hneg hpos hlt
  apply inner_regular (b := true) ha hneg
  rw [Seam.det_ph, show a + Real.pi + t - a = t + Real.pi by ring, Real.sin_add_pi]
  exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'

/-- Arbitrarily small common translations place the entire finite set in the
interior. All the nonzero sites remain interior while the origin is moved. -/
lemma finite_interior_translates {s : Pure} (F : Finset ℂ) (hF : (F : Set ℂ) ⊆ s.mask) :
    ∃ᶠ w : ℂ in 𝓝 0, ∀ x ∈ F, w + x ∈ interior s.mask := by
  classical
  have hoff : ∀ᶠ w : ℂ in 𝓝 0, ∀ x ∈ F.erase 0, w + x ∈ interior s.mask := by
    rw [eventually_all_finset]
    intro x hx
    obtain ⟨hn, hmem⟩ := Finset.mem_erase.mp hx
    have ht : Tendsto (fun w : ℂ => w + x) (𝓝 0) (𝓝 x) := by
      simpa using (continuous_id.add_const x).tendsto 0
    exact ht.eventually (isOpen_interior.mem_nhds (interior_of_ne_zero (hF hmem) hn))
  have hcenter : ∃ᶠ w : ℂ in 𝓝 0, (0 : ℂ) ∈ F → w ∈ interior s.mask := by
    by_cases h : (0 : ℂ) ∈ F
    · simpa only [h, true_implies] using
        mem_closure_iff_frequently.mp (zero_mem_closure_interior (hF h))
    · simp [h]
  apply (hcenter.and_eventually hoff).mono
  intro w ⟨hw, h⟩ x hx
  by_cases h₀ : x = 0
  · subst x; simpa using hw hx
  · exact h x (Finset.mem_erase.mpr ⟨h₀, hx⟩)

/-- Almost-everywhere angular inclusions give a planar almost-everywhere
inclusion of masks, without measurability assumptions on any of the sets. -/
lemma ae_atomMask_mono {P Q A B : Set ℝ} (hp : ∀ᵐ t, t ∈ P → t ∈ A)
    (hq : ∀ᵐ t, t ∈ Q → t ∈ B) :
    ∀ᵐ z, z ∈ atomMask P Q → z ∈ atomMask A B := by
  let E := {t : ℝ | ¬ ((t ∈ P → t ∈ A) ∧ (t ∈ Q → t ∈ B))}
  have hE : volume E = 0 := ae_iff.mp (hp.and hq)
  let f (p : ℂ) := phase p.im + phase p.re
  have hf : Differentiable ℝ f := by unfold f phase; fun_prop
  have hbad : volume (f '' (Complex.im ⁻¹' E)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf.differentiableOn
      (PosBoundary.null_im_preimage hE)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hbad] with z hz h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  -- Either bad slot puts the sum in the same null image, by commutativity.
  have haE : a ∉ E := fun he => hz ⟨⟨b, a⟩, he, rfl⟩
  have hbE : b ∉ E := fun he => hz ⟨⟨a, b⟩, he, add_comm ..⟩
  exact ⟨a, (not_not.mp haE).1 ha, b, (not_not.mp hbE).2 hb, rfl⟩

/-- A positive-outer-measure set of translations places the finite certificate
inside the actual mask and avoids the specified planar null set at every site. -/
lemma finite_actual_translates {s : Pure} {A : Set ℝ}
    (hp : ∀ᵐ t, t ∈ s.pos → t ∈ A) (hn : ∀ᵐ t, t ∈ s.neg → t ∉ A)
    {N : Set ℂ} (hN : volume N = 0) (F : Finset ℂ) (hF : (F : Set ℂ) ⊆ s.mask) :
    ∃ᵐ w : ℂ, ∀ x ∈ F, w + x ∈ atomMask A Aᶜ \ N := by
  obtain ⟨w₀, hw₀⟩ := (finite_interior_translates F hF).exists
  have hpatch : ∀ᶠ w in 𝓝 w₀, ∀ x ∈ F, w + x ∈ s.mask :=
    (eventually_all_finset F).mpr fun x hx => ((continuous_id.add_const x).tendsto w₀).eventually
      (mem_interior_iff_mem_nhds.mp (hw₀ x hx))
  have hpose : ∃ᵐ w : ℂ, ∀ x ∈ F, w + x ∈ s.mask :=
    frequently_ae_iff.mpr (Measure.measure_pos_of_mem_nhds volume hpatch).ne'
  have hgood : ∀ᵐ z : ℂ, (z ∈ s.mask → z ∈ atomMask A Aᶜ) ∧ z ∉ N :=
    (ae_atomMask_mono (B := Aᶜ) hp hn).and (measure_eq_zero_iff_ae_notMem.mp hN)
  have hsites : ∀ᵐ w : ℂ, ∀ x ∈ F, (w+x ∈ s.mask → w+x ∈ atomMask A Aᶜ) ∧ w+x ∉ N :=
    (eventually_all_finset F).mpr fun x _ =>
      (measurePreserving_add_right volume x).quasiMeasurePreserving.ae hgood
  exact (hpose.and_eventually hsites).mono fun _ ⟨hw, hg⟩ x hx =>
    ⟨(hg x hx).1 (hw x hx), (hg x hx).2⟩

end NullTransfer

/-- A planar null deletion from the actual mask cannot restore a proper
three-coloring. The a.e. arc inclusions suffice; `hflip` is kept for the selector interface. -/
theorem transfer_null_obstruction {s : Pure} {A : Set ℝ} (hflip : flip A)
    (hp : ∀ᵐ t, t ∈ s.pos → t ∈ A) (hn : ∀ᵐ t, t ∈ s.neg → t ∉ A)
    (hU : ∀ c, ¬ ProperThree s.mask c) {N : Set ℂ} (hN : volume N = 0)
    (c : ℂ → Fin 3) : ¬ ProperThree (atomMask A Aᶜ \ N) c := by
  have _ := hflip
  intro hc
  obtain ⟨F, hF, hbad⟩ := finite_obstruction s.mask hU
  obtain ⟨w, hw⟩ := (NullTransfer.finite_actual_translates hp hn hN F hF).exists
  apply hbad (fun x => c (w + x))
  intro x hx y hy hxy
  exact hc (hw x hx) (hw y hy) (by simpa only [add_sub_add_left_eq_sub] using hxy)

end HNSel
