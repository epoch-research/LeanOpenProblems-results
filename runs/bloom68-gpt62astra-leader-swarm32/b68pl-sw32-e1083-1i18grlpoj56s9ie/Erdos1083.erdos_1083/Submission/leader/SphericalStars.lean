import Submission.SphericalInstance
import Submission.SegmentEnergy
import Submission.ProjectivePrune

/-! # Regular stars and tangent-plane clipping for spherical motion packets -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Finset BigOperators
open Erdos1083.SphericalMotion Erdos1083.SphericalSection
namespace Erdos1083.SphericalInstance

private theorem fst_star_inj (P : Finset Site) (hP : ∀x ∈ P, ‖x‖=1) {h:A} (hh:h≠0)
    (hST : ∀a∈P,∀b∈P,action h (site b)≠ -site a) (p : Vec) :
    Set.InjOn (Prod.fst : Site×Site → Site) ↑(SegmentEnergy.star (P ×ˢ P) (pBase h) (pDir h) p) := by
  rintro ⟨a,b⟩ hz ⟨a',b'⟩ hz' he
  change a=a' at he; subst a'
  obtain ⟨hl,hon⟩ := SegmentEnergy.mem_star.mp hz
  obtain ⟨hl',hon'⟩ := SegmentEnergy.mem_star.mp hz'
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hl
  obtain ⟨_,hb'⟩ := Finset.mem_product.mp hl'
  have h₁ := (on_iff (hP _ ha) (hP _ hb) h hh (hST _ ha _ hb) p).1 hon
  have h₂ := (on_iff (hP _ ha) (hP _ hb') h hh (hST _ ha _ hb') p).1 hon'
  have hp : chart p ≠ 0 := by intro H; simpa [H] using chart_re p
  exact Prod.ext rfl (site_injective ((act_inj hh) (mul_right_cancel₀ hp (h₁.symm.trans h₂))))

theorem star_card (P : Finset Site) (hP : ∀x∈P,‖x‖=1) {h:A} (hh:h≠0)
    (hST : ∀a∈P,∀b∈P,action h (site b)≠ -site a) (p : Vec) :
    (SegmentEnergy.star (P ×ˢ P) (pBase h) (pDir h) p).card ≤ P.card :=
  Finset.card_le_card_of_injOn Prod.fst
    (fun _ hz => (Finset.mem_product.mp (SegmentEnergy.mem_star.mp hz).1).1) (fst_star_inj P hP hh hST p)

theorem uniq_labels (P : Finset Site) (hP : ∀x∈P,‖x‖=1) (hanti : ∀x∈P, -x ∉ P) {h:A} (hh:h≠0)
    (hST : ∀a∈P,∀b∈P,action h (site b)≠ -site a) :
    ∀ z ∈ P ×ˢ P, ∀ z' ∈ P ×ˢ P, ∀ p q : Vec, p ≠ q → On h p z → On h q z → On h p z' → On h q z' → z=z' := by
  rintro ⟨a,b⟩ hl ⟨c,d⟩ hl' p q hpq h1 h2 h3 h4
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hl
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp hl'
  by_cases H : a=c
  · exact fst_star_inj P hP hh hST p (SegmentEnergy.mem_star.mpr ⟨hl,h1⟩) (SegmentEnergy.mem_star.mpr ⟨hl',h3⟩) H
  exfalso; apply hpq
  have h := eq_of_two_matches (site_good (hP _ ha)) (site_good (hP _ hc)) (fun e => H (site_injective e).symm)
    (by intro e; rw [←site_neg] at e; exact hanti _ ha (site_injective e ▸ hc))
    (chart_re p) (chart_re q)
    ((on_iff (hP _ ha) (hP _ hb) _ hh (hST _ ha _ hb) _).1 h1)
    ((on_iff (hP _ hc) (hP _ hd) _ hh (hST _ hc _ hd) _).1 h3)
    ((on_iff (hP _ ha) (hP _ hb) _ hh (hST _ ha _ hb) _).1 h2)
    ((on_iff (hP _ hc) (hP _ hd) _ hh (hST _ hc _ hd) _).1 h4)
  simpa only [vec_chart] using congrArg vec h

private def planeForm (n : Vec) : Site →ₗ[ℝ] ℝ :=
  (normalMap n).comp (WithLp.linearEquiv 2 ℝ Vec).toLinearMap

private theorem ker_finrank {n : Vec} (hn : n ≠ 0) : Module.finrank ℝ (planeForm n).ker ≤ 2 := by
  have hk : (planeForm n).ker ≠ ⊤ := by
    intro h; apply hn; ext i
    have H : WithLp.toLp 2 (Pi.single i (1:ℝ) : Vec) ∈ (planeForm n).ker := by rw [h]; trivial
    change (∑ j, n j * (Pi.single i (1:ℝ) : Vec) j) = 0 at H
    simpa [Pi.single_apply] using H
  have hf := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hk)
  have hf' : Module.finrank ℝ (planeForm n).ker < 3 := by simpa using hf
  omega

private theorem span_pair_eq_ker (P : Finset Site) (hsep : ProjectivePrune.Separated P) {a b : Site}
    (ha : a ∈ P) (hb : b ∈ P) (ha0 : a ≠ 0) (hab : a ≠ b) {n : Vec} (hn : n≠0)
    (h1 : a ∈ (planeForm n).ker) (h2 : b ∈ (planeForm n).ker) :
    Submodule.span ℝ ({a,b} : Set Site) = (planeForm n).ker := by
  have H : Submodule.span ℝ ({a} : Set Site) < Submodule.span ℝ ({a,b} : Set Site) := by
    apply lt_of_le_of_ne (Submodule.span_mono (by simp))
    intro e
    have hb' : b ∈ Submodule.span ℝ ({a,b} : Set Site) := Submodule.subset_span (by simp)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (e.symm ▸ hb')
    exact hab (hsep _ ha _ hb c hc)
  have h12 := Submodule.finrank_lt_finrank_of_lt H
  rw [finrank_span_singleton ha0] at h12
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact h1
    · exact Set.mem_singleton_iff.mp h ▸ h2
  · exact (ker_finrank hn).trans h12

set_option maxHeartbeats 800000 in
/-- Every pruned pair whose label directions lie in one motion plane comes
from the very same physical great circle. -/
theorem clip_star (P : Finset Site) (hP : ∀x∈P,‖x‖=1) (hanti : ∀x∈P,-x∉P) {h:A} (hh:h≠0)
    (hST : ∀a∈P,∀b∈P,action h (site b)≠ -site a) (T : ℕ) :
    ∀ p, ∀ U ⊆ SegmentEnergy.star (P ×ˢ P) (pBase h) (pDir h) p, ∀ w : Vec, w ≠ 0 →
      (∀ z ∈ U, ∑ i, w i * pDir h z i = 0) → T < U.card →
      ∀ z ∈ U, ∀ z' ∈ U, (z.1,z'.1) ∉ P.offDiag \ ProjectivePrune.prDiscarded P T := by
  classical
  intro p U hU w hw hwdht hc z hz z' hz' hgood
  have hmem (y : Site×Site) (hy : y ∈ U) := SegmentEnergy.mem_star.mp (hU hy)
  have hP1 (y : Site×Site) (hy:y∈U) := (Finset.mem_product.mp (hmem _ hy).1).1
  have hP2 (y : Site×Site) (hy:y∈U) := (Finset.mem_product.mp (hmem _ hy).1).2
  obtain ⟨n,hn,hPull⟩ := tangent_normal (chart_re p) hw
  have hF (y : Site×Site) (hy:y∈U) : y.1 ∈ (planeForm n).ker := by
    obtain ⟨a,b⟩ := y
    have ha : a ∈ P := hP1 (a,b) hy
    have hb : b ∈ P := hP2 (a,b) hy
    have hG : Good (action h (site b)) := action_good hh (site_good (hP b hb))
    have hm := (on_iff (hP a ha) (hP b hb) h hh (hST a ha b hb) p).1 (hmem (a,b) hy).2
    have hdir := hwdht (a,b) hy
    change dot w (vec (dirQ (site a) (action h (site b)))) = 0 at hdir
    change dot n a.ofLp = 0
    have H := hPull (site a) (action h (site b)) (site_good (hP a ha)) hG (hST a ha b hb) hm hdir
    simpa only [site,vec_pure] using H
  obtain ⟨hle,hnot⟩ := Finset.mem_sdiff.mp hgood
  have sep := ProjectivePrune.separated_of_unit_noAntipodes P hP hanti
  have haz := hP _ (hP1 _ hz)
  have hspan := span_pair_eq_ker P sep (hP1 _ hz) (hP1 _ hz') (fun e => by simp [e] at haz)
    (Finset.mem_offDiag.mp hle).2.2 hn (hF _ hz) (hF _ hz')
  apply hnot
  apply Finset.mem_filter.mpr ⟨hle,?_⟩
  rw [hspan]
  exact hc.le.trans <| Finset.card_le_card_of_injOn Prod.fst
    (fun y hy => Finset.mem_filter.mpr ⟨hP1 y hy,hF y hy⟩) ((fst_star_inj P hP hh hST p).mono hU)

end Erdos1083.SphericalInstance
