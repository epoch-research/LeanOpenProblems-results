import Submission.HNSix.MatchRays
import Submission.HNSix.MatchMarks

/-! # Triple circular arcs are impossible already locally

No separation law for two *closed* palettes is used here. The distinction
is that transverse transport from a common triple arc leaves the other
two colors as the only possibilities in a **planar open neighborhood**
at each nonparallel target. Equal-fiber comparison at two nearby disks
then makes these two-color targets pure throughout a connected arc long
enough to contain a unit chord.
-/
namespace HNSix.MatchGeom
open Set Filter Metric Complex
open scoped Topology
noncomputable section

variable {F : Hue → Set ℂ}
/-- If the target disk permits only `a,b` and the source lies in the
    interior of their union, then there is no `a,b` contact at the source. -/
lemma no_contact_of_unit_target (hF : IsFiveCover F) {p q : ℂ} {a b : Hue}
    (hp : p ∈ interior (F a ∪ F b)) (hq : q ∈ only F {a,b}) (hu : dist q p = 1) :
    ¬ (p ∈ F a ∧ p ∈ F b) := by
  rw [dist_eq_norm] at hu
  have hq' : p+(q-p) ∈ only F {a,b} := by rwa [add_sub_cancel]
  exact ((compare_of_only hF hu hq').no_contact (norm_ne_zero_iff.mp (hu ▸ one_ne_zero))).self_of_nhds hp

/-- An open semicircle cannot lie in the *planar open* two-hue-only region. -/
theorem no_only_semicircle (hF : IsFiveCover F) {p : ℂ} {a b : Hue} {t : ℝ}
    (h : ∀ s ∈ Ioo t (t+3), p+dir s ∈ only F {a,b}) : False := by
  let S := Ioo t (t+2)
  have hs (s : ℝ) (hs : s ∈ S) : p+dir s ∈ interior (F a ∪ F b) :=
    only_subset_interior_pair hF _ _ (h s ⟨hs.1,by linarith [hs.2]⟩)
  have hc (s : ℝ) (hs' : s ∈ S) : ¬ (p+dir s ∈ F a ∧ p+dir s ∈ F b) := by
    apply no_contact_of_unit_target hF (hs s hs') (h (s+1) ⟨by linarith [hs'.1],by linarith [hs'.2]⟩)
    simpa only [dist_eq_norm,add_sub_add_left_eq_sub] using (chord s).1
  have hcov : S ⊆ trace F p a ∪ trace F p b := fun s h' => show p+dir s ∈ F a ∪ F b from interior_subset (hs s h')
  have hdis : S ∩ (trace F p a ∩ trace F p b) = ∅ := eq_empty_iff_forall_notMem.mpr fun s h' => hc s h'.1 h'.2
  have one := isPreconnected_iff_subset_of_disjoint_closed.mp (isPreconnected_Ioo (a:=t) (b:=t+2))
    _ _ (closed_trace hF p a) (closed_trace hF p b) hcov hdis
  have impossible (i) (hi : S ⊆ trace F p i) : False := by
    let s := t+1/2
    have h₁ : s ∈ S := by dsimp [S,s]; constructor <;> linarith
    have h₂ : s+1 ∈ S := by dsimp [S,s]; constructor <;> linarith
    exact arc_not_adj hF (interior_maximal hi isOpen_Ioo h₁) (hi h₂)
  exact one.elim (impossible a) (impossible b)

private lemma two_remaining : ∀ i j k : Hue, i ≠ j → i ≠ k → j ≠ k → ∃ a b : Hue,
    ∀ h : Hue, h ≠ i → h ≠ j → h ≠ k → h=a ∨ h=b := by decide

/-- There is no common nondegenerate circular arc of three supports at
    *any* center of a five-cover. This supplies the only seemingly global
    input to the matching circumference coloring. -/
theorem noTripleArcAt (hF : IsFiveCover F) (x : ℂ) : NoTripleArcAt F x := by
  intro t i j k hij hik hjk hi hj hk
  obtain ⟨a,b,hrest⟩ := two_remaining i j k hij hik hjk
  apply no_only_semicircle hF (p:=x+dir t) (a:=a) (b:=b) (t:=t)
  intro s hs h hh
  have he : det (dir t) (dir s) = dot (dir s) (dir t*I) := by simp [dot,det]; ring
  have hn : det (dir t) (dir s) ≠ 0 := he ▸ (dot_turn_pos hs.1 hs.2).ne'
  exact hrest h (fun heq => transverse hF hi (norm_dir s) hn (heq ▸ hh))
    (fun heq => transverse hF hj (norm_dir s) hn (heq ▸ hh)) (fun heq => transverse hF hk (norm_dir s) hn (heq ▸ hh))

/-- The union over *all* triples, allowing the three labels to vary with the point. -/
def tripleLocus (F : Hue → Set ℂ) : Set ℂ := {z | ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ z ∈ F i ∧ z ∈ F j ∧ z ∈ F k}

/-- Even with varying triple labels, every nondegenerate circular arc
    meets the complement of the triple locus. -/
theorem dense_off_tripleLocus (hF : IsFiveCover F) (x : ℂ) : Dense {t : ℝ | x+dir t ∉ tripleLocus F} := by
  apply (dense_stable hF x).mono
  rintro t ht ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩
  exact noTripleArcAt hF x t i j k hij hik hjk (arc_of_stable ht hi) (arc_of_stable ht hj) (arc_of_stable ht hk)

end
end HNSix.MatchGeom
