import Submission.Proof.Work.PrimarySite7
import Submission.Proof.Work.PrimaryCase7

/-! # Sitewise exceptional tags on one genuine native split window

The exceptional label's rank may depend on the label, but the ranks of its
two windows do not.  Thus primary and secondary tags cannot mix on a fixed
high mask. Charge the former in the original parent, and read back genuine
saturated traces at the *secondary* width in the latter case.
-/
noncomputable section
namespace Erdos1083.PrimaryScreen7
open PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32 PrimarySite7 Polar24.SplitScreen
open Finset MvPolynomial
open scoped Classical
variable {Win : Window} {High : Saturates} {D d e f L δ θ h j : ℕ} {ε A : ℝ}
  (p : Rule Win High D d e f L ε A) (hA : 0 ≤ A) (hp : 0 < e+f) (hs : 2 ≤ orderSum d e f)
  {i : SplitInput RealCanon d e f L} {X Y : Finset (Space i.A.V)} (T : Charts i X Y δ θ)
  (Z : Finset (Space i.A.V × Space i.A.V))
  (mask : Z ⊆ (splitFamily RealCanon d e f L).flags i) (ends : Z ⊆ X ×ˢ Y)

include p hA hp hs mask ends

/-- Classify the entire high-column submask using opposite blue type and red support.
The tested rank need not be constant a priori. -/
theorem columns (hδ : δ ≤ 1) (s : Set (Pt (width d (e+δ))))
    (t : Space i.A.V → ℕ) (root : s ⊆ T.redRoot) (win : h = orderSum d e f → Win _ D (orderSum d e f) s)
    (marks : ∀ z ∈ Z, T.rx z.1 ∈ s)
    (tag : ∀ z ∈ Z, Exceptional (mode e f) (orderSum d e f) h j θ (t z.2) ∧
      High _ (s ∩ {x | eval x (T.redEq z.2) = 0}) (t z.2)) :
    (Z.card : ℝ) ≤ A*price (d-e) (d-f) i.R ε ∨ (e=0 ∧ 0<f ∧ h=orderSum d e f-1 ∧ j=orderSum d e f ∧
      ∀ z ∈ Z, High _ (s ∩ {x | eval x (T.redEq z.2)=0}) (orderSum d e f - 2)) := by
  rcases Z.eq_empty_or_nonempty with hz | ⟨z₀,hz₀⟩
  · exact Or.inl (by rw [hz,card_empty,Nat.cast_zero]; exact mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have cases z hz := PrimaryCase7.classify hp hs (tag z hz).1
  by_cases hh : h = orderSum d e f
  · have primary z hz := (cases z hz).resolve_right (by intro hc; have := hc.2.2.1; omega)
    obtain ⟨hf',_,hθ,_⟩ := primary z₀ hz₀
    subst θ
    left
    apply p.col δ hδ hf' i X Y T Z s (win hh) mask ends root marks
    intro z hz
    simpa only [(primary z hz).2.2.2] using (tag z hz).2
  · have sec z hz := (cases z hz).resolve_left (fun hc ↦ hh hc.2.1)
    obtain ⟨he,hf,h1,h2,_⟩ := sec z₀ hz₀
    refine Or.inr ⟨he,hf,h1,h2,fun z hz ↦ ?_⟩
    simpa only [(sec z hz).2.2.2.2] using (tag z hz).2

/-- Reversed screen, but retaining the actual red-first flag mask and price. Here `h`
is the blue rank and `j` the red rank (as in `.rev` of the screen's exceptional tag). -/
theorem rows (hθ : θ ≤ 1) (s : Set (Pt (width d (f+θ))))
    (t : Space i.A.V → ℕ) (root : s ⊆ T.blueRoot) (win : h = orderSum d e f → Win _ D (orderSum d e f) s)
    (marks : ∀ z ∈ Z, T.by' z.2 ∈ s)
    (tag : ∀ z ∈ Z, Exceptional (mode e f).rev (orderSum d e f) h j δ (t z.1) ∧
      High _ (s ∩ {x | eval x (T.blueEq z.1) = 0}) (t z.1)) :
    (Z.card : ℝ) ≤ A*price (d-e) (d-f) i.R ε ∨ (f=0 ∧ 0<e ∧ h=orderSum d e f-1 ∧ j=orderSum d e f ∧
      ∀ z ∈ Z, High _ (s ∩ {x | eval x (T.blueEq z.1)=0}) (orderSum d e f - 2)) := by
  rcases Z.eq_empty_or_nonempty with hz | ⟨z₀,hz₀⟩
  · exact Or.inl (by rw [hz,card_empty,Nat.cast_zero]; exact mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have cases z hz := PrimaryCase7.classify_rev hp hs (tag z hz).1
  by_cases hh : h = orderSum d e f
  · have primary z hz := (cases z hz).resolve_right (by intro hc; have := hc.2.2.1; omega)
    obtain ⟨he',_,hδ,_⟩ := primary z₀ hz₀
    subst δ
    left
    apply p.row θ hθ he' i X Y T Z s (win hh) mask ends root marks
    intro z hz
    simpa only [(primary z hz).2.2.2] using (tag z hz).2
  · have sec z hz := (cases z hz).resolve_left (fun hc ↦ hh hc.2.1)
    obtain ⟨hf,he,h1,h2,_⟩ := sec z₀ hz₀
    refine Or.inr ⟨hf,he,h1,h2,fun z hz ↦ ?_⟩
    simpa only [(sec z hz).2.2.2.2] using (tag z hz).2
end Erdos1083.PrimaryScreen7
