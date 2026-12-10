import Submission.Proof.Work.SplitRoot32

/-! # Primary high-site interfaces in the original native types

`Win n D h s` is one (not a family of) regular window, at width `n`, format
`D` and dimension at most `h`. Both colors are still the original carrier
labels.  Splitting a finite palette of supplied, proved prices does not move
their constants behind the chosen window, finite input, or selected mask.
-/
noncomputable section
namespace Erdos1083.PrimarySite7
open PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32 Finset MvPolynomial
open scoped Classical

abbrev Window := (n D h : ℕ) → Set (Pt n) → Prop
abbrev Saturates := (n : ℕ) → Set (Pt n) → ℕ → Prop
abbrev orderSum (d e f : ℕ) := (d-e)+(d-f)

/-- Blue testers are the saturated query labels for this one non-normalized bound;
`δ` is the marker type. The actual block and marker width occur together. -/
def Col (Win : Window) (High : Saturates) (D d e f L δ : ℕ) (ε C : ℝ) : Prop :=
  ∀ (i : SplitInput RealCanon d e f L) (X Y : Finset (Space i.A.V))
    (T : Charts i X Y δ 0) (Z : Finset (Space i.A.V × Space i.A.V)) (s : Set (Pt (width d (e+δ)))),
    Win _ D (orderSum d e f) s → Z ⊆ (splitFamily RealCanon d e f L).flags i → Z ⊆ X ×ˢ Y →
    s ⊆ T.redRoot → (∀ z ∈ Z, T.rx z.1 ∈ s) →
    (∀ z ∈ Z, High _ (s ∩ {x | eval x (T.redEq z.2)=0}) (orderSum d e f - 1)) →
    (Z.card : ℝ) ≤ C * price (d-e) (d-f) i.R ε

/-- Red testers, with the mask and its exemption still in the original order. -/
def Row (Win : Window) (High : Saturates) (D d e f L θ : ℕ) (ε C : ℝ) : Prop :=
  ∀ (i : SplitInput RealCanon d e f L) (X Y : Finset (Space i.A.V))
    (T : Charts i X Y 0 θ) (Z : Finset (Space i.A.V × Space i.A.V)) (s : Set (Pt (width d (f+θ)))),
    Win _ D (orderSum d e f) s → Z ⊆ (splitFamily RealCanon d e f L).flags i → Z ⊆ X ×ˢ Y →
    s ⊆ T.blueRoot → (∀ z ∈ Z, T.by' z.2 ∈ s) →
    (∀ z ∈ Z, High _ (s ∩ {x | eval x (T.blueEq z.1)=0}) (orderSum d e f - 1)) →
    (Z.card : ℝ) ≤ C * price (d-e) (d-f) i.R ε

/-- All allowed primary branches at a common, pre-windowed constant. A tester of
order zero is never passed to a common-core lower call. -/
structure Rule (Win : Window) (High : Saturates) (D d e f L : ℕ) (ε C : ℝ) : Prop where
  col : ∀ δ ≤ 1, 0 < f → Col Win High D d e f L δ ε C
  row : ∀ θ ≤ 1, 0 < e → Row Win High D d e f L θ ε C

variable {Win : Window} {High : Saturates} {D d e f L δ θ : ℕ} {ε C c : ℝ}

theorem Col.mono (h : Col Win High D d e f L δ ε c) (hc : c ≤ C) : Col Win High D d e f L δ ε C := by
  intro i X Y T Z s hw mask ends root marks high
  exact (h i X Y T Z s hw mask ends root marks high).trans
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem Row.mono (h : Row Win High D d e f L θ ε c) (hc : c ≤ C) : Row Win High D d e f L θ ε C := by
  intro i X Y T Z s hw mask ends root marks high
  exact (h i X Y T Z s hw mask ends root marks high).trans
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private theorem guard {P : Prop} {F : ℝ → Prop} (h : P → ∃ c, 0<c ∧ F c) :
    ∃ c : ℝ, 0<c ∧ (P → F c) := by
  by_cases hp : P
  · obtain ⟨c,hc,go⟩ := h hp
    exact ⟨c,hc,fun _ ↦ go⟩
  · exact ⟨1,one_pos,fun h ↦ (hp h).elim⟩

/-- Enumerate the two marker kinds in both orientations, even when an order is zero.
The single output constant is independent of both marker bits, all blocks and labels. -/
theorem of_four
    (c₀ : 0 < f → ∃ c : ℝ, 0<c ∧ Col Win High D d e f L 0 ε c)
    (c₁ : 0 < f → ∃ c : ℝ, 0<c ∧ Col Win High D d e f L 1 ε c)
    (r₀ : 0 < e → ∃ c : ℝ, 0<c ∧ Row Win High D d e f L 0 ε c)
    (r₁ : 0 < e → ∃ c : ℝ, 0<c ∧ Row Win High D d e f L 1 ε c) :
    ∃ C : ℝ, 0<C ∧ Rule Win High D d e f L ε C := by
  obtain ⟨b₀,h₀,B₀⟩ := guard c₀
  obtain ⟨b₁,_,B₁⟩ := guard c₁
  obtain ⟨a₀,_,A₀⟩ := guard r₀
  obtain ⟨a₁,_,A₁⟩ := guard r₁
  let C := max (max b₀ b₁) (max a₀ a₁)
  have bc : max b₀ b₁ ≤ C := le_max_left ..
  have ac : max a₀ a₁ ≤ C := le_max_right ..
  refine ⟨C,h₀.trans_le ((le_max_left ..).trans bc), ⟨?_,?_⟩⟩
  · intro δ hδ hp
    rcases (by omega : δ = 0 ∨ δ=1) with rfl | rfl
    · exact (B₀ hp).mono ((le_max_left ..).trans bc)
    · exact (B₁ hp).mono ((le_max_right ..).trans bc)
  · intro θ hθ hp
    rcases (by omega : θ = 0 ∨ θ=1) with rfl | rfl
    · exact (A₀ hp).mono ((le_max_left ..).trans ac)
    · exact (A₁ hp).mono ((le_max_right ..).trans ac)

end Erdos1083.PrimarySite7
