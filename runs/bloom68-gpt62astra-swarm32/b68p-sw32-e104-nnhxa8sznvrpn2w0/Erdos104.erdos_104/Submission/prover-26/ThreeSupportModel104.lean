import Submission.SupportedSampling104

/-! # The common wire interface between the two finite collision passes

A bad sequence with three supports supplies first-pass common circuits. The grid refinement
returns a classed sample on actual retained collisions. The support polynomials and the
separating projections are not allowed to change between passes. -/

noncomputable section
namespace Erdos104.ESCapture.ThreeSupport
open CircleThird SupportedSampling CircleCollisions8 Filter

abbrev Bivar := MvPolynomial (Fin 2) ℂ
abbrev U : Ultrafilter ℕ := hyperfilter ℕ
abbrev Mark := Marks Pt
abbrev Mask := ℕ → Finset (Pt × Pt)
abbrev Labs (s : Mask) := (i : ℕ) → ↥(s i) → Bivar
abbrev Sample (N : ℕ → ℕ) (s : Mask) := Sampler U N (fun i => ↥(s i))
abbrev NullLab {s : Mask} (_i : ℕ) (_ : ↥(s _i)) := ()

/-- First pass information supplied by actual mark geometry, on request by the grid extractor. -/
def Initial (N : ℕ → ℕ) (M : ℕ → Mark) : Prop := ∀ (S : Sample N (pairs M)),
  letI := S.baseTop ℂ
  CommonThird (FieldAt U ℂ) ((array M (pairs M) (projection M) NullLab).z S)
    (commonScalar M (pairs M) S (projection M))

/-- The retained subset and polynomial class labels from the second pass, including the
`Generic` cobound on all four original scalar inputs, with an arbitrary auxiliary degree. -/
structure ClassSample (N : ℕ → ℕ) (M : ℕ → Mark) where
  kept : Mask
  sub : ∀ᶠ i in U, kept i ⊆ pairs M i
  lab : Labs kept
  sam : Sample N kept
  deg : ℕ
  eqn : Fin 2 → MvPolynomial (Fin 2) (FieldAt ((array M kept (projection M) lab).classU sam) ℂ)
  generic : let B := array M kept (projection M) lab
    letI := sam.baseTop ℂ
    letI := B.classTop sam
    Generic (FieldAt U ℂ) (FieldAt (B.classU sam) ℂ) (FieldAt sam.V ℂ) (B.z sam) eqn deg

/-- Pure first-pass-to-refinement bridge. `Initial` refers to the full mark subtypes; the
output may thin them but keeps the very same primary projections. -/
def Extract : Prop := ∀ (D k : ℕ) (N : ℕ → ℕ) (M : ℕ → Mark) (F : ℕ → Fin 3 → Poly),
  Tendsto N U atTop → (∀ i, Raw (M i) (F i) (N i) D k) → Initial N M → Nonempty (ClassSample N M)

/-- The true-circle algebraicity input is used on the full sample before extracting any
class labels. -/
def InitialLaw : Prop := ∀ (N : ℕ → ℕ) (M : ℕ → Mark) (F : ℕ → Fin 3 → Poly) (D : ℕ),
  Ready U N M F D (projection M) (pairs M) → Initial N M

/-- The second occurrence of true-circle geometry uses a `Ready` sample on the class
extractor's retained records, not a fresh common or independently reindexed sample. -/
def Terminal : Prop := ∀ (N : ℕ → ℕ) (M : ℕ → Mark) (F : ℕ → Fin 3 → Poly) (D : ℕ)
  (G : ClassSample N M), Ready U N M F D (projection M) G.kept → False

/-- Assemble the two passes, preserving the original fixed supports and the growing scale. -/
theorem uniform (initial : InitialLaw) (extract : Extract) (terminal : Terminal) : UniformEstimate := by
  by_contra hneg
  obtain ⟨D,k,N,M,F,hr,hR,_⟩ := ready_of_not_uniform hneg
  obtain ⟨G⟩ := extract D k N M F hR.grow hr (initial N M F D hR)
  exact terminal N M F D G (prepare hR.grow (.of_forall hr) G.sub)

end Erdos104.ESCapture.ThreeSupport
