import Submission.D.Paint

noncomputable section
namespace Erdos104.D

abbrev Triple (V : Type) := V × V × V
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The three input slots are individually detected by the local linearization. -/
def Sees (L : Triple V →L[ℝ] V × Triple ℝ) : Prop :=
  ∀ v : V, (L (v,0,0) = 0 → v = 0) ∧ (L (0,v,0) = 0 → v = 0) ∧
    (L (0,0,v) = 0 → v = 0)

/-- A compact patch of implicit equations with injective partial differentials. -/
def Patch (S : Set (Triple V)) : Prop := IsCompact S ∧ ∀ p ∈ S,
  ∃ F : Triple V → V × Triple ℝ, ∃ L : Triple V →L[ℝ] V × Triple ℝ,
    HasStrictFDerivAt F L p ∧ Sees L ∧ ∀ q ∈ S, F q = 0

def paint (a b c : ℕ → V) (e : Edge) : Triple V := (a e.1, b e.2.1, c e.2.2)

def InPatch (S : Set (Triple V)) (E : System) :=
  ∃ a b c : ℕ → V, (∀ e ∈ E, paint a b c e ∈ S) ∧
    ∀ F ⊆ E, (∀ e ∈ F, ∀ f ∈ F, paint a b c e = paint a b c f) → hereditary F

end Erdos104.D
