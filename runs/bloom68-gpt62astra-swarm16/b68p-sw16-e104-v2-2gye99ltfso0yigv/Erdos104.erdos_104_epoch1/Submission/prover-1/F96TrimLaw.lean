import Submission.F96SupportWallLaw

/-! # Lightweight input for the ordinary rich-tail pruning theorem -/
namespace Erdos104.F96OrdinaryWall

open F96SupportLift Finset
noncomputable section
open Classical in
attribute [local instance] propDecidable

/-- A qualitative threshold and a constant alternate cutoff for every fixed loss budget.
The two existential constants precede all finite drawings. -/
def RawTrim : Prop := ∀ k : ℕ, ∃ N M : ℕ, ∀ {E : Type} (es : Finset E) (a b c q : E → ℂ) (n : ℕ),
  N ≤ n → (es.image a).card ≤ n → (es.image b).card ≤ n → (es.image c).card ≤ n →
  Set.InjOn q es → (∀ e ∈ es, rawTrue (a e) (b e) (c e) (q e)) →
  ∃ H ⊆ es, k*(es \ H).card ≤ n^2 ∧ ∀ r : ℂ, (H.filter (fun e => a e+b e-q e=r)).card ≤ M

end
end Erdos104.F96OrdinaryWall
