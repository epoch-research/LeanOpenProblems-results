import Submission.Peel713OneSide
import Submission.Peel713Spine
import Submission.Peel713Repeat
import Submission.Route713.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Integration adapter for the W agent's physical-spine and count APIs
Only the vanishing estimate is an input: orientation, sheet load, the
uncleaned wedge count, and the rectangle premise are supplied here. -/
namespace Erdos713.Peel
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem repeatMass_eq_route (U : Finset V) : repeatMass G U = Route713.repeated G U := repeatMass_pairForm G U

/-- Fixed-order option formulation of W. `O x` is indexed by the other spine
end; `B x o` contains all the labels of one ordinary, correctly oriented book. -/
def OptionWAt (q a r : ℝ) : Prop := ∀ (U : Finset V) (O : V → Finset V) (B : V → V → Finset V),
  (∀ x ∈ U, a*q ≤ ((O x).card : ℝ)) → (∀ x o, (B x o).card ≤ 20) →
  (∀ v, (∑ x ∈ U, ((O x).filter fun o => v ∈ B x o).card) ≤ 2*G.degree v) →
  (∀ x ∈ U, ∀ o ∈ O x, ∃ p : Route713.Spine G x o 9, p.sheet ⊆ B x o) →
  (Route713.repeated G U : ℝ) ≤ r*(Fintype.card V : ℝ)^2

theorem wAt_of_options {q a r : ℝ} (hw : OptionWAt G q a r) : WAt G q a r := by
  intro P hp U hact; rw [repeatMass_eq_route G U]
  apply hw U (options P) (labels P)
  · simpa only [card_options hp] using hact
  · exact labels_card_le hp
  · intro v; convert option_congestion hp U v using 1 <;> congr! 8
  · exact fun _ _ _ ho => option_spine hp ho

omit [DecidableEq V] [Fintype V] in
theorem route_rectangle (hf : OneSide.F.Free G) : Route713.Rect.RectBound G (32*(500050 : ℝ)^2) := by
  apply Route713.Rect.rectangle_of_induced G (by norm_num); intro U
  have h := OneSide.induced_finset_cap hf U
  calc
    _ ≤ (500050*(U.card : ℝ)*Real.sqrt U.card)^2 := pow_le_pow_left₀ (by positivity) h _
    _ = _ := by rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- For the actual detector W may ask for its hereditary rectangle premise
explicitly, and need only be proved for physical options with bounded load. -/
theorem uniformW_of_route (hw : ∀ D : ℝ, 0 < D → ∀ a : ℝ, 0 < a → ∀ r : ℝ, 0 < r →
    ∃ N₀ : ℕ, ∀ q : ℕ, N₀ ≤ order q → ∀ H : SimpleGraph (Fin (order q)), OneSide.F.Free H →
    Route713.Rect.RectBound H (32*(500050 : ℝ)^2) → (∀ x, (H.degree x : ℝ) ≤ D*q) → OptionWAt H q a r) : UniformW OneSide.F := by
  intro D hD a ha r hr; obtain ⟨N,h⟩ := hw D hD a ha r hr
  exact ⟨N,fun q hq H hf hd => wAt_of_options H (h q hq H hf (route_rectangle H hf) hd)⟩

end
end Erdos713.Peel
