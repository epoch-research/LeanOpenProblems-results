import Submission.Peel713WBridge

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Adapter from the ambient-order W theorem
Both estimates are measured at the fixed ambient order n. To convert the
physical-book spine scale use `q ≤ √(5q²) ≤ 3q`; the numerical cutoffs are
chosen *before* specialising to square orders. -/
namespace Erdos713.Peel
open Finset SimpleGraph Filter
open scoped Classical
noncomputable section

/-- Signature of the W theorem on arbitrary finite hosts, with its
`Assign.congestion` expanded to its defining finite sum. Universes need not
be maximised here: the application only uses `Fin n` hosts. -/
def EventuallyOptions : Prop := ∀ {D C η ε : ℝ}, 0 ≤ D → 0 < η → 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → OneSide.F.Free G → Route713.Rect.RectBound G C →
    (∀ v, (G.degree v : ℝ) ≤ D*Real.sqrt n) → ∀ (U : Finset V) (O : V → Finset V) (B : V → V → Finset V),
    (∀ x ∈ U, η*Real.sqrt n ≤ ((O x).card : ℝ)) → (∀ x ∈ U, ∀ o ∈ O x, (B x o).card ≤ 20) →
    (∀ v, (∑ x ∈ U, ((O x).filter fun o => v ∈ B x o).card) ≤ 2*G.degree v) →
    (∀ x ∈ U, ∀ o ∈ O x, ∃ p : Route713.Spine G x o 9, p.sheet ⊆ B x o) →
    (Route713.repeated G U : ℝ) ≤ ε*(n : ℝ)^2

theorem uniformW_of_eventually_options (hw : EventuallyOptions) : UniformW OneSide.F := by
  apply uniformW_of_route; intro D hD a ha r hr
  obtain ⟨N,h⟩ := eventually_atTop.mp (@hw D (32*(500050 : ℝ)^2) (a/3) r hD.le (by positivity) hr)
  refine ⟨N,?_⟩; intro q hq H hf rect hd U O B act siz load sp
  have nsq : (order q : ℝ) = 5*(q : ℝ)^2 := by norm_cast
  have lo : (q : ℝ) ≤ Real.sqrt (order q) := Real.le_sqrt_of_sq_le (by rw [nsq]; nlinarith [sq_nonneg (q : ℝ)])
  have hi : Real.sqrt (order q) ≤ 3*(q : ℝ) := (Real.sqrt_le_left (by positivity)).mpr (by rw [nsq]; nlinarith [sq_nonneg (q : ℝ)])
  have deg (x) := (hd x).trans (mul_le_mul_of_nonneg_left lo hD.le)
  have spine (x) (hx : x ∈ U) : a/3*Real.sqrt (order q) ≤ ((O x).card : ℝ) :=
    ((mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ a/3)).trans_eq (by ring : a/3*(3*(q : ℝ)) = a*q)).trans (act x hx)
  simpa only [Fintype.card_fin] using h (order q) hq H (Fintype.card_fin _) hf rect deg U O B spine (fun x _ o _ => siz x o) load sp

end
end Erdos713.Peel
