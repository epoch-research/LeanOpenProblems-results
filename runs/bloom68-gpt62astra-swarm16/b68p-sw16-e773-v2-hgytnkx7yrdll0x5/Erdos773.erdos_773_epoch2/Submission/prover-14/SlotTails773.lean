import Submission.TriTail773
import Submission.HalfLawF118773

/-! # From native physical fourth moments to all three signed f118 tables

The physical input uses true integer lags and only the values of period functions on the
supported half-triples. The three dependent quotient bins, as well as the signs of their
twists, are supplied by the actual frame. -/
namespace Erdos773.SlotTails
open Finset MiddleInput HalfLaw TriCRT
noncomputable section

/-- Total, everywhere positive extension of the period; on the physical support this is
just the product of the other two magnitudes. -/
def period (i : Fin 3) (F : PrimitiveFrame) : ℕ := ![F.row.s₁,F.row.s₂,F.row.s₃] i

instance (F : PrimitiveFrame) (i : Fin 3) : NeZero (period i F) := by
  fin_cases i <;> dsimp [period] <;> infer_instance

abbrev frameLag (i : Fin 3) (F : PrimitiveFrame) (a : ℤ) := FrameLag.coeff i F.m F.n * a

def sign (i : Fin 3) (F : PrimitiveFrame) : ℤˣ := ![F.row.e₁,F.row.e₂,F.row.e₃] i

theorem physicalTrace_eqOn {X : Finset Triple} {p : Triple → ℝ} {s : Triple → ℕ}
    [(x : Triple) → NeZero (s x)] {h h' : Triple → ℤ} {V N B τ J f}
    (H : PhysicalTrace X p s h V N B τ J f) (he : ∀ x ∈ X, h x = h' x) :
    PhysicalTrace X p s h' V N B τ J f := by
  intro c ξ hξ hc hb
  have eq : (∑ i ∈ X, (p i:ℂ)*(∑ x ∈ V, delta f (h' i) x*c i (x : ZMod (s i))*(ξ i)^x)) =
      (∑ i ∈ X, (p i:ℂ)*(∑ x ∈ V, delta f (h i) x*c i (x : ZMod (s i))*(ξ i)^x)) := by
    apply sum_congr rfl; intro i hi; rw [he i hi]
  rw [eq]; exact H c ξ hξ hc hb

/-- All three slot estimates use one deterministic choice of bins. The `fit` input is purely
scalar (f497 `tail` specializes it at τ=r^(-160)). The `tr` input is never conditioned on a
selected subset or on the chosen bins. -/
theorem tails_of_trace (X : Finset Triple) (F : Triple → PrimitiveFrame) (p : Triple → ℝ)
    {W N : ℕ} [NeZero N] (f g h : BoundedWord W) (K τ J E : ℝ)
    (hF : ∀ y ∈ X, (F y).m = m y ∧ (F y).n = n y)
    (hW : (W:ℝ) ≤ K*N) (hK : 1≤K) (hτ : 0<τ) (hτ' : τ≤1)
    (hs : ∀ j, ∀ y∈X, period j (F y) ≤ N)
    (tr : ∀ (j : Fin 3) (w : BoundedWord W), PhysicalTrace X p (fun y => period j (F y))
      (FrameLag.lag j) (Bias.box W) N (20*K^2/τ) τ J w.val)
    (fit : ∀ x : ℝ, x^4 ≤ J → x ≤ E) : Tails X p F N K f g h τ E := by
  intro bin
  let S := Bias.box W
  let θ y := grid (bin y)
  have aux (j : Fin 3) (w : BoundedWord W) :=
    weighted_tail_fourth_le X p (fun y => period j (F y)) (fun y => frameLag j (F y) (a y))
      N K (20*K^2/τ) τ J w (fun y => sign j (F y)) θ hW hK (hs j) hτ hτ' le_rfl
      (physicalTrace_eqOn (tr j w) (by
        intro y hy; obtain ⟨hm,hn⟩ := hF y hy
        change FrameLag.coeff j (m y) (n y) * a y = FrameLag.coeff j (F y).m (F y).n * a y
        rw [hm,hn]))
  exact ⟨fit _ (aux 0 f), fit _ (aux 1 g), fit _ (aux 2 h)⟩

theorem frame_period_le (X : Finset Triple) (F : Triple → PrimitiveFrame) (N : ℕ)
    {K D : ℝ} (hK : 0≤K) (hD : 0≤D) (hN : (K*D)^2 ≤ N)
    (hd : ∀ y∈X, ∀ d ∈ ({(F y).row.a,(F y).row.b,(F y).row.c} : Finset ℕ),
      D ≤ K*d ∧ (d:ℝ) ≤ K*D) : ∀ j, ∀ y∈X, period j (F y) ≤ N := by
  intro j y hy; have h := (F y).row.scale_geometry N D K hK hD hN (hd y hy)
  fin_cases j
  · exact (h _ (by simp : (F y).row.s₁∈_)).1
  · exact (h _ (by simp : (F y).row.s₂∈_)).1
  · exact (h _ (by simp : (F y).row.s₃∈_)).1

end
end Erdos773.SlotTails
