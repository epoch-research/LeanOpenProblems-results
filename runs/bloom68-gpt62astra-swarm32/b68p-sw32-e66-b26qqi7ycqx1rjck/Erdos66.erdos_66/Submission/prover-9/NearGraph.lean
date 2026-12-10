import Submission.MaskForm
import Submission.NearCover

/-! # A uniform deviation bound for one masked near row

The same tilt works for every row, cut, and sign. The incoming active-degree
cap is imposed only outside `N`; it does not condition the Bernoulli law.
-/

namespace Erdos66.NearGraph

open Finset Roll

/-- Absolute deviation of the masked quadratic form from its independent-endpoint baseline. -/
def dev (q : Key → unitInterval) (V : Finset Key) (w : V → V → ℝ) (a : ℝ) : Set (Key → Bool) :=
  {ω | a ≤ |Roll.Chart.formRV V w ω - CutMasks.form w (fun i : V ↦ (q i : ℝ))|}

/-- The two mean conventions sum the same directed entries, in opposite orders. -/
theorem mean_eq_form {V : Type*} [Fintype V] (p : V → ℝ) (w : V → V → ℝ) :
    NearScalar.mean p p w = CutMasks.form w p := by
  unfold NearScalar.mean CutMasks.form
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  ring

/-- The two reveal conventions divide by the padding size inside or outside the sum. -/
theorem reveal_eq_coef {U V : Type*} [Fintype V] (p : V → ℝ) (w : U → V → ℝ)
    (m : ℕ) (t : ℝ) (i : U) :
    GatedLaplace.reveal p w m t i = NearScalar.coef m t w p i := by
  simp only [GatedLaplace.reveal, NearScalar.coef, Finset.sum_div]

/-- Single-row two-sided probability bound, uniform in the row and in the exceptional set. -/
theorem uniform_row {ε C b : ℝ} {m : ℕ} (hε : 0 < ε) (hC : 0 ≤ C) (hm : 0 < m) (hb : 0 ≤ b) :
    ∃ T > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ h > (0 : ℝ),
      ∀ (q : Key → unitInterval) (V : Finset Key) (w : V → V → ℝ)
        (N : Set (Key → Bool)) (L W s : ℝ),
        (∀ i, w i i = 0) → (∀ i j, 0 ≤ w i j) → (∀ i j, w i j ≤ W) →
        (∀ i, NearUniform.nbrMass (fun j : V ↦ (q j : ℝ)) w i ≤ s) →
        (∀ ω, ω ∉ N → ∀ j, (univ.filter (fun i : V ↦ ω i = true ∧ w i j ≠ 0)).card ≤ m) →
        0 ≤ L → CutMasks.form w (fun i : V ↦ (q i : ℝ)) ≤ C * L →
        s * Real.exp (((m : ℝ) * (4*T)) * W) ≤ δ →
        CutMasks.form (NearUniform.heavy b w) (fun i : V ↦ (q i : ℝ)) *
          Real.exp (((m : ℝ) * (4*T)) * W) ≤ h * L →
        (Roll.Chart.maskLaw q).real (dev q V w (ε * L) \ N) ≤
          2 * Real.exp (-((1/2) * T * ε) * L) := by
  obtain ⟨T, hT, δ, hδ, h, hh, bound⟩ := NearUniform.exists_uniform.{0,0} hε hC hm hb
  refine ⟨T, hT, δ, hδ, h, hh, ?_⟩
  intro q V w N L W s hw0 hw hW hs hGate hL hM hsmall hheavy
  let p : V → ℝ := fun i ↦ q i
  have hp (i : V) : 0 ≤ p i := (q i).2.1
  have hB (t : ℝ) (ht : t = T ∨ t = -T) (c : V → Bool) :
      (∑ i, p i * (Real.exp (GatedLaplace.reveal p (CutMasks.cut c w) m (4*t) i) - 1)) -
        (4*t) * CutMasks.form (CutMasks.cut c w) p ≤ (1/2) * T * ε * L := by
    have hv (i j : V) : 0 ≤ CutMasks.cut c w i j := by
      unfold CutMasks.cut
      split <;> first | exact hw i j | exact le_rfl
    have hvw (i j : V) : CutMasks.cut c w i j ≤ w i j := by
      unfold CutMasks.cut
      split <;> first | exact le_rfl | exact hw i j
    simp only [reveal_eq_coef, ← mean_eq_form]
    exact bound hp hp hv hvw hW hs hL (by rwa [mean_eq_form]) hsmall (by rwa [mean_eq_form]) ht
  calc
    _ ≤ 2 * Real.exp ((1/2) * T * ε * L - T * (ε * L)) :=
      Roll.Chart.maskLaw_abs_tail_le q V w N m T (ε * L) _ hT.le hm hw0 hGate hB
    _ = _ := by congr 2; ring

end Erdos66.NearGraph
