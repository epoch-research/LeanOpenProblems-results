import Submission.FrameTraceFit
import Submission.FlatCycleTrace773

/-! # Single-slot signed disk trace with the original four-draw law

No globally positive extension of the arithmetic period is fixed. The caller's
DFT instance can use any positive extension agreeing on supported triples. -/
namespace Erdos773.FrameTraceFit
open Finset FrameLag FrameRectGood
open scoped ComplexConjugate
noncomputable section

/-- An arbitrary globally nonzero table modulus only needs to be the physical
pair-product on supported rows. The quotient `∏s / lcm(s)` is invariant under
the extension. This is on the original, not conditioned, four-fold mass. -/
private theorem moment_extension (X : Finset Triple) (w : Triple → ℝ)
    (P : (Fin 4 → Triple) → Prop) {s t : Triple → ℕ} (eq : ∀ x ∈ X, s x = t x) :
    FlatCycleMix.moment4 X w P (fun v => FlatCycle.overlap (s ∘ v)) =
    FlatCycleMix.moment4 X w P (tupleRatio t) := by
  unfold FlatCycleMix.moment4
  apply sum_congr rfl; intro F _
  have he : s ∘ FlatCycleMix.rows F = t ∘ FlatCycleMix.rows F :=
    funext fun j => eq _ (F j).2
  simp only []
  rw [he]; rfl

/-- The actual fourth power in `TriCRT.PhysicalTrace` on `W=N=M^1000`, including
the external division by `N`. The two coefficient sequences do not depend on
`B`, `τ`, the word, the signs, the unit twists, or the supported row masks. -/
theorem trace_fourth {U : Finset Row} {A : Row → Finset ℤ} {p : Row → ℝ} {q : Row → ℤ → ℝ}
    {M R B : ℕ} {K τ b : ℝ} (L : FrameRectBad.DrawLaw U A p q K ((M:ℝ)^2) (H M) (N M))
    (i : Fin 3) (hm : 2 ≤ M) (hK : 1 ≤ K) (hk : K ≤ M) (hB : 0 < B)
    (hBM : B^4 ≤ M) (hBR : B^2 ≤ R) (hbox : U ⊆ FrameBox.box R ×ˢ FrameBox.box R)
    (hg : ∀ u ∈ U, FrameBox.Good u) (hR : (R:ℝ) ≤ K*M)
    (hd : ∀ u ∈ U, ∀ j, (M:ℝ)^2/K ≤ (mag j u:ℝ) ∧ (mag j u:ℝ) ≤ K*(M:ℝ)^2)
    (ha : ∀ u ∈ U, ∀ a ∈ A u, a ≠ 0 ∧ (a.natAbs:ℝ) ≤ K*(H M))
    (s : Triple → ℕ) [(x : Triple) → NeZero (s x)]
    (hs : ∀ x ∈ triplesOf U A, s x = period i (row x))
    (f : ℤ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hoff : ∀ x ∉ Icc (-(N M:ℤ)) (N M:ℤ), f x = 0)
    (hb : 0 ≤ b) (c : (x : Triple) → ZMod (s x) → ℂ) (ξ : Triple → ℂ)
    (hξ : ∀ x ∈ triplesOf U A, ‖ξ x‖ = 1)
    (hc : ∀ x ∈ triplesOf U A, ∀ k, ‖(s x:ℂ)⁻¹ * ZMod.dft (c x) k‖ ≤ τ)
    (hsup : ∀ x ∈ triplesOf U A, ∀ j, ‖c x j‖ ≤ b) :
    ‖(∑ y ∈ triplesOf U A, (FrameRectBad.joint p q y:ℂ) *
      ∑ x ∈ Icc (-(N M:ℤ)) (N M:ℤ), f (x+lag i y) * conj (f x) * c y x * (ξ y)^x) / (N M:ℂ)‖^4 ≤
      Cg M K * τ^4 + Cb M K / B * b^4 := by
  let X := triplesOf U A
  let E := FlatCycleMix.rectangle (lag i)
  let G := allGood (FrameBox.key ∘ row) B
  have h0 := zero_lt_one.trans_le hK
  have hJ (u : Row) (hu : u ∈ U) (j : Fin 3) : 0 < mag j u ∧ mag j u ≤ J M K := by
    refine ⟨?_,Nat.cast_le.mp ((hd u hu j).2.trans (Nat.le_ceil _))⟩
    exact_mod_cast (div_pos L.D_pos h0).trans_le (hd u hu j).1
  have aper (x : Triple) (hx : x ∈ X) : s x ≤ (J M K)^2 := by
    rw [hs x hx]
    exact (period_bounds (row x) (hJ _ (mem_triplesOf.mp hx).1) i).2
  have hroom : 4*((((J M K)^2:ℕ):ℝ))^8 ≤ N M := by exact_mod_cast (room hm hk).1
  obtain ⟨hjg,hjb⟩ := moments L i hm hK hk hB hBM hBR hbox hg hR hd ha
  have hcost := moment_extension X (FrameRectBad.joint p q) (fun v => E v ∧ G v) hs
  have raw := FlatCycle.trace_fourth X (FrameRectBad.joint p q) (lag i) s (-(N M:ℤ)) (N M:ℤ) (N M) f G
    L.joint_nonneg hb (show 0 ≤ (N M:ℝ) by positivity)
    (fun F _ _ => (FlatCycle.period_error_le_of_cap _ (fun j => (by exact_mod_cast aper _ (F j).2 : (s (F j):ℝ) ≤ ((J M K)^2:ℕ)))).trans hroom)
    (hcost.le.trans hjg) hjb (fun y _ x _ e => hoff (x+lag i y) e) c ξ hξ hc hsup
  exact raw.trans (normalize (Nat.cast_pos.mp L.N_pos) le_rfl hB (by dsimp [goodCost,T]; positivity)
    (by dsimp [badCost,T]; positivity) f (fun x _ => hf x))

/-- Both the total modulus and the total signed lag may be chosen by another
frame constructor; only their values on the original support matter. -/
theorem trace_fourth_eqOn {U : Finset Row} {A : Row → Finset ℤ} {p : Row → ℝ} {q : Row → ℤ → ℝ}
    {M R B : ℕ} {K τ b : ℝ} (L : FrameRectBad.DrawLaw U A p q K ((M:ℝ)^2) (H M) (N M))
    (i : Fin 3) (hm : 2 ≤ M) (hK : 1 ≤ K) (hk : K ≤ M) (hB : 0 < B)
    (hBM : B^4 ≤ M) (hBR : B^2 ≤ R) (hbox : U ⊆ FrameBox.box R ×ˢ FrameBox.box R)
    (hg : ∀ u ∈ U, FrameBox.Good u) (hR : (R:ℝ) ≤ K*M)
    (hd : ∀ u ∈ U, ∀ j, (M:ℝ)^2/K ≤ (mag j u:ℝ) ∧ (mag j u:ℝ) ≤ K*(M:ℝ)^2)
    (ha : ∀ u ∈ U, ∀ a ∈ A u, a ≠ 0 ∧ (a.natAbs:ℝ) ≤ K*(H M))
    (s : Triple → ℕ) [(x : Triple) → NeZero (s x)]
    (hs : ∀ x ∈ triplesOf U A, s x = period i (row x))
    (h : Triple → ℤ) (hlag : ∀ x ∈ triplesOf U A, h x = lag i x)
    (f : ℤ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hoff : ∀ x ∉ Icc (-(N M:ℤ)) (N M:ℤ), f x = 0)
    (hb : 0 ≤ b) (c : (x : Triple) → ZMod (s x) → ℂ) (ξ : Triple → ℂ)
    (hξ : ∀ x ∈ triplesOf U A, ‖ξ x‖ = 1)
    (hc : ∀ x ∈ triplesOf U A, ∀ k, ‖(s x:ℂ)⁻¹ * ZMod.dft (c x) k‖ ≤ τ)
    (hsup : ∀ x ∈ triplesOf U A, ∀ j, ‖c x j‖ ≤ b) :
    ‖(∑ y ∈ triplesOf U A, (FrameRectBad.joint p q y:ℂ) *
      ∑ x ∈ Icc (-(N M:ℤ)) (N M:ℤ), f (x+h y) * conj (f x) * c y x * (ξ y)^x) / (N M:ℂ)‖^4 ≤
      Cg M K * τ^4 + Cb M K / B * b^4 := by
  have heq : (∑ y ∈ triplesOf U A, (FrameRectBad.joint p q y:ℂ) *
      ∑ x ∈ Icc (-(N M:ℤ)) (N M:ℤ), f (x+h y)*conj (f x)*c y x*(ξ y)^x) =
      ∑ y ∈ triplesOf U A, (FrameRectBad.joint p q y:ℂ) *
      ∑ x ∈ Icc (-(N M:ℤ)) (N M:ℤ), f (x+lag i y)*conj (f x)*c y x*(ξ y)^x :=
    sum_congr rfl (fun y hy => by rw [hlag y hy])
  rw [heq]
  exact trace_fourth L i hm hK hk hB hBM hBR hbox hg hR hd ha s hs f hf hoff hb c ξ hξ hc hsup

end
end Erdos773.FrameTraceFit
