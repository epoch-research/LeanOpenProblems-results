import Submission.Proof.MinorExtractReading
import Submission.Proof.MinorExtractStatic
import Submission.Proof.MinorExtractSplit

/-! # The extracted mixed-height minor on a slotted physical frame
Main criterion: `MinorExtract.rectangles`. Below is its direct use by the
checked follow-forcing client. The calibration and one-place estimates remain
separate inputs; there is no rectangle assumption in this client. -/
namespace MinorExtract
noncomputable section
open Audit104.FollowForce Audit104.FollowLocal
universe u v w w'

/-- Both cutoffs are chosen before the field, ordinary reading, and scale.
Taking a smaller requested tolerance does not change the rigidity price. -/
theorem follow_of_static : ∃ K : ℕ, 0 < K ∧ ∀ (_ : PoorCarriers 128) {ε C β : ℝ} {f : ℕ → ℝ},
    0 < ε → 0 < C → 0 < β → β < 1/2 →
    (∀ ρ : ℝ, 0 < ρ → ∃ n₀ : ℕ, ∀ n ≥ n₀, f n ≤ ρ*(n:ℝ)^2) → ∃ n₀ L : ℕ,
    ∀ {k : Type v} {F : Type u} {I : Type w} {E : Type w'} [Field k] [IsAlgClosed k] [CharZero k]
      [Field F] [CharZero F] [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
      [Fintype E] (D : Frame I E F) (O : Ordinary D) {J : ℝ}, n₀ ≤ D.n → O.Matched → D.Calibration k ε C J →
      D.UniformMixed k f → ∃ (r : Hub) (a : Axis), let m := D.selectedModel k β r a
        m.HeightCaps (C*J) ∧ rate ε K*(D.n:ℝ)^2*J ≤ m.bill ∧
          rate ε K/(4*C)*(D.n:ℝ)^2 ≤ (m.longEdges L (rate ε K/4*J)).card := by
  obtain ⟨K,kp,rect⟩ := rectangles.{u,v,w,w'}; refine ⟨K,kp,?_⟩; intro poor ε C β f he hc hb hh tail
  obtain ⟨M,hm⟩ := rect poor ε he
  obtain ⟨N,L,force⟩ := fixed_density.{v,u,w,w'} he hc (Nat.cast_pos.mpr kp) hb hh tail
  refine ⟨max M N,L,?_⟩; intro k F I E _ _ _ _ _ _ _ _ _ _ D O J hn gen cal mixed
  exact force D ((le_max_right ..).trans hn) cal (hm k F D O ((le_max_left ..).trans hn) gen) mixed

end
end MinorExtract
