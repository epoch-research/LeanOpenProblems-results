import Submission.Proof.MixedJoin

/-! Actual layer clients. The polar list has `u` hub labels; the one class
has `c` labels for BOTH opposite endpoints. These lists are disjoint. No
bound for a union of privately chosen places enters this application. -/
namespace MixedJoin
noncomputable section
open Finset Audit104.Height Audit104.FollowForce Audit104.FollowLocal MinorExtract Research104.VerticalCut
open scoped Classical
universe u v i j
variable {F : Type u} {k : Type v} {I : Type i} {E : Type j} [Field F] [CharZero F] [Field k]
  [CharZero k] [Algebra k F] [Fintype E] {D : Frame I E F}

/-- Pay `f(c+u)`, not `f(n)`, `f(c)`, or `f(2c+u)`, including after
the global hub and axis choices of FollowForce. -/
theorem block_le (O : Ordinary D) (gen : O.Matched) (V : Finset (Place k F)) (β : ℝ)
    (r : Hub) (a : Axis) (l : V × ℕ) (b : Set F) : let m := (D.nominate r).model V β a
    (m.m l b : ℝ) ≤ envelope.{u,v} (m.c l b + m.u l) := by
  let m := (D.nominate r).model V β a
  simpa only [Nat.add_comm (m.u l)] using
    m.m_le_onePlace (D.model_onePlace V β r a (of_matched O gen)) l b

/-- One cutoff before all fields and frames. The summable cost is the actual
contact/pole budget on large classes, not `#places * o(n²)`. -/
theorem largeMass (sweep : WindowSweep 2) (δ : ℝ) (hd : 0<δ) : ∃ L : ℕ,
    ∀ {F : Type u} {k : Type v} {I : Type i} {E : Type j} [Field F] [CharZero F] [Field k]
      [CharZero k] [Algebra k F] [Fintype E] (D : Frame I E F) (O : Ordinary D), O.Matched →
      ∀ (V : Finset (Place k F)) (β : ℝ) (r : Hub) (a : Axis), let m := (D.nominate r).model V β a
        (m.largeMass L : ℝ) ≤ δ*m.budget := by
  obtain ⟨L,cap⟩ := envelope_tail.{u,v} sweep (δ^2) (by positivity)
  refine ⟨L,?_⟩; intro F k I E _ _ _ _ _ _ D O gen V β r a
  exact ((D.nominate r).model V β a).largeMass_le (D.model_onePlace V β r a (of_matched O gen)) hd.le cap

end
end MixedJoin
