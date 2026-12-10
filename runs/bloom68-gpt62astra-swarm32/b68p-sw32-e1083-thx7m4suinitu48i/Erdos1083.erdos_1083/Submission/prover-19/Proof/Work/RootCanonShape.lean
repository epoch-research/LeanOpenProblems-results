import Submission.Proof.Work.PolarCanonical5
import Submission.Proof.Work.RootLift

/-! # Shapes of canonical carriers in the physical root -/

namespace RootCanonShape

open Erdos1083.PolarClaims5 (RealCanon)
open RootLift

/-- A physical canonical carrier is either a null flat or a nonnull section of positive order. -/
theorem realCanon_shape {d t : ℕ} {J : Submodule ℝ (V d)} (hJ : RealCanon (B d) t J) :
    (Module.finrank ℝ J = t + 1 ∧ ∀ x ∈ J, ∀ y ∈ J, B d x y = 0) ∨
      (0 < t ∧ Module.finrank ℝ J = t + 2 ∧ ¬ ∀ x ∈ J, ∀ y ∈ J, B d x y = 0) := by
  rcases hJ with ⟨hn, hdim⟩ | ⟨⟨G⟩, hdim⟩
  · exact Or.inl ⟨hdim, hn⟩
  · have hs := Erdos1083.QuadricCore.restrict_symm (B d)
        ⟨QuadraticMap.associated_isSymm ℝ (Q d)⟩ J
    have h3 : 3 ≤ Module.finrank ℝ J :=
      (G.finrank_range_ge hs).trans ((B d).restrict J).finrank_range_le
    exact Or.inr ⟨by omega, hdim, fun hn ↦ G.zz (hn _ G.z.property _ G.z.property)⟩

/-- Every physical line is an order-zero canonical carrier. -/
theorem realCanon_line {d : ℕ} (z : RootProfile.Point d × RootProfile.Point d) :
    RealCanon (B d) 0 (line z) :=
  Or.inl ⟨fun x hx _ hy ↦ line_totallyNull z hy x hx, finrank_line z⟩

end RootCanonShape
