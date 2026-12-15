import Submission.Diagram

/-! # Meshes with a circular boundary

Everything takes values in `F = ZMod 2`, so orientations on edges are immaterial.
The mesh is specified by its faces and its boundary cancellation identity;
repeated faces are allowed.
-/

namespace Erdos508.Parity

structure Face where
  a : ℂ
  b : ℂ
  c : ℂ

namespace Face

def Fine (t : Face) (δ : ℝ) : Prop :=
  dist t.a t.b ≤ δ ∧ dist t.b t.c ≤ δ ∧ dist t.c t.a ≤ δ

def bd (t : Face) (g : ℂ → ℂ → F) : F := g t.a t.b + g t.b t.c + g t.c t.a

def pal (t : Face) (f : ℂ → Color) : Finset Color := {f t.a, f t.b, f t.c}

end Face

structure Mesh (δ R : ℝ) (T : Type) [Fintype T] where
  tri : T → Face
  fine : ∀ t, (tri t).Fine δ
  m : ℕ
  pos : 0 < m
  u : ℕ → ℂ
  periodic : ∀ n, u (n+6*m) = u n
  norm : ∀ n, ‖u n‖ = 1
  step : ∀ n, dist (u n) (u (n+1)) ≤ δ
  chord : ∀ n, dist (u n) (u (n+m)) = 1
  first : u 0 = 1
  mid : u (3*m) = -1
  upper : ∀ n, n < 3*m → 0 ≤ (u n).im
  lower : ∀ n, 3*m ≤ n → n < 6*m → (u n).im ≤ 0
  rimstep : ∀ n, dist (R • u n) (R • u (n+1)) ≤ δ
  stokes : ∀ g : ℂ → ℂ → F, (∀ x y, g x y = g y x) → (∀ x, g x x = 0) →
    ∑ t, (tri t).bd g = ∑ n ∈ Finset.range (6*m), g (R • u n) (R • u (n+1))

namespace Mesh
variable {δ R : ℝ} {T : Type} [Fintype T] (M : Mesh δ R T)

noncomputable def rim (n : ℕ) : ℂ := R • M.u n

end Mesh
end Erdos508.Parity
