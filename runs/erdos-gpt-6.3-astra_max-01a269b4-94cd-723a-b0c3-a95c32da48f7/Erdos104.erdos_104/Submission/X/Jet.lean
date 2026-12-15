import Submission.X.Row
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}

/-- Local scalar variables for measuring the leading bend. -/
abbrev slopeR (s m : ℝ) := m / den s m
abbrev slopeSeq (z : Lens Y C F) (a : ℕ → ℝ) (i : ℕ) := -a i / q z i / wall (a i)
abbrev centerHt (a v : ℕ → ℝ) (i : ℕ) := v i + (1 - wall (a i))
abbrev speed (x : ℝ) := 1 - 3/2 * x
abbrev distance (z : Lens Y C F) (i : ℕ) := (gapScale z i)^2 * depth z i

abbrev coeffA (c r : ℝ) := c / ((r+1)*(1+c))
abbrev coeffB (c r : ℝ) := r / (2*c)

def jets (G Z A B : ℝ) := G = Z + Z^2 * A * (1+G) + B * G^2

lemma distancePos (z : Lens Y C F) (i : ℕ) : 0 < distance z i :=
  mul_pos (sq_pos_of_pos (gapPos _ _)) (depthPos _ _)
lemma zlim {x : ℕ → ℝ} {c : ℝ} (h : Tendsto (fun i => x i / gapScale z i) z.U (𝓝 c)) :
    Tendsto x z.U (𝓝 0) := by
  simpa only [mul_zero,div_mul_cancel₀ _ (gapPos _ _).ne'] using h.mul (gap_zero z)
end Erdos104.Flex
