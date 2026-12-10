import Submission.StageBScale7

open Filter
namespace Erdos713.PacketGrowth

/-- Numerical front for `RichFront.clean_or_core`: its `16 d n ≤ loss`
precondition and the conversion of the rich alternative into a linear-size
active set. The degree `d` and cap `D` are the same integers as in
`eventual_degree_scales`. -/
theorem eventual_front {p c ε : ℝ} (U : ℕ) (hU : 1 ≤ U) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hc : 0 < c) (hp : 0 < p) : ∀ᶠ n : ℕ in atTop,
      let d := degMin ε c p n
      let D := degCap U c p n
      let loss := ε*(c*(n:ℝ)^(p+1))
      (16:ℝ)*d*n ≤ loss ∧
      ∀ x : ℕ, loss < (16:ℝ)*x*D → (ε/(32*(U:ℝ)))*(n:ℝ) ≤ (x:ℝ) := by
  have hUp : 0 < (U:ℝ) := by exact_mod_cast (show 0 < U from hU)
  filter_upwards [eventual_degree_scales U hU hε hε' hc hp,eventually_ge_atTop (1:ℕ)] with n H hn
  dsimp only at H ⊢
  obtain ⟨_,_,_,_,hD,hfront,_⟩ := H
  push_cast at hfront
  refine ⟨by linarith,?_⟩
  intro x hX
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hW : 0 < c*(n:ℝ)^p := by positivity
  rw [Real.rpow_add hn',Real.rpow_one] at hX
  have hh : (ε*(n:ℝ))*(c*(n:ℝ)^p) < (32*(U:ℝ)*x)*(c*(n:ℝ)^p) := by
    have := mul_le_mul_of_nonneg_left hD (show 0 ≤ (16:ℝ)*x by positivity)
    linarith only [hX,this]
  have hv : ε*(n:ℝ) ≤ 32*(U:ℝ)*x := (lt_of_mul_lt_mul_right hh hW.le).le
  calc
    _ = (ε*(n:ℝ))/(32*(U:ℝ)) := by ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by linarith only [hv])

end Erdos713.PacketGrowth
