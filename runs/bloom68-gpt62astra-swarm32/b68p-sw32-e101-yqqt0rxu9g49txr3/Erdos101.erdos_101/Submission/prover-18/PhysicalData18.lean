import Submission.Palette18

/-! Normalized *actual* finite patch contract. All coordinates here are in the real
slope-intercept chart. The disk in the product metric is an axis-aligned square. -/
namespace Erdos101.PhysicalData18
open Palette18 Finset Set Metric
open scoped Classical

/-- Finite data, with original distinctness and the covector cap before taking a limit. -/
structure Deck (P : Palette) (R C κ s : ℝ) where
  n : ℕ
  m : ℕ
  line : Fin n → Param
  pos : Fin m → Param
  slot : Fin m → Fin 4 → Fin n
  n_bound : (n : ℝ) ≤ C*R
  m_bound : κ*R^2 ≤ m
  interior : ∀ e, pos e ∈ closedBall 0 (R-s/3)
  sep : Pairwise fun e e' => s ≤ dist (pos e) (pos e')
  bands : ∀ e j, (line (slot e j)).1 ∈ P.B j
  all_bands : ∀ i, ∃ j, (line i).1 ∈ P.B j
  on_slot : ∀ e j, (pos e).2=(line (slot e j)).1*(pos e).1+(line (slot e j)).2
  slot_inj : ∀ e, Function.Injective (line ∘ slot e)
  line_inj : Function.Injective line
  dual : ∀ a b c : ℝ, a ≠ 0 ∨ b ≠ 0 → #{i | a*(line i).1+b*(line i).2=c} ≤ 4

end Erdos101.PhysicalData18
