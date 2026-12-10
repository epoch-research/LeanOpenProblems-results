import Submission.E773.ModelGate31
import Submission.E773.GridModel1

/-! Import test of the actual model geometry, with no hypothesis on either index. -/
namespace E773.GridGate31
open Model31Gate
open Grid1 hiding rotGate

theorem grid_box_eq (N : ℕ) : iSquare (2 * N) = box N := rfl

theorem grid_gate_convex (N : ℕ) (b : ℤ × ℤ) : RowConvex (Grid1.rotGate N b) :=
  (rowConvex_intBand (rotA b) (-rotB b) ((N : ℤ) * gNorm b)).and
    (rowConvex_intBand (rotB b) (rotA b) ((N : ℤ) * gNorm b))

theorem grid_single_geometry (N : ℕ) (b : ℤ × ℤ) [DecidablePred (Grid1.rotGate N b)] :
    let S := (iSquare (2 * N)).filter (Grid1.rotGate N b)
    HorizontalConvex S ∧ BoxBound N S :=
  geometry_of_mem_box (grid_gate_convex N b) (fun _ => Finset.mem_filter)

theorem grid_pair_geometry (N : ℕ) (b c : ℤ × ℤ)
    [DecidablePred (fun z => Grid1.rotGate N b z ∧ Grid1.rotGate N c z)] :
    let S := (iSquare (2 * N)).filter (fun z => Grid1.rotGate N b z ∧ Grid1.rotGate N c z)
    HorizontalConvex S ∧ BoxBound N S :=
  geometry_of_mem_box ((grid_gate_convex N b).and (grid_gate_convex N c)) (fun _ => Finset.mem_filter)

-- Even the outer tests that are independent of z can be included in the carrier.
example (N : ℕ) (p p' : Lift) (b c : ℤ × ℤ) (y r q : ℤ) (hq : q ≠ 0) :
    ∃ lo hi : ℤ, ∀ n : ℤ, ((r+q*n,y) ∈ iSquare (2*N) ∧
      (IsCoprime (gNorm b) (p.den : ℤ) ∧ Grid1.rotGate N b (r+q*n,y)) ∧
      (IsCoprime (gNorm c) (p'.den : ℤ) ∧ Grid1.rotGate N c (r+q*n,y))) ↔ n ∈ Finset.Icc lo hi := by
  have g (b : ℤ × ℤ) (p : Lift) := (rowConvex_const (IsCoprime (gNorm b) (p.den : ℤ))).and (grid_gate_convex N b)
  simpa only [mem_boxed, grid_box_eq] using HorizontalConvex.steps_Icc (boxed_geometry N ((g b p).and (g c p'))).1 y r q hq

-- Identify the very same integer predicate with the intended signed real rotation.
theorem grid_gate_iff (N : ℕ) (b z : ℤ × ℤ) :
    Grid1.rotGate N b z ↔ Model31Gate.rotGate N (rotCos b) (-rotSin b) z := by
  by_cases h : gNorm b = 0
  · obtain rfl := (gNorm_eq_zero_iff b).mp h
    simp [Grid1.rotGate, bandWindow, rotA, rotB, rotCos, rotSin, Model31Gate.rotGate, rot, gNorm]
  · have hp := (gNorm_nonneg b).lt_of_ne' h
    simp only [Grid1.rotGate, bandWindow_iff_real _ _ _ _ _ hp, Model31Gate.rotGate, rot,
      Set.mem_Ioc, rotCos, rotSin, Int.cast_neg, neg_div, neg_neg]

/-- Simultaneous membership for all specified Gaussian rotations, with the Grid1 sign convention. -/
theorem grid_domain_eq (N : ℕ) (B : Finset (ℤ × ℤ))
    [DecidablePred (fun z => ∀ b ∈ B, Grid1.rotGate N b z)] :
    (iSquare (2 * N)).filter (fun z => ∀ b ∈ B, Grid1.rotGate N b z) =
      rotDomain N (B.image (fun b => (rotCos b, -rotSin b))) := by
  ext z
  simp only [Finset.mem_filter, grid_box_eq, mem_rotDomain, Finset.forall_mem_image, grid_gate_iff]

end E773.GridGate31
