import Submission.BlockFamily
import Submission.StepProperties
import Submission.StepUpper
import Submission.BlockLower
import Submission.RationalDescent
import Submission.Interpolation

/-! # Extremal exponents for a single forbidden bipartite graph

Negative continued-fraction induction produces a whole family with the prescribed upper bound
and a certificate made up of an arbitrarily large number of blocks. Choosing the number of blocks
after applying the finite-field lower bound gives both estimates for one and the same graph.
-/

namespace Erdos571
open Filter Fintype SimpleGraph

theorem realizable_of_unit_interval {x : ℚ} (hx : 0 ≤ x) (hx' : x < 1) :
    RealizableUpper x := by
  apply negativeCF_induction RealizableUpper realizableUpper_zero _ hx hx'
  intro s hs y hy hy' h
  cases s with
  | zero => omega
  | succ k =>
    have e : ((k+1 : ℕ) : ℚ) + 1 = (k : ℚ) + 2 := by push_cast; ring
    rw [e]
    apply h.step k
    intro X Y _ _ R he hc hu
    refine ⟨Step.connected_of_edge R k he, Step.bipartite R k, ?_⟩
    simpa only [PowerUpper, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one,
      Rat.cast_ofNat, Rat.cast_natCast] using
      (Step.upper R k hc (show 0 ≤ (y:ℝ) by exact_mod_cast hy)
        (show (y:ℝ) < 1 by exact_mod_cast hy') hu)

/-- Choose the number of petals large enough for the lower bound, and then transfer the
resulting relation graph to `Fin`. -/
theorem exists_bipartite_witness (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ q : ℕ, ∃ H : SimpleGraph (Fin q), H.IsBipartite ∧
      Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  classical
  let x := α - 1
  obtain ⟨A,B,C,_,_,_,hB,_,hbc,hx,ev⟩ :=
    realizable_of_unit_interval (x:=x) (by dsimp [x]; linarith) (by dsimp [x]; linarith)
  obtain ⟨Q,hQ⟩ := LBGraph.lower_bound A B C hbc
  obtain ⟨X,Y,_,_,R,_,hc,⟨bh⟩,hu⟩ := ev (Q+1) (by omega)
  have hl := hQ (Nat.le_succ Q) (incidenceGraph R) hc bh
  have hx' : (x : ℝ) = 1 - (card B : ℝ) / card C := by rw [hx]; push_cast; rfl
  have ha : (α : ℝ) = 1 + (x : ℝ) := by dsimp [x]; push_cast; ring
  apply witness_on_fin (incidenceGraph.bipartite R)
  · simpa only [ha] using hu
  · rw [show (α : ℝ) = 2 - (card B : ℝ) / card C by linarith [ha,hx']]
    exact hl

end Erdos571
