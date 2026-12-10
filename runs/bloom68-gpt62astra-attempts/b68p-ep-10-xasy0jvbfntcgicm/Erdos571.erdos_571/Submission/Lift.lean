import Submission.Defs
import Submission.LiftGraph

/-! Low-moment lifting from many good paths at fixed apices. The packing loss and
the order of the branch graph depend on `k,M,K` and the degree scale, not on the
order of the host. -/

namespace Erdos571
open Lifting

/-- A sufficiently large fiber of good apex-to-apex paths lifts a copy from the
branch graph. Here `k` counts middle vertices, including the case of none. -/
theorem lift_good (F : Pat) (ha : F.Aligned) (si : Function.Injective (fun e => (F.l e, F.r e)))
    (k M K : ℕ) (x : ℝ) (hx : 0 ≤ x) (hu : F.Upper x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
      (d : ℕ) (col : X → Fin (k+4)) (a b : X), (∀ v, G.degree v ≤ K*d) →
      C * (d : ℝ) ^ (1+x) < Fintype.card (GoodSeq G k M col a b) → HubIn F k G := by
  classical
  obtain ⟨U,hU,hUpper⟩ := hu
  let B := M+k*M^2+1
  let N := 2*K+1
  let C := (B : ℝ) * (U * (N : ℝ) ^ (1+x))
  have hB : (0 : ℝ) < B := by dsimp [B]; positivity
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro X _ G _ d col a b hd hn
  have hp : 0 < Fintype.card (GoodSeq G k M col a b) := by
    exact_mod_cast (lt_of_le_of_lt (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg d) _)) hn)
  obtain ⟨p₀⟩ := Fintype.card_pos_iff.mp hp
  obtain ⟨S,hs,hpack⟩ := packing G k M col a b
  have hv : Fintype.card (BranchV G k col a b) ≤ (2*K)*d := calc
    _ ≤ G.degree a + G.degree b := branch_card G k col a b
    _ ≤ K*d + K*d := Nat.add_le_add (hd a) (hd b)
    _ = _ := by ring
  have hvr : (Fintype.card (BranchV G k col a b) : ℝ) ≤ (N : ℝ) * d := by
    exact_mod_cast hv.trans (Nat.mul_le_mul_right d (Nat.le_succ (2*K)))
  have hc : Fintype.card (GoodSeq G k M col a b) ≤ B * S.card := calc
    _ ≤ S.card * (M+k*M^2) := hpack
    _ ≤ S.card * B := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ = B * S.card := Nat.mul_comm ..
  have hbranch : U * (Fintype.card (BranchV G k col a b) : ℝ) ^ (1+x) < (S.card : ℝ) := by
    apply lt_of_mul_lt_mul_left (a := (B : ℝ)) _ hB.le
    calc
      _ ≤ (B : ℝ) * (U * (((N : ℝ) * d) ^ (1+x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hvr (by linarith)) hU.le) hB.le
      _ = C * (d : ℝ) ^ (1+x) := by
        dsimp only [C]; rw [Real.mul_rpow hN.le (Nat.cast_nonneg d)]; ring
      _ < Fintype.card (GoodSeq G k M col a b) := hn
      _ ≤ _ := by exact_mod_cast hc
  have he : (S.card : ℝ) ≤ (branchGraph S).edgeFinset.card := Nat.cast_le.mpr (packed_edges hs)
  exact hub_of_copy F ha si p₀ hs (hUpper _ (branchGraph S) (hbranch.trans_le he))

end Erdos571
