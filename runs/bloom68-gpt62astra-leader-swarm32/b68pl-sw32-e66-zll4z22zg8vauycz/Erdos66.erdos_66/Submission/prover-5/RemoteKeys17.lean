import Submission.RollRemote17

/-! # Mid-remote star support in image-of-pairs form -/

namespace Erdos66.Roll.Remote17
open Finset

variable (M : Model)

/-- A column's concrete set of neighbors for an arbitrary antidiagonal subgraph.
The quotient on the right is *real* division, matching the rate budgets. -/
theorem old_keys_card_epoch (hl : Monotone M.left) {n r s : ℕ} (hrs : r ≤ s)
    (E : Finset (ℕ × ℕ)) (keep : ℕ → ℕ → Prop) (hE : E ⊆ M.pairs n r s keep) (j : Key) :
    (((E.filter (fun e => M.key s e.2 = j)).image (fun e => M.key r e.1)).card : ℝ) ≤
      (4 * highLoss M r s) * M.tagCap r * Real.sqrt ((M.N (r+1):ℝ) / M.U r + 2) := by
  classical
  let K := (E.filter (fun e => M.key s e.2 = j)).image (fun e => M.key r e.1)
  have hf : (K.filter (fun i => M.edges r s E i j ≠ 0)) = K := by
    apply filter_eq_self.mpr
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact card_ne_zero.mpr ⟨e,mem_filter.mpr ⟨(mem_filter.mp he).1,rfl,(mem_filter.mp he).2⟩⟩
  have h := old_edge_card M hl hrs K E keep hE (lo:=0) (len:=M.N (r+1)) (fun e he =>
    mem_Ico.mpr ⟨Nat.zero_le _,by simpa using (mem_filter.mp (hE he)).2.2.1⟩) j
  rw [hf] at h
  have he : (0:ℝ) ≤ highLoss M r s := by unfold highLoss; positivity
  refine h.trans ?_
  unfold oldDegree
  rw [mul_right_comm (4*highLoss M r s)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  simpa using add_le_add_right (Nat.cast_div_le (m:=M.N (r+1)) (n:=M.U r) (α:=ℝ)) 2

end Erdos66.Roll.Remote17
