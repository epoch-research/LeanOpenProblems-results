import Submission.Erdos713.PPath

/-! # The terminal endpoint error for a marked chain -/

open Finset
namespace E713.PPath
variable {k : ℕ} {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

def terminalBlock (marks : V → V → Finset W) (near : W → Finset V) (a : V) (r : Trace k V) : Finset V :=
  insert a (coreSet r) ∪ (markSet marks r).biUnion near

@[simp] theorem mem_terminalBlock {marks : V → V → Finset W} {near : W → Finset V} {a b : V} {r : Trace k V} :
    b ∈ terminalBlock marks near a r ↔ b ∈ insert a (coreSet r) ∨ ∃ w ∈ markSet marks r, b ∈ near w := by
  simp only [terminalBlock, mem_union, mem_biUnion]

/-- Number of choices spoiled by coincidence or a heavy mark at the terminal vertex. -/
theorem terminalBlock_card_le {marks : V → V → Finset W} {near : W → Finset V} (a : V) (r : Trace k V)
    {C M J : ℝ} (hc : ((coreSet r).card : ℝ) ≤ C) (hm : ((markSet marks r).card : ℝ) ≤ M)
    (hJ : 0 ≤ J) (hn : ∀ w, ((near w).card : ℝ) ≤ J) :
    ((terminalBlock marks near a r).card : ℝ) ≤ C + 1 + M * J := by
  have h1 : ((insert a (coreSet r)).card : ℝ) ≤ C + 1 := by
    calc
      _ ≤ (coreSet r).card + (1:ℝ) := by exact_mod_cast card_insert_le a (coreSet r)
      _ ≤ _ := by linarith
  have h2 : (((markSet marks r).biUnion near).card : ℝ) ≤ M * J := by
    calc
      _ ≤ ∑ w ∈ markSet marks r, ((near w).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := markSet marks r) (t := near))
      _ ≤ ∑ _w ∈ markSet marks r, J := sum_le_sum fun w _ ↦ hn w
      _ ≤ _ := by simpa only [sum_const, nsmul_eq_mul] using mul_le_mul_of_nonneg_right hm hJ
  have hu := card_union_le (insert a (coreSet r)) ((markSet marks r).biUnion near)
  exact le_trans (by exact_mod_cast hu) (add_le_add h1 h2)

/-- Given any nonnegative subprobability prefix mass on the trace, terminal collisions and
endpoint-heavy marks remove at most `δ * (C + 1 + M*J)` mass. May be applied to a clipped
prefix: the cardinality bounds are only needed on its positive support. -/
theorem terminal_loss {marks : V → V → Finset W} {near : W → Finset V} (a : V) (ω : Trace k V → ℝ)
    (S : V → V → ℝ) {δ C M J : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hS : ∀ u b, S u b ≤ δ) (hω : ∀ r, 0 ≤ ω r) (h1 : ∑ r, ω r ≤ 1)
    (hc : ∀ r, 0 < ω r → ((coreSet r).card : ℝ) ≤ C)
    (hm : ∀ r, 0 < ω r → ((markSet marks r).card : ℝ) ≤ M)
    (hn : ∀ w, ((near w).card : ℝ) ≤ J) :
    (∑ b : V, ∑ r : Trace k V,
        if b ∈ terminalBlock marks near a r then ω r * S (last a r) b else 0) ≤ δ * (C + 1 + M * J) := by
  classical
  rw [sum_comm]
  calc
    _ ≤ ∑ r : Trace k V, (ω r) * (δ * (C + 1 + M * J)) := by
      apply sum_le_sum
      intro r _
      by_cases hz : ω r = 0
      · simp [hz]
      have hp : 0 < ω r := (hω r).lt_of_ne' hz
      rw [sum_ite_mem, univ_inter]
      calc
        _ ≤ ∑ _b ∈ terminalBlock marks near a r, ω r * δ := sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hS _ b) (hω r)
        _ ≤ _ := by
          have hh := terminalBlock_card_le a r (hc r hp) (hm r hp) hJ hn
          calc
            _ = (ω r * δ) * ((terminalBlock marks near a r).card : ℝ) := by simp [mul_comm]
            _ ≤ (ω r * δ) * (C + 1 + M * J) := mul_le_mul_of_nonneg_left hh (mul_nonneg (hω r) hδ)
            _ = _ := mul_assoc _ _ _
    _ ≤ _ := by
      simpa only [← sum_mul, one_mul] using mul_le_mul_of_nonneg_right h1 (show 0 ≤ δ*(C+1+M*J) by positivity)

end E713.PPath
