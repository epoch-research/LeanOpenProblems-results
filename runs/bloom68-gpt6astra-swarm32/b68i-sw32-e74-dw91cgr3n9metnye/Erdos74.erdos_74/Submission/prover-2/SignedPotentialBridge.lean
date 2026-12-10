import Submission.SignedPotential
import Submission.SignedCycle28

/-! Interfaces between cycle parity, closed-walk parity, and a final binary cut. -/

open SimpleGraph

namespace Erdos74

lemma signedWalkSum_add {V : Type*} {G : SimpleGraph V}
    (w₀ w₁ : Sym2 V → ZMod 2) {u v : V} (p : G.Walk u v) :
    signedWalkSum (fun e ↦ w₀ e + w₁ e) p = signedWalkSum w₀ p + signedWalkSum w₁ p := by
  induction p with
  | nil => simp
  | cons h p ih => simp only [signedWalkSum_cons, ih]; ring

lemma signedWalkSum_difference_eq_zero {V : Type*} {G : SimpleGraph V}
    (w₀ w₁ : Sym2 V → ZMod 2) {u v : V} (p : G.Walk u v)
    (h : signedWalkSum w₀ p = signedWalkSum w₁ p) :
    signedWalkSum (fun e ↦ w₀ e + w₁ e) p = 0 := by
  rw [signedWalkSum_add, h]
  exact CharTwo.add_self_eq_zero _

lemma cycle_length_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) : c.length ≤ Fintype.card V := by
  have ht := hc.isPath_tail.length_lt
  rw [Walk.length_tail] at ht
  omega

/-- Vanishing of a signature on all simple cycles is enough to produce its binary potential. -/
theorem exists_binary_potential_of_cycles {V : Type*} (G : SimpleGraph V)
    (w : Sym2 V → ZMod 2)
    (hcycles : ∀ (v : V) (c : G.Walk v v), c.IsCycle → signedWalkSum w c = 0) :
    ∃ b : V → ZMod 2, ∀ ⦃u v : V⦄, G.Adj u v → w s(u, v) = b u + b v := by
  apply exists_binary_potential_of_closed_walks G w
  intro u p
  by_contra hp
  obtain ⟨v, c, hc, hcl, hcp⟩ :=
    Erdos74Signed.exists_cycle_nonzero_of_walkParity_ne_zero w p hp
  exact hcp (hcycles v c hc)

lemma closed_walk_parity_eq_length_of_cycles {V : Type*} (G : SimpleGraph V)
    (D : Sym2 V → ZMod 2)
    (hcycles : ∀ (v : V) (c : G.Walk v v), c.IsCycle →
      signedWalkSum D c = (c.length : ZMod 2))
    (u : V) (p : G.Walk u u) : signedWalkSum D p = (p.length : ZMod 2) := by
  have hz : signedWalkSum (fun e ↦ D e + 1) p = 0 := by
    by_contra h
    obtain ⟨v, c, hc, hcl, hcp⟩ :=
      Erdos74Signed.exists_cycle_nonzero_of_walkParity_ne_zero (fun e ↦ D e + 1) p h
    apply hcp
    change signedWalkSum (fun e ↦ D e + 1) c = 0
    rw [signedWalkSum_add_one, hcycles v c hc]
    exact CharTwo.add_self_eq_zero _
  rw [signedWalkSum_add_one] at hz
  have htwo : (p.length : ZMod 2) + (p.length : ZMod 2) = 0 :=
    CharTwo.add_self_eq_zero _
  linear_combination hz - htwo

/-- A terminal-scale parity signature already specifies a genuine binary cut. -/
theorem exists_integer_cut_of_short_cycle_signature {V : Type*} [Fintype V]
    (G : SimpleGraph V) (D : Sym2 V → ZMod 2) (L : ℕ)
    (hL : Fintype.card V ≤ L)
    (hcycles : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≤ L →
      signedWalkSum D c = (c.length : ZMod 2)) :
    ∃ b : V → ℤ, (∀ v, b v = 0 ∨ b v = 1) ∧
      ∀ ⦃u v : V⦄, G.Adj u v → D s(u, v) = 1 + ((b u - b v : ℤ) : ZMod 2) := by
  apply exists_integer_cut_of_full_parity_signature G D
  apply closed_walk_parity_eq_length_of_cycles G D
  intro v c hc
  exact hcycles v c hc ((cycle_length_le_card hc).trans hL)

end Erdos74

