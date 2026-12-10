import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Erdos104.Coarse
variable {E A B : Type*}
theorem card_le_pow_mul_hit [DecidableEq E] (S0 hit : Finset E) (H : ℕ → Finset E → Prop)
    {t Q M : ℕ}
    (hstep : ∀ j < t, ∀ S, H j S → ∃ T : Finset (Finset E),
      (∀ c ∈ T, H (j + 1) c ∧ c ⊆ S) ∧ (T : Set (Finset E)).PairwiseDisjoint id ∧
        S.card ≤ Q * ∑ c ∈ T, c.card)
    (hterm : ∀ S, H t S → S.card ≤ M ∧ (S ∩ hit).Nonempty) (h0 : H 0 S0) :
    S0.card ≤ Q ^ t * M * (S0 ∩ hit).card := by
  have bound (d : ℕ) : ∀ j, j + d = t → ∀ S, H j S →
      S.card ≤ Q ^ d * M * (S ∩ hit).card := by
    induction d with
    | zero =>
      intro j hj S hS
      change j = t at hj
      subst j
      obtain ⟨hM, hhit⟩ := hterm S hS
      simpa only [pow_zero, one_mul] using hM.trans (Nat.le_mul_of_pos_right M hhit.card_pos)
    | succ d ih =>
      intro j hj S hS
      obtain ⟨T, hchild, hdis, hpass⟩ := hstep j (by omega) S hS
      have hd : (T : Set (Finset E)).PairwiseDisjoint (fun c ↦ c ∩ hit) :=
        hdis.mono fun _ ↦ Finset.inter_subset_left
      have hcount : ∑ c ∈ T, (c ∩ hit).card ≤ (S ∩ hit).card := by
        rw [← Finset.card_biUnion hd]
        exact Finset.card_le_card <| Finset.biUnion_subset_iff_forall_subset.mpr
          fun c hc ↦ Finset.inter_subset_inter_right (hchild c hc).2
      calc
        S.card ≤ Q * ∑ c ∈ T, c.card := hpass
        _ ≤ Q * ∑ c ∈ T, Q ^ d * M * (c ∩ hit).card :=
          Nat.mul_le_mul_left _ <| Finset.sum_le_sum fun c hc ↦
            ih (j + 1) (by omega) c (hchild c hc).1
        _ ≤ Q * (Q ^ d * M * (S ∩ hit).card) := by
          rw [← Finset.mul_sum]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcount)
        _ = Q ^ (d + 1) * M * (S ∩ hit).card := by simp only [pow_succ', Nat.mul_assoc]
  exact bound t 0 (Nat.zero_add t) S0 h0
section Menus
variable [DecidableEq A] [DecidableEq B]
end Menus
end Erdos104.Coarse
