import Submission.EGStageBound

/-!
# Paying for all recursive stages

A descent from exponent `t` to `p < t` spends the still-unused account at index `p`.
The vertex loss pays linearly for the other terms. The entire account on `n` vertices
has size at most `2 * A * n`, even for unbounded initial exponent.
-/
namespace Erdos184.EG
open Finset
variable {V : Type*} {A : ℕ}

private theorem cost_with_account (h : StageBound V A) (t : ℕ) (S : Finset V) (E : Edges V)
    (hl : Loopless E) (hs : Supported E S) (hm : E.card ≤ S.card * (2^t)^10000) :
    cost E ≤ A*S.card + ∑ i ∈ range t, A*S.card / 2^i := by
  induction t using Nat.strong_induction_on generalizing S E with
  | h t ih =>
    rcases h t S E hl hs hm with hterm | ⟨p, S', F, z, hp, hf, hfs, hn, hm', hz, hc⟩
    · exact hterm.trans (Nat.le_add_right ..)
    have hcost := ih p hp S' F hf hfs hm'
    have hsum : (∑ i ∈ range p, A*S'.card / 2^i) ≤ ∑ i ∈ range p, A*S.card / 2^i := by
      gcongr
    have hz' : z ≤ A*S.card / 2^p := (Nat.le_div_iff_mul_le (Nat.two_pow_pos p)).mpr hz
    have hadd : A * (S.card - S'.card) + A*S'.card = A*S.card := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hn]
    have hpref : (∑ i ∈ range (p+1), A*S.card / 2^i) ≤ ∑ i ∈ range t, A*S.card / 2^i :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hp) fun _ _ _ ↦ Nat.zero_le _
    rw [sum_range_succ] at hpref
    omega

/-- The sum of all charges is linear, independently of the initial scale. -/
theorem StageBound.cost_le (h : StageBound V A) (S : Finset V) (E : Edges V)
    (hl : Loopless E) (hs : Supported E S) : cost E ≤ (3*A)*S.card := by
  by_cases hS : S.Nonempty
  · let t := E.card
    have hm : E.card ≤ S.card*(2^t)^10000 := calc
      E.card ≤ 2^t := (show t < 2^t from Nat.lt_two_pow_self).le
      _ ≤ (2^t)^10000 := Nat.le_pow (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_left _ hS.card_pos
    have hb := cost_with_account h t S E hl hs hm
    have hg := Nat.geom_sum_le (by decide : 2 ≤ 2) (A*S.card) t
    simp only [show (2:ℕ)-1 = 1 by decide, Nat.div_one] at hg
    rw [Nat.mul_assoc]
    omega
  · have he : E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y => exact hS ⟨x, hs _ he x (Sym2.mem_mk_left x y)⟩
    simp [he]

/-- Make thresholds for the three local operations agree; constants can remain separate. -/
theorem linear_cost_of_oracles.{u} {C D Tc Td Te : ℕ}
    (hd : ∀ {V : Type u} [Fintype V], DenseBound V D Td)
    (hc : ∀ {V : Type u} [Fintype V], Compresses V C Tc)
    (he : ∀ {V : Type u} [Fintype V], Extracts V Te) :
    ∃ K : ℕ, ∀ {V : Type u} [Fintype V] (S : Finset V) (E : Edges V),
      Loopless E → Supported E S → cost E ≤ K*S.card := by
  let t := max Tc (max Td Te)
  have hD : Td ≤ t := (Nat.le_max_left ..).trans (Nat.le_max_right ..)
  have hC : Tc ≤ t := Nat.le_max_left ..
  have hE : Te ≤ t := (Nat.le_max_right ..).trans (Nat.le_max_right ..)
  obtain ⟨A, h⟩ := stages_of_oracles.{u} (C := C) (D := D) (T₀ := t)
    (fun {V} [Fintype V] x hx ↦ hd (V := V) x (hD.trans hx))
    (fun {V} [Fintype V] x hx ↦ hc (V := V) x (hC.trans hx))
    (fun {V} [Fintype V] x hx ↦ he (V := V) x (hE.trans hx))
  exact ⟨3*A, fun {V} _ S E hl hs ↦ (h (V := V)).cost_le S E hl hs⟩

end Erdos184.EG
