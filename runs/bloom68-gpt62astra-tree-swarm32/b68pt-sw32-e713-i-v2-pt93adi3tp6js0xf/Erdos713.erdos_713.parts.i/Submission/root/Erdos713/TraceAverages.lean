import Submission.Erdos713.Emission

/-! Mean and supremum of the role-pair kernel and its spectator-loss rows. -/

open scoped Classical BigOperators
set_option linter.unusedSectionVars false
namespace E713.Fine
open RunKernel PPath
variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
noncomputable section

lemma event_nonneg {T : Type*} [Fintype T] {w : T → ℝ} (hw : ∀r, 0 ≤ w r) (p : T → Prop) :
    0 ≤ event w p := by
  apply Finset.sum_nonneg; intro r _; split_ifs <;> first | exact hw r | rfl

theorem weight_total (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V)
    (k : ℕ) (a b : V) : ∑r : Trace k V, wfun D K Δ pin near k a b r =
      ((mass (P D K Δ pin near))^k * A D Δ) a b := by
  simpa using sum_weight (fun _:Fin k => P D K Δ pin near) (A D Δ) a b

lemma event_le_sum {T : Type*} [Fintype T] {w : T → ℝ} (hw : ∀r,0≤w r) (p : T → Prop) :
    event w p ≤ ∑r,w r := by
  apply Finset.sum_le_sum; intro r _; split_ifs <;> first | exact hw r | rfl

theorem densityAt_nonneg (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V)
    (k : ℕ) (a b : V) (hS : Bi (A D Δ)) : 0 ≤ densityAt D K Δ pin near k a b :=
  event_nonneg (wfun_nonneg D K Δ pin near a b hS) _

theorem densityAt_native (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V)
    (k : ℕ) (a b : V) (hS : Bi (A D Δ)) : densityAt D K Δ pin near k a b ≤ (A D Δ^(2*k+1)) a b := by
  calc
    _ ≤ ∑r : Trace k V, wfun D K Δ pin near k a b r := event_le_sum (wfun_nonneg D K Δ pin near a b hS) _
    _ = _ := weight_total ..
    _ ≤ _ := cell_chain_dom (fun x y => Wedge.mass_strong_nonneg D K Δ pin near x y) hS (mass_dom D K Δ pin near) k a b

lemma scaled_average [Nonempty V] (f : V → V → ℝ) :
    (𝔼 x, 𝔼 y, Fintype.card V * f y x) = (∑x, ∑y,f x y) / Fintype.card V := by
  simp only [Fintype.expect_eq_sum_div_card, ←Finset.mul_sum, mul_div_cancel_left₀ _ (show (Fintype.card V:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  rw [Finset.sum_comm]

lemma contamination_bound {k B ℓ : ℕ} (r : Trace k V) (pin : V→V→Finset W) (near : W→Finset V)
    (hp : ∀x y,(pin x y).card≤ℓ) (hn : ∀z,(near z).card≤B) :
    (Finset.univ.filter (fun z=>contam pin near r z)).card ≤ k*(2*ℓ)*B := by
  let q := markSet pin r
  have hq : q.card ≤ k*(2*ℓ) := by
    calc
      _ ≤ ∑i:Fin k,(mr pin (r i)).card := Finset.card_biUnion_le
      _ ≤ ∑_:Fin k,2*ℓ := Finset.sum_le_sum fun i _ =>
        (Finset.card_union_le _ _).trans <| by have := hp (r i).2.2.2 (r i).2.1; have := hp (r i).2.2.2 (r i).2.2.1; omega
      _ = _ := by simp
  have he : Finset.univ.filter (fun z=>contam pin near r z) = q.biUnion near := by
    apply Finset.ext; intro z
    constructor
    · intro h; exact Finset.mem_biUnion.mpr (Finset.mem_filter.mp h).2
    · intro h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_biUnion.mp h⟩
  rw [he]
  calc
    _ ≤ ∑w∈q,(near w).card := Finset.card_biUnion_le
    _ ≤ ∑_w∈q,B := Finset.sum_le_sum (fun w _=>hn w)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right B hq

lemma event_fiber {R : Type*} [Fintype R] (w : R → ℝ) (hw : ∀r,0≤w r) (Good : R → Prop) (g : R → V → Prop)
    (B : ℕ) (hB : ∀r,(Finset.univ.filter (g r)).card≤B) :
    (∑z : V, event w (fun r=> Good r ∧ g r z)) ≤ B * event w Good := by
  unfold event
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum; intro r _
  by_cases h : Good r
  · simp only [h,true_and,if_true, ←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB r) (hw r)
  · simp [h]

/-- The normalized budget for a nonincident role, averaged at fixed endpoints. -/
theorem spectator_average [Nonempty V] (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V)
    {k B ℓ:ℕ} (hp : ∀x y,(pin x y).card≤ℓ) (hn : ∀w,(near w).card≤B) (a b : V) (Ccap : ℝ)
    (hS : Bi (A D Δ)) (hc : Fintype.card V * densityAt D K Δ pin near k a b ≤ Ccap) :
    (𝔼 z : V, Fintype.card V * spectator D K Δ pin near k a b z) ≤ (k*(2*ℓ)*B : ℕ) * Ccap / Fintype.card V := by
  rw [Fintype.expect_eq_sum_div_card, ←Finset.mul_sum,
      mul_div_cancel_left₀ _ (show (Fintype.card V:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have h := event_fiber (wfun D K Δ pin near k a b) (wfun_nonneg D K Δ pin near a b hS)
    (Good pin near a b) (contam pin near) _ (fun r => contamination_bound r pin near hp hn)
  apply h.trans
  change _ * densityAt D K Δ pin near k a b ≤ _
  apply (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  calc
    _ = ((k*(2*ℓ)*B:ℕ):ℝ) * (Fintype.card V * densityAt D K Δ pin near k a b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)

end
end E713.Fine
