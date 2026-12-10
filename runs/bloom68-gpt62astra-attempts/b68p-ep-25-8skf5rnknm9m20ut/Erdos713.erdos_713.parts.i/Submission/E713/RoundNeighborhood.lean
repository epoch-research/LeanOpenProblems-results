import Submission.E713.RoundEdits

/-!
# Neighborhood-to-order theorem

`neighborhood_order` starts with finite rows, not already-rounded cosets. Inputs are
reflection closure on retained rows, the weighted edit/witness budget on point pairs,
and a single row-size window. It gives the ternary order restriction and removes the
affine constant. The required graph-counting and degree-stability estimates are not
assumptions on the permutation rounding in §3.
-/

namespace E713.Round
open Finset
noncomputable section
variable {K R : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

/-- If a simultaneous nonzero shift fixes every rounded row, two generic good pairs
would put four distinct points inside the same original intersection of size at most three. -/
theorem zero_of_cover_shift (old : R → Finset K) (new : R → Set K) (c : K)
    (hinv : ∀ r x, x ∈ new r ↔ x+c ∈ new r)
    (hgood : 2*loss (GoodCover old new) + 3*Fintype.card K < (Fintype.card K)^2) : c = 0 := by
  classical
  by_contra hc
  let P := GoodCover old new
  let shift := (Equiv.addRight c).prodCongr (Equiv.addRight c)
  have diag (f : K → K) : loss (fun p : K × K => p.2 ≠ f p.1) = Fintype.card K := by
    rw [loss_prod]; simp [loss,hits]
  let Q (p : K × K) := p.2 ≠ p.1 ∧ p.2 ≠ p.1+c ∧ p.2 ≠ p.1-c
  have hq : loss Q ≤ 3*Fintype.card K := by
    apply ((loss_and_le _ _).trans (Nat.add_le_add (diag id).le
      ((loss_and_le _ _).trans (Nat.add_le_add (diag (·+c)).le (diag (·-c)).le)))).trans_eq
    omega
  have hh := (loss_and_le _ _).trans (Nat.add_le_add ((loss_and_le P (fun p => P (shift p))).trans
    (Nat.add_le_add_left (loss_comp_equiv shift P).le _)) hq)
  change 2*loss P + _ < _ at hgood
  obtain ⟨⟨u,v⟩,⟨hp,hp'⟩,hn⟩ := exists_of_loss_lt (hh.trans_lt (by
    rw [Fintype.card_prod]; nlinarith only [hgood]))
  obtain ⟨h₁,h₂,h₃⟩ := hn
  change v ≠ u at h₁; change v ≠ u+c at h₂; change v ≠ u-c at h₃
  have he : cover (fun r => ↑(old r)) (u,v) = cover (fun r => ↑(old r)) (u+c,v+c) :=
    hp.1.trans ((Set.ext (fun r => (hinv r u).and (hinv r v))).trans hp'.1.symm)
  obtain ⟨r,s,hr,hs,hcap⟩ := hp.2
  have hr' := he ▸ hr; have hs' := he ▸ hs
  let T : Finset K := {u,v,u+c,v+c}
  have hsub : T ⊆ old r ∩ old s := by
    intro x hx; simp only [T, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_inter.mpr ⟨hr.1,hs.1⟩
    · exact mem_inter.mpr ⟨hr.2,hs.2⟩
    · exact mem_inter.mpr ⟨hr'.1,hs'.1⟩
    · exact mem_inter.mpr ⟨hr'.2,hs'.2⟩
  have huv : u ≠ v+c := fun e => h₃ (eq_sub_iff_add_eq.mpr e.symm)
  have hcard : T.card = 4 := by
    simp [T,card_insert_of_notMem,h₁.symm,h₂,huv,hc]
  have := card_le_card hsub; omega

variable [Fintype R]

/-- The original point-pair condition, independent of the yet-to-be-chosen cosets. -/
def witnessed (old : R → Finset K) (p : K × K) : Prop := ∃ r s,
  r ∈ cover (fun i => ↑(old i)) p ∧ s ∈ cover (fun i => ↑(old i)) p ∧ ((old r) ∩ (old s)).card ≤ 3

open Classical in
/-- Cost allowance for editing retained rows to cosets and replacing discarded rows with ∅. -/
def neighborhoodBudget (old : R → Finset K) (keep : Set R) (tol : R → ℕ) : ℕ :=
  loss (witnessed old) + ∑ r, if r ∈ keep then
    2*(old r).card*tol r + 2*((old r).card+4*tol r)*(5*tol r) else 2*(old r).card^2

/-- A finite version of the §4 order and constant argument. The window hypotheses only
refer to the *original* typical row. The two strict budget inequalities suffice, for
instance, for `o(|K|²)` errors and `|K| → ∞`. -/
theorem neighborhood_order (old : R → Finset K) (c : K) (keep : Set R) (tol : R → ℕ)
    (hrow : ∀ r ∈ keep, 6*tol r < (old r).card ∧ reflectionLoss (old r) c ≤ (tol r)^2)
    (hsmall : 12*neighborhoodBudget old keep tol < (Fintype.card K)^2)
    (hshift : 2*neighborhoodBudget old keep tol + 3*Fintype.card K < (Fintype.card K)^2)
    (hwindow : ∃ r ∈ keep, 2*Nat.card K < ((old r).card-tol r)^2 ∧
      ((old r).card+4*tol r)^2 < 4*Nat.card K) :
    c = 0 ∧ (∀ x : K, (3:ℕ) • x = 0) ∧ ∃ i j : ℕ, Nat.card K = 3^j ∧ j+1 = 2*i := by
  classical
  let F (r : R) (hr : r ∈ keep) := Classical.choice <| round_coset (old r) c (hrow r hr).1 (hrow r hr).2
  let new (r : R) : Finset K := if hr : r ∈ keep then (F r hr).cell else ∅
  have hc (r : R) : CosetOrEmpty (↑(new r) : Set K) := by
    by_cases hr : r ∈ keep
    · simpa only [new, dif_pos hr] using (F r hr).isCoset
    · exact Or.inl (by simp [new,hr])
  have hb : loss (GoodCover old (fun r => ↑(new r))) ≤ neighborhoodBudget old keep tol := by
    apply (goodCover_edit_bound old new).trans
    unfold neighborhoodBudget; rw [add_comm (loss _)]
    apply Nat.add_le_add_right; apply sum_le_sum
    intro r _; by_cases hr : r ∈ keep
    · simp only [new, dif_pos hr, if_pos hr]
      have hs := (F r hr).size_upper; rw [← (F r hr).card_cell] at hs
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (F r hr).old_sdiff)
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) (F r hr).cell_sdiff)
    · simp [new,hr,sq,mul_assoc]
  obtain ⟨r,hr,hlo,hhi⟩ := hwindow
  let f := F r hr
  have hl : (old r).card-tol r ≤ Nat.card f.H := by have := f.size_lower; omega
  obtain ⟨he,i,j,_,hj,hij⟩ := cover_ternary old (fun r => ↑(new r)) hc
    ((Nat.mul_le_mul_left 12 hb).trans_lt hsmall) f.H (hlo.trans_le (Nat.pow_le_pow_left hl _))
    ((Nat.pow_le_pow_left f.size_upper _).trans_lt hhi)
  refine ⟨zero_of_cover_shift old (fun r => ↑(new r)) c ?_
    ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 hb) _).trans_lt hshift),he,i,j,hj,hij⟩
  intro r x
  by_cases hr : r ∈ keep
  · let f := F r hr
    have hc : c ∈ f.H := by simpa only [he, sub_zero] using f.constant
    change x ∈ new r ↔ x+c ∈ new r
    simp only [new, dif_pos hr, CosetFit.mem_cell]
    change x-f.g ∈ f.H ↔ x+c-f.g ∈ f.H
    rw [show x+c-f.g = (x-f.g)+c by abel]
    exact ⟨fun hx => f.H.add_mem hx hc, fun hx => by simpa using f.H.sub_mem hx hc⟩
  · simp [new,hr]

end
end E713.Round
