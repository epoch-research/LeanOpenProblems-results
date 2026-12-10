import Submission.Proof66.Work66.Model

/-! The smallest far summands are immaterial after the single state in each late cell is fixed.
In fact, all of them together give at most two representations, regardless of the early states. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Layout.Pin
open Finset

variable (L : Layout)

/-- The pin modulus cannot exceed its cell width. -/
theorem D_le_M (i : ℕ) : L.D i ≤ L.M i :=
  prod_le_prod_of_subset_of_one_le' (range_mono (L.bot_le i)) (fun s _ _ ↦ (L.slot s).size_gt_one.le)

/-- If `a` occupies less than a full cell width then `n-a` is in one of two particular cells. -/
theorem two_cells {a n : ℕ} (i : ℕ) (ha : a < L.M i) (han : a ≤ n) :
    L.cell i (n-a) ∈ ({L.cell i n, L.cell i n - 1} : Finset ℕ) := by
  have h := Nat.add_div (a:=a) (b:=n-a) (L.M_pos i)
  rw [Nat.add_sub_of_le han, Nat.div_eq_of_lt ha, Nat.zero_add] at h
  simp only [cell, mem_insert, mem_singleton]
  split at h
  · right; simp [h]
  · left; simpa using h.symm

/-- For a fixed target and late cell, the sampled pin uniquely determines a small early summand. -/
theorem same_cell_unique (ω : L.Sample) {n i a a' : ℕ} (ha : a < L.D i) (ha' : a' < L.D i)
    (han : a ≤ n) (ha'n : a' ≤ n) (hcell : L.cell i (n-a) = L.cell i (n-a'))
    (hw : ω (i,L.cell i (n-a)) = some (L.want i (n-a)))
    (hw' : ω (i,L.cell i (n-a')) = some (L.want i (n-a'))) : a = a' := by
  rw [hcell] at hw
  have he := Option.some.inj (hw.symm.trans hw')
  have hpin : (n-a) ≡ (n-a') [MOD L.D i] := congrArg (fun x : L.State i ↦ x.1.val) he
  have hsum : a + (n-a) ≡ a' + (n-a') [MOD L.D i] := by
    rw [Nat.add_sub_of_le han, Nat.add_sub_of_le ha'n]
  exact (hpin.add_right_cancel hsum).eq_of_lt_of_lt ha ha'

/-- All admissible pairs whose early term is shorter than the late pin modulus. This is an
upper envelope: there is no eligibility, cell gating, or stage condition on the early term. -/
noncomputable def candidates (ω : L.Sample) (i n : ℕ) := by
  classical
  exact (range (L.D i)).filter (fun a ↦ a ≤ n ∧ ω (i,L.cell i (n-a)) = some (L.want i (n-a)))

@[simp] theorem mem_candidates {ω : L.Sample} {i n a : ℕ} :
    a ∈ candidates L ω i n ↔ a < L.D i ∧ a ≤ n ∧ ω (i,L.cell i (n-a)) = some (L.want i (n-a)) := by
  classical simp [candidates]

/-- Deterministic, simultaneous in every sample and every target. -/
theorem card_candidates_le_two (ω : L.Sample) (i n : ℕ) : (candidates L ω i n).card ≤ 2 := by
  classical
  let f (a : ℕ) := L.cell i (n-a)
  let C : Finset ℕ := {L.cell i n, L.cell i n - 1}
  apply le_trans (card_le_card_of_injOn (s:=candidates L ω i n) (t:=C) f ?_ ?_) ?_
  · intro a ha
    obtain ⟨h₁,h₂,_⟩ := (mem_candidates L).mp ha
    exact two_cells L i (h₁.trans_le (D_le_M L i)) h₂
  · intro a ha a' ha' he
    obtain ⟨h₁,h₂,h₃⟩ := (mem_candidates L).mp ha
    obtain ⟨h₁',h₂',h₃'⟩ := (mem_candidates L).mp ha'
    exact same_cell_unique L ω h₁ h₁' h₂ h₂' he h₃ h₃'
  · simpa [C] using card_insert_le (L.cell i n) ({L.cell i n - 1} : Finset ℕ)

/-- Cardinality API for any restricted set of genuine small+large representations,
with the late summand in stage `i` and early summand bounded by the pin modulus. -/
theorem card_small_realized_le_two (ω : L.Sample) (i n : ℕ) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a < L.D i ∧ a ≤ n ∧ L.stage (n-a) = i ∧ n-a ∈ L.realization ω) : A.card ≤ 2 := by
  apply le_trans (card_le_card (t:=candidates L ω i n) ?_) (card_candidates_le_two L ω i n)
  intro a ha
  obtain ⟨hs, hn, hi, hb⟩ := hA a ha
  subst i
  exact (mem_candidates L).mpr ⟨hs, hn, hb.2.2⟩

end E66.Layout.Pin
