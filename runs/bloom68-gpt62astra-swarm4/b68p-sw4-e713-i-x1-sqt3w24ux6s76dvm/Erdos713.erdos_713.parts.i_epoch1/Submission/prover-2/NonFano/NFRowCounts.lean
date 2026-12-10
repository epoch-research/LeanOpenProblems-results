import Submission.NonFano.FanoDefs

/-! Finite counting tools for the row reduction. All errors count inputs, without
normalizing or rounding a real-valued tolerance to an integer. -/
namespace NonFano.RowReduction
open Finset

abbrev Perm (N : ℕ) := Equiv.Perm (Fin N)

/-- Indicator that a required test failed. -/
noncomputable def miss (p : Prop) : ℕ := by classical exact if p then 0 else 1

lemma miss_three {p q r s : Prop} (h : p → q → r → s) :
    miss s ≤ miss p + miss q + miss r := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;>
    simp_all [miss]

lemma failures_sum {α : Type*} [Fintype α] (p : α → Prop) :
    failures p = ∑ x, miss (p x) := by
  classical
  simp only [failures, card_filter, miss, ite_not]

lemma hd_sum {α : Type*} [Fintype α] (p q : Equiv.Perm α) :
    hdist p q = ∑ x, miss (p x = q x) := failures_sum _

lemma sum_renamed {α : Type*} [Fintype α] (e : Equiv.Perm α) (f : α → α → ℕ) :
    (∑ a, ∑ b, f (e a) (e b)) = ∑ a, ∑ b, f a b := by
  simp_rw [Equiv.sum_comp e (f _)]
  exact Equiv.sum_comp e (fun a => ∑ b, f a b)

lemma sum_rotate {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℕ) :
    (∑ c, ∑ a, ∑ b, f a b c) = ∑ a, ∑ b, ∑ c, f a b c := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable {N : ℕ}

/-- A slice whose scaled cost is at most the bound on the average. -/
lemma choose_slice (hN : 0 < N) (f : Fin N → ℕ) {k b : ℕ} (h : k * ∑ i, f i ≤ b * N) :
    ∃ i, k * f i ≤ b := by
  have h' : (∑ i, k * f i) ≤ ∑ _ : Fin N, b := by
    simpa [← mul_sum, Nat.mul_comm N b] using h
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le (s := univ) ⟨⟨0,hN⟩, mem_univ _⟩ h'
  exact ⟨i,hi⟩

/-- Counting form of Markov: each bad input spends at least `b` units. -/
lemma markov (f : Fin N → ℕ) (k b : ℕ) :
    failures (fun i => k * f i ≤ b) * b ≤ k * ∑ i, f i := by
  classical
  rw [failures_sum, sum_mul, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases h : k * f i ≤ b <;> simp [miss, h]
  omega

lemma card_pass (p : Fin N → Prop) [DecidablePred p] :
    (univ.filter p).card + failures p = N := by
  classical
  rw [card_filter, failures_sum, ← sum_add_distrib]
  calc
    _ = ∑ _ : Fin N, 1 := sum_congr rfl fun i _ => by by_cases h : p i <;> simp [miss, h]
    _ = N := by simp

noncomputable def sqErr (p : Perm N) := hdist (p*p) 1
noncomputable def clash (p q : Perm N) (x : Fin N) := miss (p (q x) = q (p x))

private lemma hd_right (p q t : Perm N) : hdist (p*t) (q*t) = hdist p q := by
  simp only [hd_sum, Equiv.Perm.mul_apply]
  exact Equiv.sum_comp t (fun i => miss (p i = q i))

private lemma sqErr_eq (p : Perm N) : sqErr p = hdist p p⁻¹ := by
  classical
  simp only [sqErr, hd_sum, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  apply sum_congr rfl
  intro x _
  have h : p (p x) = x ↔ p x = p.symm x := p.eq_symm_apply.symm
  rw [h]
  rfl

/-- Compare `p*q` to `q*p` through `p⁻¹*q` and `q⁻¹*p`. The middle comparison
is exactly the rectangle-square defect of `q⁻¹*p`. -/
lemma clash_le (p q : Perm N) :
    (∑ x, clash p q x) ≤ sqErr p + sqErr (q⁻¹*p) + sqErr q := by
  have h : (∑ x, clash p q x) ≤ hdist (p*q) (p⁻¹*q) +
      hdist (q⁻¹*p) (p⁻¹*q) + hdist (q*p) (q⁻¹*p) := by
    simp only [hd_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    apply miss_three
    intro h₁ h₂ h₃
    exact h₁.trans (h₂.symm.trans h₃.symm)
  simpa only [sqErr_eq, hd_right, mul_inv_rev, inv_inv] using h

end NonFano.RowReduction
