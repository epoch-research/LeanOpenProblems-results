import Submission.Erdos713.PPathGuard
import Submission.Erdos713.TerminalLoss

/-! # Retaining the density of clean decorated paths -/

namespace E713.PPath

open Finset Fintype
open scoped Classical BigOperators

variable {k : ℕ} {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

def initBlocked (marks : V → V → Finset W) (near : W → Finset V) (a : V) (r : Trace k V) : Prop :=
  ∃ w ∈ markSet marks r, a ∈ near w

/-- Pointwise in the initial role: all lost mass is charged to a bad prefix, a bad
terminal step, or a mark heavy at the initial role. Only the last one needs to be
averaged over the initial role. -/
theorem retention_row {marks : V → V → Finset W} {near : W → Finset V} (a : V)
    (μ : Trace k V → ℝ) (S : V → V → ℝ) {g t : ℝ}
    (hμ : ∀ r, 0 ≤ μ r) (hS : ∀ x y, 0 ≤ S x y) (hsub : ∀ x, ∑ y, S x y ≤ 1)
    (hguard : (∑ r, if ¬Guard marks near a r then μ r else 0) ≤ g)
    (hfinal : (∑ b : V, ∑ r : Trace k V, if b ∈ terminalBlock marks near a r
      then μ r * S (last a r) b else 0) ≤ t) :
    (∑ b : V, ∑ r, μ r * S (last a r) b) ≤
      (∑ b : V, ∑ r, if Good marks near a b r then μ r * S (last a r) b else 0) + g + t +
      (∑ b : V, ∑ r, if initBlocked marks near a r then μ r * S (last a r) b else 0) := by
  classical
  let w (b : V) (r : Trace k V) := μ r*S (last a r) b
  have hw (b r) : 0 ≤ w b r := mul_nonneg (hμ _) (hS ..)
  have hG : (∑ b, ∑ r, if ¬Guard marks near a r then w b r else 0) ≤ g := by
    rw [sum_comm]
    apply le_trans _ hguard
    apply sum_le_sum
    intro r _
    by_cases hr : Guard marks near a r
    · simp [hr]
    · simpa [hr,w,← mul_sum] using mul_le_mul_of_nonneg_left (hsub (last a r)) (hμ r)
  have hpt (b r) : w b r ≤ (if Good marks near a b r then w b r else 0) +
      (if ¬Guard marks near a r then w b r else 0) +
      (if b ∈ terminalBlock marks near a r then w b r else 0) +
      (if initBlocked marks near a r then w b r else 0) := by
    have hh : ¬ initBlocked marks near a r → b ∉ terminalBlock marks near a r →
        Guard marks near a r → Good marks near a b r := by
      intro hi hb hg
      have hn := mt mem_terminalBlock.mpr hb
      exact good_of_guard hg (fun h ↦ hn (.inl h)) (fun v hv hav ↦ hi ⟨v,hv,hav⟩)
        (fun v hv hbv ↦ hn (.inr ⟨v,hv,hbv⟩))
    split_ifs <;> first | linarith [hw b r] | tauto
  have h := sum_le_sum (s:=univ) (fun b _ ↦ sum_le_sum (s:=univ) (fun r _ ↦ hpt b r))
  simp only [sum_add_distrib] at h
  change _ ≤ _ + g + t + (∑ b,∑ r, if initBlocked marks near a r then w b r else 0)
  change (∑ b, ∑ r, if b ∈ terminalBlock marks near a r then w b r else 0) ≤ t at hfinal
  exact h.trans (add_le_add_left (add_le_add (add_le_add_right hG _) hfinal) _)

lemma expect_card_mul {U : Type*} [Fintype U] [Nonempty U] (f : U → ℝ) :
    (𝔼 u, (Fintype.card U : ℝ)*f u) = ∑ u, f u := by
  have hu : (Fintype.card U : ℝ) ≠ 0 := by positivity
  rw [Fintype.expect_eq_sum_div_card, ← mul_sum]
  field_simp

/-- Converting unnormalised row error budgets into a clean-kernel expectation bound. -/
theorem retention_mean [Nonempty V] {marks : V → V → Finset W} {near : W → Finset V}
    (μ : V → Trace k V → ℝ) (S : V → V → ℝ) {g t i p : ℝ}
    (hμ : ∀ a r, 0 ≤ μ a r) (hS : ∀ x y, 0 ≤ S x y) (hsub : ∀ x, ∑ y, S x y ≤ 1)
    (hguard : ∀ a, (∑ r, if ¬Guard marks near a r then μ a r else 0) ≤ g)
    (hfinal : ∀ a, (∑ b : V, ∑ r, if b ∈ terminalBlock marks near a r
      then μ a r * S (last a r) b else 0) ≤ t)
    (hinit : (𝔼 a, ∑ b : V, ∑ r, if initBlocked marks near a r then μ a r * S (last a r) b else 0) ≤ i)
    (hd : p ≤ 𝔼 a, 𝔼 b : V, (Fintype.card V : ℝ)* ∑ r, μ a r*S (last a r) b) :
    p - g - t - i ≤ 𝔼 a, 𝔼 b : V, (Fintype.card V : ℝ) *
      ∑ r, if Good marks near a b r then μ a r * S (last a r) b else 0 := by
  have hh := expect_le_expect (s:=univ) (fun a _ ↦ retention_row a (μ a) S (hμ a) hS hsub (hguard a) (hfinal a))
  simp only [expect_add_distrib, Fintype.expect_const] at hh
  simp only [expect_card_mul] at hd ⊢
  linarith

end E713.PPath
