import Mathlib
import Submission.E101.Extract.CuspInfoBasic

/-!
# The information ledger on an adaptive binary cut tree

The same tree of *row tests* can be used for both diagonal role pairs. The sender
may change at each node; readability for each role pair is checked there, not at
the root. No balance, nonemptiness of children or injectivity is needed for the
identity. Stopping short leaves a residual bill, not an equality with zero.
-/

namespace E101.CuspInfo

noncomputable section

variable {ρ α β : Type*}

inductive Sender | fst | snd

/-- A bit test on rows, with the designated sending slot. Low = `false`. -/
inductive Tree (ρ : Type*)
  | leaf
  | cut (d : Sender) (T : ρ → Bool) (lo hi : Tree ρ)

/-- Mutual information of the *other* slot with this bit in the parent law. -/
def cutInfo (s : Finset ρ) (X : ρ → α) (Y : ρ → β) (d : Sender) (T : ρ → Bool) : ℝ :=
  match d with
  | .fst => mutualInfo s Y T
  | .snd => mutualInfo s X T

def Tree.Readable : Tree ρ → Finset ρ → (ρ → α) → (ρ → β) → Prop
  | .leaf, _, _, _ => True
  | .cut d T lo hi, s, X, Y =>
    (match d with | .fst => Reads s X T | .snd => Reads s Y T) ∧
    lo.Readable (fiber s T false) X Y ∧ hi.Readable (fiber s T true) X Y

/-- Leaves have at most one actual row. No requirement on unused labels. -/
def Tree.Resolves : Tree ρ → Finset ρ → Prop
  | .leaf, s => s.card ≤ 1
  | .cut _ T lo hi, s => lo.Resolves (fiber s T false) ∧ hi.Resolves (fiber s T true)

def Tree.sumInternal : Tree ρ → Finset ρ → (Finset ρ → Sender → (ρ → Bool) → ℝ) → ℝ
  | .leaf, _, _ => 0
  | .cut d T lo hi, s, f => f s d T + lo.sumInternal (fiber s T false) f +
      hi.sumInternal (fiber s T true) f

def Tree.sumLeaves : Tree ρ → Finset ρ → (Finset ρ → ℝ) → ℝ
  | .leaf, s, f => f s
  | .cut _ T lo hi, s, f => lo.sumLeaves (fiber s T false) f + hi.sumLeaves (fiber s T true) f

/-- `∑_{internal u} (#u / #root) I_u(receiver; T_u)`. -/
def Tree.weightedCost (t : Tree ρ) (s : Finset ρ) (X : ρ → α) (Y : ρ → β) : ℝ :=
  t.sumInternal s (fun u d T => (u.card : ℝ) / s.card * cutInfo u X Y d T)

/-- `∑_{leaf u} (#u / #root) I_u(X; Y)`. -/
def Tree.remainder (t : Tree ρ) (s : Finset ρ) (X : ρ → α) (Y : ρ → β) : ℝ :=
  t.sumLeaves s (fun u => (u.card : ℝ) / s.card * mutualInfo u X Y)

lemma weighted_mutualInfo (s : Finset ρ) (n : ℝ) (X : ρ → α) (Y : ρ → β) :
    (s.card : ℝ) / n * mutualInfo s X Y = infoMass s X Y / n := by
  rw [← card_mul_mutualInfo]; ring

/-- Conditional chain rule with the actual (possibly zero) branch probabilities. -/
theorem mutualInfo_cut_right {s : Finset ρ} (X : ρ → α) {Y : ρ → β} {T : ρ → Bool}
    (h : Reads s Y T) : mutualInfo s X Y = mutualInfo s X T +
      law s T false * mutualInfo (fiber s T false) X Y +
      law s T true * mutualInfo (fiber s T true) X Y := by
  simp only [law, weighted_mutualInfo]
  rw [mutualInfo, mutualInfo, ← add_div, ← add_div, infoMass_cut_right X h]

theorem mutualInfo_cut_left {s : Finset ρ} {X : ρ → α} (Y : ρ → β) {T : ρ → Bool}
    (h : Reads s X T) : mutualInfo s X Y = mutualInfo s Y T +
      law s T false * mutualInfo (fiber s T false) X Y +
      law s T true * mutualInfo (fiber s T true) X Y := by
  simpa only [mutualInfo_comm _ Y X] using mutualInfo_cut_right Y h

private lemma sum_ledger (t : Tree ρ) (s : Finset ρ) (X : ρ → α) (Y : ρ → β)
    (h : t.Readable s X Y) (n : ℝ) :
    t.sumInternal s (fun u d T => (u.card : ℝ) / n * cutInfo u X Y d T) +
    t.sumLeaves s (fun u => (u.card : ℝ) / n * mutualInfo u X Y) = infoMass s X Y / n := by
  induction t generalizing s with
  | leaf => simp only [Tree.sumInternal, Tree.sumLeaves, zero_add, weighted_mutualInfo]
  | cut d T lo hi ih₀ ih₁ =>
    obtain ⟨hs, hl, hr⟩ := h
    specialize ih₀ _ hl
    specialize ih₁ _ hr
    simp only [Tree.sumInternal, Tree.sumLeaves]
    cases d with
    | fst =>
      rw [cutInfo, weighted_mutualInfo, infoMass_cut_left Y hs, add_div, add_div]
      linarith only [ih₀, ih₁]
    | snd =>
      rw [cutInfo, weighted_mutualInfo, infoMass_cut_right X hs, add_div, add_div]
      linarith only [ih₀, ih₁]

/-- Information telescopes on the *unconditioned* uniform root row law. -/
theorem Tree.telescope (t : Tree ρ) (s : Finset ρ) (X : ρ → α) (Y : ρ → β)
    (h : t.Readable s X Y) : t.weightedCost s X Y + t.remainder s X Y = mutualInfo s X Y :=
  sum_ledger t s X Y h s.card

private lemma sum_terminal_zero (t : Tree ρ) (s : Finset ρ) (X : ρ → α) (Y : ρ → β)
    (h : t.Resolves s) (n : ℝ) :
    t.sumLeaves s (fun u => (u.card : ℝ) / n * mutualInfo u X Y) = 0 := by
  induction t generalizing s with
  | leaf => simp [Tree.sumLeaves, mutualInfo, infoMass_eq_zero_of_card_le_one h]
  | cut d T lo hi ih₀ ih₁ => rw [Tree.sumLeaves, ih₀ _ h.1, ih₁ _ h.2, add_zero]

theorem Tree.weightedCost_eq (t : Tree ρ) (s : Finset ρ) (X : ρ → α) (Y : ρ → β)
    (h : t.Readable s X Y) (hleaf : t.Resolves s) : t.weightedCost s X Y = mutualInfo s X Y := by
  simpa only [Tree.remainder, sum_terminal_zero t s X Y hleaf, add_zero] using t.telescope s X Y h

end
end E101.CuspInfo
