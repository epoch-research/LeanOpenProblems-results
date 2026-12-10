import Submission.Light.PLPorts
import Submission.Light.PLFinish
import Submission.Light.PLGlue

/-! # From local peeling to a negligible exceptional family

This isolates the quantifier order at a section 5/6 test. No demand for a
bounded *cardinality* of arbitrary subtrees is made. -/
namespace PP.PL
open Finset Filter
noncomputable section
open Classical

/-- A charged restriction of a leaf costs one inverse degree on its natural scale,
including at the threshold coefficient when β e = p. -/
theorem charged_small {β : ℝ} (hb : 0≤β) {K f : ℕ} (hf : 0<f) (q : ℕ) (M : ℕ → ℕ) :
    ∀ᶠ w in regime β K, q*(M w.B*(w.n*(K*w.d)^(f-1))) ≤ w.n*w.d^f := by
  filter_upwards [eventually_degree hb K (fun B => q*M B*K^(f-1))] with w hw
  have h := Nat.mul_le_mul_right (w.n*w.d^(f-1)) hw
  convert h using 1
  · rw [mul_pow]; ring
  · have he : w.d^f = w.d^(f-1)*w.d := by conv_lhs => rw [← Nat.sub_add_cancel (show 1≤f from hf),pow_succ]
    rw [he]
    ring

/-- Keep just the set-aside fibres after two genuinely negligible losses:
charged restrictions by the inverse-degree estimate, and the large-core
contradiction with tolerance fixed *before* the initial cap. -/
theorem negate_core {β : ℝ} (hb : 0≤β) {K f q : ℕ} (hf : 0<f) {X : Host K → Type*}
    (goal : Host K → Prop) (A : (w : Host K) → Finset (X w))
    (Bound Core : (w : Host K) → Finset (X w) → Prop) (M : ℕ → ℕ)
    (peel : ∀ w, ∃ (small charged core : Finset (X w)), A w ⊆ small ∪ charged ∪ core ∧
      Bound w small ∧ charged.card ≤ M w.B * (w.n*(K*w.d)^(f-1)) ∧ Core w core)
    (force : ∀ᶠ w in regime β K, ∀ S : Finset (X w), Core w S →
      w.n*w.d^f ≤ 2*q*S.card → goal w) :
    ∀ᶠ w in regime β K, ¬goal w → ∃ (keep lost : Finset (X w)), A w ⊆ keep∪lost ∧
      Bound w keep ∧ q*lost.card ≤ w.n*w.d^f := by
  filter_upwards [force,charged_small hb hf (2*q) M] with w hforce hsm
  intro hneg
  obtain ⟨small,charged,core,hcov,hs,hc,hco⟩ := peel w
  have hcore : 2*q*core.card < w.n*w.d^f := lt_of_not_ge (fun h => hneg (hforce core hco h))
  refine ⟨small,charged∪core,by simpa only [union_assoc] using hcov,hs,?_⟩
  have hcha := (Nat.mul_le_mul_left (2*q) hc).trans hsm
  have h := Nat.mul_le_mul_left q (card_union_le charged core)
  nlinarith only [hcore,hcha,h]

end
end PP.PL
