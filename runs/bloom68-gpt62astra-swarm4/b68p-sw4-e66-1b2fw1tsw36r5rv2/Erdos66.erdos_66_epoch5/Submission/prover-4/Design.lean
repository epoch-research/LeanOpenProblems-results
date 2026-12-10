import Submission.StageData
import Submission.GuardedCellBase

/-! # Parameters shared by the local representation and global selector estimates -/
noncomputable section
namespace Erdos66.Assembly
open Finset Filter Schedule

/-- Availability predicate; only the palette and colors need to be recovered from the
 prime chosen by the ladder. -/
def Local (K h p : ℕ) : Prop := ∃ (L : ℕ) (hp : Fact p.Prime),
  0 < L ∧ L^(h^2) ≤ p^10 ∧ Nonempty (@RawMask.Seed p K L (6*h) hp (56*(K:ℝ)^(3/4:ℝ)))

/-- `E` is the requested precision denominator; `r` is a required guard divisor.
`charge` may depend on all previously chosen finite sizes. -/
structure Design (E r : ℕ→ℕ) (charge : ℕ→ℕ→ℕ→ℕ→ℕ→ℝ) where
  a : ℕ→ℕ
  h : ℕ→ℕ
  sizing : ∀ t, 4 ≤ h t ∧ (E t)^4 ≤ 2^(a t) ∧ E t*h t ≤ 2^(a t) ∧ E t*2^(a t) ≤ (h t)^2
  S : Ladder (fun t p => Local (2^(a t)) (h t) p) a (tierReserve a r)
    (tableBudget (fun t m => charge t (2^(a t)) (h t) (tierReserve a r t) m)) 34 false

/-- All global requirements can be paid *after* the finite quantitative field lemma. -/
theorem design_of_local (E r : ℕ→ℕ) (hr : ∀ t, 0 < r t) (charge : ℕ→ℕ→ℕ→ℕ→ℕ→ℝ)
    (hl : ∀ K h, 4 ≤ h → ∀ᶠ x : ℝ in atTop, ∃ p, Local K h p ∧ x ≤ p ∧ (p:ℝ) ≤ x^8) :
    Nonempty (Design E r charge) := by
  obtain ⟨a,h,hs,⟨S⟩⟩ := scheduled_parameters E r hr 34 (fun _ K h p => Local K h p) charge
    (fun _ K h hh => hl K h hh)
  exact ⟨⟨a,h,hs,S⟩⟩

namespace Design
variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

def psize (f : ℕ) := (W.S.allowed f).choose
private theorem factP (f : ℕ) : Fact (W.S.p f).Prime := (W.S.allowed f).choose_spec.choose
private lemma facts (f : ℕ) : 0 < W.psize f ∧ W.psize f ^ ((W.h (W.S.k f))^2) ≤ (W.S.p f)^10 ∧
    Nonempty (@RawMask.Seed (W.S.p f) (W.S.K f) (W.psize f) (6*(W.h (W.S.k f))) (W.factP f)
      (56*(W.S.K f : ℝ)^(3/4:ℝ))) := (W.S.allowed f).choose_spec.choose_spec

/-- Realized family of guarded prime-field cells. -/
def fam : GuardedCell.Family where
  p := W.S.p
  K := W.S.K
  L := W.psize
  R := W.S.R
  EB f := 6*W.h (W.S.k f)
  ED f := 56*(W.S.K f : ℝ)^(3/4:ℝ)
  prime := W.factP
  hK f := pow_pos (by decide) _
  hR := W.S.R_pos
  seed f := (W.facts f).2.2.some

/-- The infinite scheduled mask; `lay.key` indexes the random choices. -/
abbrev lay : Geom.Layout := GuardedCell.layout W.fam W.S.start Ladder.topEnd (W.S.occ 32)

lemma aligned : W.S.Aligned 32 W.lay := ⟨rfl,rfl,rfl,rfl,rfl⟩

lemma pal_pos (f : ℕ) : 0 < W.fam.L f := (W.facts f).1
lemma pal_pow (f : ℕ) : W.fam.L f ^ ((W.h (W.S.k f))^2) ≤ (W.S.p f)^10 := (W.facts f).2.1
lemma precision (f : ℕ) : (E (W.S.k f))^4 ≤ W.fam.K f := (W.sizing _).2.1
lemma split_precision (f : ℕ) : E (W.S.k f)*W.h (W.S.k f) ≤ W.fam.K f := (W.sizing _).2.2.1
lemma entropy_precision (f : ℕ) : E (W.S.k f)*W.fam.K f ≤ (W.h (W.S.k f))^2 := (W.sizing _).2.2.2
lemma guard_precision (f : ℕ) : r (W.S.k f) ≤ W.fam.R f := by
  change r (W.S.k f) ≤ r (W.S.k f) * 2 ^ _
  exact Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)

end Design
end Erdos66.Assembly
