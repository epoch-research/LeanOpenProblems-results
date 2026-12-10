import Submission.Algebra
import Submission.BndEval

/-!
# Equal-distance row templates

An address is `(rotation, small site, carrier, factor)`. Each template describes
four *addresses*, so matching it to vertex indices will be an integer check.
The common squared radius, on the other hand, follows from the local identities.
-/

namespace E97Cert.Rows
open Complex (normSq)

abbrev Label := ℕ × ℕ × ℕ
abbrev Address := ℕ × Label

noncomputable def point (p : Address) : ℂ := site p.1 p.2.1 p.2.2.1 p.2.2.2

def four {α : Type*} (a b c d : α) (j : Fin 4) : α :=
  match j.val with | 0 => a | 1 => b | 2 => c | _ => d

private theorem all_four {α : Type*} {P : α → Prop} {a b c d : α}
    (h₀ : P a) (h₁ : P b) (h₂ : P c) (h₃ : P d) : ∀ i, P (four a b c d i) := by
  intro i
  fin_cases i <;> assumption

inductive Template where
  | hub (k : ℕ)
  | nonpin (k a : ℕ)
  | center (j k a : ℕ)
  | leaf (j k a : ℕ)

namespace Template

def source : Template → Label
  | .hub k => (k, 0, 0)
  | .nonpin k a => (k, k, a)
  | .center j k a | .leaf j k a => (j, k, a)

def targets : Template → Fin 4 → Address
  | .hub k => four (1,k,k,2) (2,k,k,5) (2,k,k,1) (1,k,k,4)
  | .nonpin k a =>
    let ref := if a = 2 then 6 else if a = 4 then 7 else if a = 5 then 3 else 8
    four (1,k,k,a) (2,k,k,a) (if a = 2 then 1 else 2,k,0,0) (if a = 2 then 2 else 1,k,k,ref)
  | .center j k a =>
    let ch := 2 + 3*j
    four (1,1-j,k,a) (1,ch,k,a) (1,ch+1,k,a) (2,ch+2,k,a)
  | .leaf j k a => four (1,j,k,a) (2,j,k,a) (1,j,0,0) (1,(j-2)/3,k,a)

def Valid : Template → Prop
  | .hub _ => True
  | .nonpin _ a => a = 2 ∨ a = 4 ∨ a = 5 ∨ a = 6
  | .center j _ _ => j < 2
  | .leaf j _ a => 2 ≤ j ∧ j < 8 ∧ (a = 1 ∨ a = 3 ∨ a = 7 ∨ a = 8)

instance (s : Template) : Decidable s.Valid := by cases s <;> unfold Valid <;> infer_instance

/-- Scale a carrier identity by the small site common to its two endpoints. -/
private theorem carrierHit {j k a o l b : ℕ} {r : ℝ}
    (h : normSq (factor k a - rot o * factor l b) = r) :
    normSq (point (0,j,k,a) - point (o,j,l,b)) = normSq (rpt j) * r := by
  change normSq (1 * (rpt j * factor k a) - rot o * (rpt j * factor l b)) = _
  rw [one_mul, mul_left_comm (rot o) (rpt j), normSq_scaled_sub, h]

/-- Scale a small-block identity by the carrier factor common to its two endpoints. -/
private theorem blockHit {j j' k a o : ℕ} {r : ℝ}
    (h : normSq (rpt j - rot o * rpt j') = r) :
    normSq (point (0,j,k,a) - point (o,j',k,a)) = normSq (factor k a) * r := by
  change normSq (1 * (rpt j * factor k a) - rot o * (rpt j' * factor k a)) = _
  rw [one_mul, mul_comm (rpt j) (factor k a), mul_comm (rpt j') (factor k a),
    mul_left_comm (rot o) (factor k a), normSq_scaled_sub, h]

/-- All four targets of a valid template have one common squared distance. -/
theorem commonRadius (s : Template) (hs : s.Valid) :
    ∃ r : ℝ, ∀ i, normSq (point (0,s.source) - point (s.targets i)) = r := by
  cases s with
  | hub k =>
    obtain ⟨h₀,h₁,h₂,h₃⟩ := kHub_row k
    refine ⟨normSq (rpt k) * (3/(1+(tt k)^2)), ?_⟩
    apply all_four (P := fun q => normSq (point (0,k,0,0) - point q) = _)
    exacts [carrierHit h₀, carrierHit h₁, carrierHit h₂, carrierHit h₃]
  | nonpin k a =>
    obtain ⟨h₂,h₃⟩ := kNonpin_row k a hs
    refine ⟨normSq (rpt k) * (3*normSq (factor k a)), ?_⟩
    apply all_four (P := fun q => normSq (point (0,k,k,a) - point q) = _)
    · exact carrierHit (own_w _)
    · exact carrierHit (own_wc _)
    · apply carrierHit
      rw [apply_ite rot, show factor 0 0 = 1 from rfl, mul_one]
      exact h₂
    · apply carrierHit
      rw [apply_ite rot]
      exact h₃
  | center j k a =>
    obtain ⟨h₀,h₁,h₂,h₃⟩ := rCenter_row j hs (ddBounds j hs) (ctr_ne j hs)
    refine ⟨normSq (factor k a) * (normSq (rpt j) * dd j), ?_⟩
    apply all_four (P := fun q => normSq (point (0,j,k,a) - point q) = _)
    exacts [blockHit h₀, blockHit h₁, blockHit h₂, blockHit h₃]
  | leaf j k a =>
    obtain ⟨hj,hJ,ha⟩ := hs
    refine ⟨normSq (rpt j) * (3*normSq (factor k a)), ?_⟩
    apply all_four (P := fun q => normSq (point (0,j,k,a) - point q) = _)
    · exact carrierHit (own_w _)
    · exact carrierHit (own_wc _)
    · apply carrierHit
      rw [show factor 0 0 = 1 from rfl, mul_one]
      exact kPin_hit k a ha
    · exact (blockHit (o := 1) (k := k) (a := a) (rLeaf_row j hj hJ)).trans (by ac_rfl)

end Template
end E97Cert.Rows
