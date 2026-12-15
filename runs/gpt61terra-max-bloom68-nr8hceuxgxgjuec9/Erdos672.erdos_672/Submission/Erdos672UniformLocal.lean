import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Components of a uniform local-row argument

This file does **not** prove the full local-rigidity claim or Erdős 672.
`labels_rigid` checks the abstract well-founded prime-label induction, with
its local-character and reciprocity inputs explicitly supplied as hypotheses.
Separate lemmas check the finite-field square ratio, mod-8 spacing, and the
mod-9 obstruction used at an interior anchor.  The translation from p-adic
equations to these inputs is proved in `Erdos672UniformLocal.md`, not in Lean.
No declaration in `Spec.lean` is used.
-/

namespace Erdos672UniformLocal

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Two coefficient classes `1` and `2` at indices three apart force the
starting term and the step to be divisible by 3.  Multiplication by 3
vanishes in `ZMod 9` exactly for the classes divisible by 3. -/
theorem mod9_obstruction (N D X Y : ZMod 9)
    (h₁ : N = X^2) (h₂ : N + 3*D = 2*Y^2) :
    (3 : ZMod 9)*N = 0 ∧ (3 : ZMod 9)*D = 0 := by
  have h : ∀ d x y : ZMod 9,
      x^2 + 3*d = 2*y^2 → (3 : ZMod 9)*x^2 = 0 ∧ (3 : ZMod 9)*d = 0 := by
    decide
  subst N
  exact h D X Y h₂

/-- The finite-field square-ratio step used at an active odd prime. -/
theorem field_square_ratio {F : Type*} [Field F] {x y r : F} (hx : x ≠ 0)
    (h : y^2 = r*x^2) : IsSquare r := by
  refine ⟨y/x, ?_⟩
  calc
    r = y^2/x^2 := (eq_div_iff (pow_ne_zero _ hx)).mpr h.symm
    _ = (y/x)*(y/x) := by field_simp

/-- The mod-8 spacing step used when the 2-row is active: two unit squares
at index difference `P-1`, with unit step `D`, force `P = 1 mod 8`. -/
theorem mod8_active_spacing (P D X Y : ZMod 8)
    (hD : IsUnit D) (hX : IsUnit X) (hY : IsUnit Y)
    (h : Y^2-X^2 = (P-1)*D) : P=1 := by
  have hsquare : ∀ x : ZMod 8, IsUnit x → x^2=1 := by decide
  have hcancel : ∀ p d : ZMod 8, IsUnit d → (p-1)*d=0 → p=1 := by decide
  rw [hsquare Y hY, hsquare X hX] at h
  exact hcancel P D hD (by simpa using h.symm)

/-- The label-induction core of the uniform common-anchor argument.

Intended interpretation: `Bad p r` says `(r/p) = -1` and `active p` says
that the `p`-row is the nonzero distance row.  The assumptions respectively
state existence of a smaller nonresidue prime, the local odd-prime test,
the local 2-adic test, the supplementary law for 2, and quadratic
reciprocity.  All are kept as hypotheses here. -/
theorem labels_rigid
    (L : ℕ) (active : ℕ → Prop) (Bad : ℕ → ℕ → Prop)
    (smaller : ∀ p, Nat.Prime p → p ≠ 2 →
       ∃ r, Nat.Prime r ∧ r < p ∧ Bad p r)
    (hlocal : ∀ p r, Nat.Prime p → p ≠ 2 → p ≤ L →
       Nat.Prime r → r ≤ L → active p → ¬ active r → ¬ Bad p r)
    (local_two : active 2 → ∀ p, Nat.Prime p → p ≤ L → ¬ active p → p % 8 = 1)
    (two_residue : ∀ p, Nat.Prime p → p % 8 = 1 → ¬ Bad p 2)
    (reciprocity : ∀ p r, Nat.Prime p → p % 8 = 1 → Nat.Prime r → r ≠ 2 →
       Bad p r → Bad r p) :
    (∀ p, Nat.Prime p → p ≤ L → ¬ active p) ∨
      (∀ p, Nat.Prime p → p ≤ L → active p) := by
  classical
  by_cases h2 : active 2
  · right
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hpL
      by_cases hp2 : p = 2
      · subst p
        exact h2
      · by_contra hn
        have hp8 := local_two h2 p hp hpL hn
        obtain ⟨r, hr, hrp, hbad⟩ := smaller p hp hp2
        have hrL : r ≤ L := by omega
        have hr2 : r ≠ 2 := by
          intro he
          subst r
          exact (two_residue p hp hp8) hbad
        have hra : active r := ih r hrp hr hrL
        have hb : Bad r p := reciprocity p r hp hp8 hr hr2 hbad
        exact (hlocal r p hr hr2 hrL hp hpL hra hn) hb
  · left
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hpL hpa
      by_cases hp2 : p = 2
      · subst p
        exact h2 hpa
      · obtain ⟨r, hr, hrp, hbad⟩ := smaller p hp hp2
        have hrL : r ≤ L := by omega
        have hrnot : ¬ active r := ih r hrp hr hrL
        exact (hlocal p r hp hp2 hpL hr hrL hpa hrnot) hbad

#print axioms mod9_obstruction
#print axioms field_square_ratio
#print axioms mod8_active_spacing
#print axioms labels_rigid

end Erdos672UniformLocal
