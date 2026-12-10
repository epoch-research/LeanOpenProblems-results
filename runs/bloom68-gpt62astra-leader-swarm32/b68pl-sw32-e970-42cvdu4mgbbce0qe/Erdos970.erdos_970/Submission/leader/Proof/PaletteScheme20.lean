import Submission.Proof.NaturalPalette16
import Submission.Proof.Scheme20

/-! Turn per-edge funding under the actual product mask law into the single
finite common bank needed by the funded-run theorem. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Scheme20
open Finset Brun18.DelMeso Brun18.DelMeso.Keys

/-- Diagnostics and word bank can be fixed before any successful masks are selected. -/
def stock (P : Finset ℕ) (words : Finset (List ℕ)) (tiny : Test)
    (sparse : Finset ℕ → List ℕ → Test) (masks : Finset (Finset ℕ)) : Bank where
  masks := masks
  words := words
  legal S _ := S ⊆ P
  plain := tiny
  profile := sparse

/-- A funded row is either genuinely detected by the plain test or has a word
with a positive paid mask-event on its physical (not synthetic) table. -/
def Funded (P : Finset ℕ) (rate : ℕ → ℝ) (words : Finset (List ℕ)) (tiny : Test)
    (sparse : Finset ℕ → List ℕ → Test) (x : Run) (w D : ℕ) (y : ℕ × ℕ) : Prop :=
  Bank.Fires x tiny (primorial w) y ∨ ∃ r ∈ words, (w:ℝ)^(-(D:ℝ)) ≤ CostMask.pr P rate
    (fun S ↦ S ⊆ P ∧ (span w S : ℝ) ≤ Real.exp (4*(w:ℝ)) ∧
      Bank.Fires x (sparse S r) (span w S) y)

/-- Select masks once. Every original edge of `x.B` is retained. The bound on
mask count is decided by the funding exponent D and entropy exponent J alone. -/
theorem stockpile (P : Finset ℕ) (rate : ℕ → ℝ) (words : Finset (List ℕ)) (tiny : Test)
    (sparse : Finset ℕ → List ℕ → Test) (x : Run) (w D J : ℕ) (hw : 1 ≤ w)
    (hX : (x.B.card:ℝ) < Real.exp ((w:ℝ)^J)) (hP : ∀p∈P, 0<p)
    (h₀ : ∀p∈P,0≤rate p) (h₁ : ∀p∈P,rate p≤1)
    (fund : ∀ y∈x.B, Funded P rate words tiny sparse x w D y) :
    ∃ masks : Finset (Finset ℕ), masks.card ≤ w^(D+J) ∧
      ∀ y∈x.B, (stock P words tiny sparse masks).Witness x w y := by
  obtain ⟨masks,hm,hpaid,hcover⟩ := NaturalPalette16.all_rows x.B P rate
    (Bank.Fires x tiny (primorial w)) words (fun S ↦ (span w S:ℝ) ≤ Real.exp (4*w))
    (fun y r S ↦ Bank.Fires x (sparse S r) (span w S) y) w D J hw hX h₀ h₁ fund
  refine ⟨masks,hm,?_⟩
  intro y hy
  obtain ht | ⟨S,hS,r,hr,ht⟩ := hcover y hy
  · exact Or.inl ht
  · obtain ⟨hs,hp⟩ := hpaid S hS
    exact Or.inr ⟨S,hS,r,hr,hs,paid_of_price _ _ (fun p hm ↦ hP p (hs hm)) hp,ht⟩

end Erdos970.Scheme20
