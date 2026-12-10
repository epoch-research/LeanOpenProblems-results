import Submission.LinearRemoval

/-! Interface between the geometric pole extraction and the finite block argument.
A point is a two-path entry, not its radial; different center labels may carry
exactly the same block. Ordered maps on seven entries use `Shadow713.rows`.
-/

namespace Shadow713
open Finset
open scoped Classical
noncomputable section

structure Trace (P B : Type*) where
  inc : P → B → Prop
  bad : P → P → Prop

namespace Trace
variable {P B : Type*} [Fintype P] [Fintype B] (T : Trace P B)

def block (b : B) : Finset P := univ.filter fun p ↦ T.inc p b

def pool (s : Finset P) : Finset B := univ.filter fun b ↦ s ⊆ T.block b

def mult (s : Finset P) : ℕ := (T.pool s).card

abbrev H : ℕ := 1000

def blue : Finset (Finset P) := univ.filter fun s ↦ s.card = 3 ∧ 0 < T.mult s ∧ T.mult s < H

def badPairs : Finset (P × P) := univ.filter fun (x,y) ↦ x ≠ y ∧ T.bad x y

def admissible (p : Fin 7 → P) : Prop :=
  Function.Injective p ∧ ∀ i j, i ≠ j → ¬T.bad (p i) (p j)

/-- A finite version of being a typical pole at a near-Moore order. The two
input rules are different: thick open configurations force a closing trace;
all-thin open configurations are scarce in independent point sampling. -/
structure AtScale (k δ : ℝ) : Prop where
  points_lo : (1-δ)*k^2 ≤ Fintype.card P
  points_hi : (Fintype.card P : ℝ) ≤ (1+δ)*k^2
  labels_hi : (Fintype.card B : ℝ) ≤ (1+δ)*k^3
  block_cap : ∀ b, ((T.block b).card : ℝ) ≤ (1+δ)*k
  pair_cap : ∀ x y : P, x ≠ y → (T.mult {x,y} : ℝ) ≤ (1+δ)*k
  mass_lo : (1-δ)*k^4 ≤ ∑ b, ((T.block b).card : ℝ)
  bad_count : (T.badPairs.card : ℝ) ≤ δ*k^4
  closure : ∀ p : Fin 7 → P, T.admissible p →
    (∀ i : Fin 6, H ≤ T.mult (LinearRemoval.tripleSet (p ∘ LinearRemoval.sideRows i))) →
    (1-δ)*k ≤ (T.mult {p 4,p 5,p 6} : ℝ)
  blue_count : ((LinearRemoval.blueCopies LinearRemoval.sideRows T.blue).card : ℝ) ≤ δ*k^14

/-- On-block ordered triples for which pair resampling need not reproduce the
third point. The natural total occurrence count here is asymptotic to k^6. -/
def thinAt (k η : ℝ) (b : B) : Finset (Fin 3 → P) :=
  univ.filter fun t ↦ Function.Injective t ∧ (∀ i, t i ∈ T.block b) ∧
    (T.mult (LinearRemoval.tripleSet t) : ℝ) < (1-η)*k

def Repeated (k η : ℝ) : Prop :=
  (∑ b, ((T.thinAt k η b).card : ℝ)) ≤ η*k^6

end Trace
end
end Shadow713
