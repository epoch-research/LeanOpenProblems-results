import Submission.UpperThetaAssembly
import Mathlib

/-! Graph-independent input and output data for the two-pin path dichotomy. -/

open Finset SimpleGraph Erdos571.UpperPathCount Erdos571.UpperThetaAssembly

namespace Erdos571.TwoPin

variable {V : Type*} [Fintype V]

/-- All length-`j` segments, taken over all slots and all supplied paths. -/
noncomputable def segments {m : ℕ} (P : Finset (Fin (m+1) → V)) (j : ℕ) : Finset (Fin (j+1) → V) := by
  classical exact univ.filter fun q => ∃ p ∈ P, ∃ s : ℕ, ∃ h : s+j ≤ m, slice p s h = q

@[simp] lemma mem_segments {m j : ℕ} {P : Finset (Fin (m+1) → V)} {q : Fin (j+1) → V} :
    q ∈ segments P j ↔ ∃ p ∈ P, ∃ s : ℕ, ∃ h : s+j ≤ m, slice p s h = q := by
  classical simp [segments]

/-- Ordered endpoint fiber of a family of paths. -/
noncomputable def ends {j : ℕ} (A : Finset (Fin (j+1) → V)) (x y : V) : Finset (Fin (j+1) → V) := by
  classical exact A.filter fun q => q 0 = x ∧ q (Fin.last j) = y

@[simp] lemma mem_ends {j : ℕ} {A : Finset (Fin (j+1) → V)} {x y : V} {q : Fin (j+1) → V} :
    q ∈ ends A x y ↔ q ∈ A ∧ q 0 = x ∧ q (Fin.last j) = y := by
  classical simp [ends]

def SegBound {m : ℕ} (P : Finset (Fin (m+1) → V)) (j L : ℕ) : Prop :=
  ∀ x y, (ends (segments P j) x y).card ≤ L

/-- A positive fraction of all augmented paths, with bounded endpoint fibers at each
length up to `k`. `d` is the degree scale, `C` the reciprocal density. -/
def Light (G : SimpleGraph V) (k d C L : ℕ) : Prop :=
  ∃ P ⊆ pathSet G (k+2), Fintype.card V * d^(k+2) ≤ C * P.card ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ k → SegBound P j L

open scoped Classical in
/-- Quantified CJL data at a pivot vertex `v`: `C` absorbs all reciprocal density
constants. For every x in the first neighborhood there are many rich y-labels. -/
def Rich (G : SimpleGraph V) (j d C M : ℕ) : Prop :=
  ∃ (v : V) (X Y : Finset V), (∀ x ∈ X, G.Adj v x) ∧
    d ≤ C * X.card ∧ d^(j-1) ≤ C * Y.card ∧
    ∀ x ∈ X, Y.card ≤ C * (Y.filter (fun y => Ample G j M x y)).card

end Erdos571.TwoPin
