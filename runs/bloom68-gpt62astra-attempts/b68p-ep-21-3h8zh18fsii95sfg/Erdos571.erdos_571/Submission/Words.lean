import Submission.Core
/-! Finite words used for counting oriented paths. Word lengths count edges. -/
namespace TurEx
open SimpleGraph
abbrev Word (W : Type) (k : ℕ) := Fin (k+1) → W

def Word.ok {W : Type} {k : ℕ} (p : Word W k) (G : SimpleGraph W) : Prop :=
  Function.Injective p ∧ ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)

def seg {W : Type} {k : ℕ} (p : Word W k) (i j : ℕ) (h : i+j ≤ k) : Word W j :=
  fun t ↦ p ⟨i+t.val, by have := t.isLt; omega⟩

def ends {W : Type} {k : ℕ} (p : Word W k) : W × W := (p 0, p (Fin.last k))

def Degrees {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (d K : ℕ) : Prop :=
  ∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d

/-- Each of the short path segments has bounded multiplicity for fixed endpoints. -/
noncomputable def BoundedSeg {W : Type} [Fintype W] {k : ℕ} (A : Finset (Word W k))
    (j B : ℕ) : Prop := open Classical in
  ∀ i (h : i+j ≤ k) (xy : W × W), ((A.image fun p ↦ seg p i j h).filter (fun q ↦ ends q = xy)).card ≤ B

/-- Every pair in `rel` can be joined by a simple path of the specified length, even after deleting Z. -/
def Protected {W : Type} (G : SimpleGraph W) (k m : ℕ) (x y : W) : Prop :=
  ∀ Z : Finset W, Z.card ≤ m → x ∉ Z → y ∉ Z →
    ∃ p : Word W k, p.ok G ∧ ends p = (x,y) ∧ ∀ i, p i ∉ Z

end TurEx

namespace TurEx
open SimpleGraph
open scoped Classical in
abbrev Heavy : Prop := ∀ (P : Pat) (h K j B L : ℕ), 0 < K → 2 ≤ j → j ≤ h+1 → 0 < B → 0 < L →
 ∃ M D : ℕ, 0 < M ∧ ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ),
 D ≤ d → Degrees G d K → ∀ A : Finset (Word W j),
 (∀ p ∈ A, p.ok G) → (∀ s, 0 < s → s < j → BoundedSeg A s B) →
 (∀ p ∈ A, M ≤ (A.filter (fun q ↦ ends q = ends p)).card) →
 Fintype.card W * d^j ≤ L*A.card → Nonempty (Routing P h G)
end TurEx
