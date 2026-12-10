import Submission.Stretch
namespace T571
open Finset SimpleGraph
open scoped Classical
abbrev Seq (X : Type) (l : ℕ) := Fin (l+1) → X

def IsPath {X : Type} (G : SimpleGraph X) {l : ℕ} (p : Seq X l) : Prop :=
  Function.Injective p ∧ ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)

noncomputable def Fiber {X : Type} {l : ℕ} (P : Finset (Seq X l)) (x y : X) :=
  P.filter (fun p ↦ p 0 = x ∧ p (Fin.last l) = y)

def Caps {X : Type} {l : ℕ} (P : Finset (Seq X l)) (F : ℕ) : Prop :=
  ∀ x y z : X, ∀ i : Fin (l+1), i.val ≠ 0 → i.val < l →
    (((Fiber P x y).filter (fun p ↦ p i = z)).card ≤ F)

/-- The heavy-path lemma without any reference to recursively defined admissibility. -/
def Heavy (D : Diagram) (m : ℕ) : Prop :=
  ∀ j K F A : ℕ, 2 ≤ j → j ≤ m+1 → 0 < A → ∃ B d₀ : ℕ,
    ∀ (X : Type) [Fintype X] [Nonempty X] (G : SimpleGraph X) (c : X → Bool) (d : ℕ),
      Proper G c → Almost G d K → d₀ ≤ d → ¬ (stretch D m).Fits G c →
      ∀ P : Finset (Seq X j), (∀ p ∈ P, IsPath G p) → Caps P F →
        (∀ p ∈ P, B < (Fiber P (p 0) (p (Fin.last j))).card) →
        A * P.card ≤ Fintype.card X * d^j

/-- A large packet of globally clean paths between two neighborhoods. The color order of
poles is uniform (up to flip). The two pole positions and every interior position use disjoint
pools, so only equality of interior images across chosen paths needs to be avoided. -/
def Lists (D : Diagram) (m : ℕ) : Prop :=
  ∀ K : ℕ, ∃ C d₀ : ℕ, 0 < C ∧ ∀ (X : Type) [Fintype X] [Nonempty X]
    (G : SimpleGraph X) (c : X → Bool) (d : ℕ),
    Proper G c → Almost G d K → d₀ ≤ d → ¬ (stretch D m).Fits G c →
    ∃ (u v : X) (P : Finset (Seq X (m+3))), u ≠ v ∧
      (∀ p ∈ P, IsPath G p ∧ p 0 = u ∧ p (Fin.last (m+3)) = v) ∧
      d^(m+3) ≤ C * Fintype.card X * P.card ∧
      (∀ p ∈ P, ∀ q ∈ P, ∀ i j, p i = q j → i = j) ∧
      (∀ (x y : X), (P.filter (fun p ↦ p 1 = x ∧ p ⟨m+2,by omega⟩ = y)).card ≤ C) ∧
      (∀ (i : Fin m) (z : X), (P.filter (fun p ↦ p ⟨i.val+2, by omega⟩ = z)).card ≤ C)
end T571
