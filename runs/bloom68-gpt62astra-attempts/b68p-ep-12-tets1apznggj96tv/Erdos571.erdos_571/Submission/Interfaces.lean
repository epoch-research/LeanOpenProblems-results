import Submission.Routes
/-! Interfaces for the counting arguments. -/
namespace E571
open Route
variable {W : Type} [Fintype W] {j : ℕ}

noncomputable def between (A : Finset (Route W j)) (u v : W) : Finset (Route W j) :=
  open Classical in A.filter (fun r => r.start = u ∧ r.finish = v)

open scoped Classical in
def SparseProper (A : Finset (Route W j)) (L : ℕ) : Prop :=
  ∀ (a i : ℕ) (hai : a+i ≤ j), 0 < i → i < j → ∀ u v : W,
    (between (A.image (fun r => r.seg a i hai)) u v).card ≤ L

noncomputable def heavy (A : Finset (Route W j)) (T : ℕ) : Finset (Route W j) :=
  open Classical in A.filter (fun r => T < (between A r.start r.finish).card)

def HeavyBound (H : Shape) (k j Q L : ℕ) : Prop := ∃ T D₀ : ℕ,
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (D : ℕ),
    D₀ ≤ D → (∀ v, G.degree v ≤ D) → ¬ Nonempty (Layout H k G) →
    ∀ A : Finset (Route W j), A ⊆ paths G j → SparseProper A L →
      (heavy A T).card * Q ≤ Fintype.card W * D ^ j

/-- Upper bound restricted to graphs of maximum degree at most K times their minimum degree. -/
def RegularForces (H : Shape) (k : ℕ) (y : ℝ) : Prop := ∀ K : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (D : ℕ),
    (∀ v, G.degree v ≤ D) → (∀ v, D ≤ K * G.degree v) →
    C * (Fintype.card W : ℝ) ^ y < D → Nonempty (Layout H k G)

/-- A supply of internally disjoint simple paths. -/
def Jump {W : Type} [Fintype W] (G : SimpleGraph W) (j M : ℕ) (u v : W) : Prop :=
  ∃ J : Finset (Route W j), J ⊆ between (paths G j) u v ∧ M ≤ J.card ∧
    ∀ r ∈ J, ∀ s ∈ J, r ≠ s → ∀ i b : Fin (j+1), 0 < i.val → i.val < j →
      0 < b.val → b.val < j → r i ≠ s b

open scoped Classical in
def Cluster {W : Type} [Fintype W] (G : SimpleGraph W) (j s M B D : ℕ) : Prop :=
  ∃ (A S : Finset W) (u v : W), Disjoint A S ∧ u ∉ A ∧ v ∉ A ∧ s ≤ A.card ∧
    (∀ a ∈ A, G.Adj u a) ∧ s ≤ (S.filter (G.Adj v)).card ∧ D^(j-1) ≤ B*S.card ∧
    ∀ a ∈ A, ∀ b ∈ S, Jump G j M a b

open scoped Classical in
def Clean (H : Shape) (k K : ℕ) : Prop := ∃ U L D₀ : ℕ,
  ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (D : ℕ),
    D₀ ≤ D → (∀ v, G.degree v ≤ D) → (∀ v, D ≤ K * G.degree v) →
    ¬ Nonempty (Layout H k G) → ∃ A : Finset (Route W (k+3)), A ⊆ paths G (k+3) ∧
      Fintype.card W * D^(k+3) ≤ U * A.card ∧
      ∀ (a i : ℕ) (hai : a+i ≤ k+3), 0 < i → i ≤ k+1 → ∀ u v : W,
        (between (A.image (fun r => r.seg a i hai)) u v).card ≤ L

end E571
