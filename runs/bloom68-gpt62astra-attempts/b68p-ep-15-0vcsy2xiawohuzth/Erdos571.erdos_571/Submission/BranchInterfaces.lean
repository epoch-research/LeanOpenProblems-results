import Submission.BranchModel

noncomputable section
namespace Erdos571.Branch
open scoped Classical
open Finset SimpleGraph

/-- Elementary cardinal bounds for ordered simple paths. -/
structure Counts : Prop where
  start : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) {D : ℕ}, Bounded G D →
    ∀ j x, ((paths G j).filter (fun w => w 0 = x)).card ≤ D^j
  hit : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) {D : ℕ}, Bounded G D →
    ∀ j x z (i : Fin (j+1)), i.val ≠ 0 →
      ((paths G j).filter (fun w => w 0 = x ∧ w i = z)).card ≤ D^(j-1)
  extend : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) {D : ℕ}, Bounded G D →
    ∀ t s j (hs : s+j ≤ t) (w : Word V j),
      ((paths G t).filter (fun v => subWord v s j hs = w)).card ≤ D^(t-j)
  lower : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) {d : ℕ}, (∀ x, d ≤ degree G x) →
    ∀ t, Fintype.card V * (d-t)^t ≤ (paths G t).card

/-- Many paths from one seed ending in `U` give terminal fans. -/
def FanLaw : Prop := ∀ j h n b : ℕ, h < j → ∃ C : ℕ,
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (D : ℕ), 0 < D → Bounded G D →
    ∀ (p : V) (U Z : Finset V), p ∉ Z → Z.card ≤ b →
      C*D^(j-1) < ((paths G j).filter fun w => w 0 = p ∧ w (Fin.last j) ∈ U).card →
        HasFan G n h U (if h+1 < j then insert p Z else Z)

/-- Many paths with rich ends, and bounded multiplicity at their pinned second
vertex, force a reservoir. `c` and `N` do not depend on the richness `M`. -/
def ReservoirLaw : Prop := ∀ (j s B T : ℕ) (_hj : 2 ≤ j), 0 < T → ∃ c N : ℕ, 0<c ∧
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (D M : ℕ) (hD : N < D), Bounded G D →
    ∀ A : Finset (Word V j), 0 < Fintype.card V → Fintype.card V * D^j ≤ T*A.card →
      (∀ w ∈ A, IsPath G w ∧ Rich G j M (w 0) (w (Fin.last j))) →
      (∀ (v x y : V), (A.filter fun w => w ⟨1,by omega⟩ = v ∧ w 0 = x ∧ w (Fin.last j) = y).card ≤ B) →
        Reservoir G j s M c D

def HeavyFor {P Q E : Type} (l : E → P) (r : E → Q) (h : ℕ) : Prop :=
  ∃ s : ℕ, ∀ j c : ℕ, 2 ≤ j → j ≤ h+1 → 0<c → ∃ M N : ℕ,
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (D : ℕ), N<D → Bounded G D →
      Reservoir G j s M c D → Anchored G l r h

/-- Link extraction and lift, uniform in the ordinary bipartite pattern. -/
def LinkLaw : Prop := ∀ h B : ℕ, ∃ C : ℕ,
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (D : ℕ), 0 < D → Bounded G D → Links G h B D →
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (A : Finset (X × Y)),
      Fintype.card X ≤ D ∧ Fintype.card Y ≤ D ∧ D^(h+3) ≤ C * Fintype.card V * A.card ∧
      ∀ {P Q E : Type} [Fintype P] [Fintype Q] [Fintype E] (l : E → P) (r : E → Q),
        Function.Injective (fun e => (l e,r e)) → Meets l r (fun x y => (x,y) ∈ A) → Anchored G l r h

/-- Generic degree regularization without any target graph. -/
def RegLaw : Prop := ∀ y : ℝ, 0<y → y<1 → ∃ K : ℕ, 0<K ∧ ∀ A : ℕ, ∃ C : ℕ,
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (C:ℝ)*(Fintype.card V : ℝ)^(1+y) < G.edgeFinset.card →
    ∃ (W : Type) (_ : Fintype W) (J : SimpleGraph W) (D : ℕ), J ⊑ G ∧ Near J K D ∧
      (A:ℝ)*(Fintype.card W : ℝ)^y < D ∧ A<D ∧ 0<Fintype.card W

/-- Conditional interface of the transfer, for building the recursive templates. -/
def TransferLaw : Prop := ∀ {P Q E : Type} [Fintype P] [Fintype Q] [Fintype E]
  (l : E → P) (r : E → Q), Function.Injective (fun e => (l e,r e)) →
  ∀ (x : ℝ) (h : ℕ), 0 ≤ x → x<1 → BiUpper l r (1+x) → ∃ C : ℕ,
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (C:ℝ)*(Fintype.card V : ℝ)^(1+1/((h:ℝ)+2-x)) < G.edgeFinset.card → Anchored G l r h

end Erdos571.Branch
