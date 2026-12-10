import Submission.SeqCount

/-! Interfaces for the anchored path transfer. -/
namespace Erdos571.Anchor
open scoped Classical
open Finset SeqCount

/-- The admissible path repetitions at any one internal position, with both ends fixed. -/
def Load {V : Type*} [Fintype V] {j : ℕ} (A : Finset (Seq V j)) (f : ℕ) :=
  ∀ (x y z : V) (i : Fin (j+1)), 0 < i.val → i.val < j →
  (A.filter (fun p => p.first = x ∧ p.last = y ∧ p i = z)).card ≤ f

/-- Paths which have more than `c` representatives with the same endpoints. -/
noncomputable def overflow {V : Type*} [Fintype V] {j : ℕ} (A : Finset (Seq V j)) (c : ℕ) : Finset (Seq V j) :=
  A.filter (fun p => c < (A.filter (fun q => q.first = p.first ∧ q.last = p.last)).card)

/-- Each `j`-path family with bounded internal load admits a light truncation, unless the target system embeds. -/
def HeavyBP (L s t K j : ℕ) :=
  ∀ (Q f : ℕ), ∃ c : ℕ, 0 < c ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), c ≤ d →
    (∀ x, d ≤ G.degree x ∧ G.degree x ≤ K*d) →
    ∀ (A : Finset (Seq V j)), A ⊆ paths G j → Load A f →
    Nonempty (System G L s t) ∨ Q * (overflow A c).card ≤ Fintype.card V * d^j

/-- Good families returned by the heavy-path lemma, at fixed anchors `w,v`. -/
structure GoodFamily {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L d C : ℕ)
    (w v : V) (P : Finset (Seq V (L+2))) : Prop where
  large : d^(L+2) ≤ C * Fintype.card V * P.card
  simple : P ⊆ paths G (L+2)
  anchors : ∀ p ∈ P, p.first = w ∧ p.last = v
  helperBound : ∀ (i : Fin (L+3)) (z : V), 2 ≤ i.val → i.val ≤ L →
    (P.filter (fun p => p i = z)).card ≤ C
  pairBound : ∀ x y : V,
    (P.filter (fun p => p ⟨1,by omega⟩ = x ∧ p ⟨L+1,by omega⟩ = y)).card ≤ C

def GoodBridge (L s t K : ℕ) := ∃ C : ℕ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), C ≤ d →
    (∀ x, d ≤ G.degree x ∧ G.degree x ≤ K*d) → Nonempty V →
    Nonempty (System G L s t) ∨ ∃ (w v : V) (P : Finset (Seq V (L+2))),
    w ≠ v ∧ GoodFamily G L d C w v P

end Erdos571.Anchor
