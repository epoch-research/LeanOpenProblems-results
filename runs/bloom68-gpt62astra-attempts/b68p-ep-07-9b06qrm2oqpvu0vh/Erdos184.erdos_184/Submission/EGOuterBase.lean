import Submission.EGThin
import Submission.EGPort

/-! # Edge accounting at one degree scale

A batch acts on base edges `F` inside `S` and available spokes `J` between `S` and
`B`. Each used spoke at its base endpoint must be paid for by a used base incidence.
This constraint allows consecutive batches to share one reserve of spokes.
-/
namespace EG.Outer
open EG.Thin Finset
variable {V : Type*} [DecidableEq V]

def Clean (S B : Finset V) (F J : Edges V) (K m a c : ℕ) : Prop :=
  ∃ R ⊆ F, ∃ L ⊆ J, ∃ T ⊆ S,
    K*T.card ≤ m*B.card ∧ (inside R (S\T)).card ≤ c ∧
    Pack ((F\R) ∪ (J\L)) a ∧
    ∀ v ∈ S, (nbr (J\L) B v).card ≤ (nbr (F\R) S v).card

abbrev NearStatement (V : Type*) [DecidableEq V] := ∀ (S B C : Finset V) (F J : Edges V) (D K : ℕ),
  Disjoint S B → C ⊆ S → On F C → Across J S B → 2^50 ≤ D → 1 ≤ K →
  4096*K^2 ≤ D → K ≤ D.sqrt →
  (∀ v ∈ C, (nbr F C v).card ≤ D^4) →
  (∀ v ∈ C, D + (nbr F S v).card ≤ (nbr J B v).card) →
  Clean S B F J K 2 (100016*C.card) 0

abbrev FarStatement (V : Type*) [DecidableEq V] := ∀ (S B X Y : Finset V) (F J : Edges V) (D K : ℕ),
  Disjoint S B → X ⊆ S → Y ⊆ S → Disjoint X Y → On F S → Across F X Y → Across J S B →
  2^50 ≤ D → 1 ≤ K → 4096*K^2 ≤ D → K ≤ D.sqrt →
  F.card ≤ X.card*D^2 →
  (∀ v ∈ Y, D^4 + (nbr F S v).card ≤ (nbr J B v).card) →
  Clean S B F J K 3 (32*X.card) X.card

/-- Enough to absorb the one-sided cost in the recursion on orders. -/
abbrev ShoreStatement (V : Type*) [DecidableEq V] := ∀ (S B : Finset V) (H J : Edges V),
  Disjoint S B → On H S → Across J S B →
  (∀ v ∈ S, 2*(nbr H S v).card ≤ (nbr J B v).card) →
  ∃ T ⊆ S, 8*T.card ≤ B.card ∧ ∃ C ⊆ H, On C T ∧
    Pack ((H∪J)\C) ((2^51)*S.card + 2*B.card)

end EG.Outer
