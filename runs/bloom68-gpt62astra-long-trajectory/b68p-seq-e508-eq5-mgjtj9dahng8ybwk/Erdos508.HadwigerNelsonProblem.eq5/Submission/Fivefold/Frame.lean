import Submission.Fivefold.Rules
import Mathlib.Data.Fintype.Perm

/-! # A change of names only

Look at slots 0 through 3 of the first rim, *without* choosing the turn.
They are pairs, adjacent pairs are disjoint, and at least two names miss
the union of slots 0 and 3. A finite calculation on these four lists gives
a permutation of names (not a permutation or reflection of the plane).
-/

namespace Erdos508.Fivefold.Check
open Chart

section
local instance : Fintype (Equiv.Perm (Fin 5)) := fintypePerm
set_option synthInstance.maxSize 1000 in
set_option maxHeartbeats 2000000 in
private theorem frame_four : ∀ a : Mask, a.card = 2 → ∀ b : Mask, b.card = 2 → Disjoint a b →
    ∀ c : Mask, c.card = 2 → Disjoint b c → ∀ d : Mask, d.card = 2 → Disjoint c d →
    2 ≤ (Finset.univ \ (a ∪ d)).card → ∃ σ : Equiv.Perm (Fin 5),
      a.map σ.toEmbedding = {0,1} ∧ b.map σ.toEmbedding = {2,3} ∧
      c.map σ.toEmbedding = {0,4} ∧ d.map σ.toEmbedding = {1,2} := by decide +kernel
end

theorem frame {L : Site → Mask} (h : Rules L) :
    ∃ σ : Equiv.Perm (Fin 5), Framed (fun i => (L i).map σ.toEmbedding) := by
  let R := rim false
  have two (i : Fin 6) := h.pair (R i) ((show ∀ k, (site (rim false k)).UnitTest by decide) i)
  have step (k : Fin 6) : Disjoint (L (R k)) (L (R (k+1))) := by
    have e := h.edge (R k) (R (k+1))
    rw [(show ∀ j, relation (R j) (R (j+1)) = .apart by decide) k] at e
    exact e
  have opp := h.edge (R 0) (R 3)
  rw [show relation (R 0) (R 3) = .cone by decide] at opp
  exact frame_four _ (two 0) _ (two 1) (step 0) _ (two 2) (step 1) _ (two 3) (step 2) opp

end Erdos508.Fivefold.Check
