import Submission.Fivefold.Chart
import Mathlib.Data.Fintype.Powerset

/-! # Whole-list constraints at the 72 sites

Each relation is selected by evaluating the exact tests on the two sites.
In particular `pin` is weaker than `apart`, and `cone` is a restriction on
the complement of the *union* of two entire lists.
-/

namespace Erdos508.Fivefold
open Chart

abbrev Mask := Finset (Fin 5)

inductive Rel where | free | apart | pin | cone
  deriving Inhabited, DecidableEq

def relation (i j : Site) : Rel :=
  if ((site i).sub (site j)).UnitTest then
    if (site i).Parallel (site j) then .pin else .apart
  else if (site i).UnitTest ∧ (site i).neg = site j then .cone
  else .free

def Rel.Allows : Rel → Mask → Mask → Prop
  | .free, _, _ => True
  | .apart, a, b => Disjoint a b
  | .pin, a, b => Disjoint a b ∨ (2 ≤ a.card ∧ 2 ≤ b.card)
  | .cone, a, b => 2 ≤ (Finset.univ \ (a ∪ b)).card

structure Rules (L : Site → Mask) : Prop where
  size : ∀ i, 1 ≤ (L i).card ∧ (L i).card ≤ 2
  pair : ∀ i, (site i).UnitTest → (L i).card = 2
  edge : ∀ i j, (relation i j).Allows (L i) (L j)

private theorem Rel.map {r : Rel} {a b : Mask} (h : r.Allows a b) (σ : Equiv.Perm (Fin 5)) :
    r.Allows (a.map σ.toEmbedding) (b.map σ.toEmbedding) := by
  cases r with
  | free => trivial
  | apart => exact (Finset.disjoint_map _).mpr h
  | pin => simpa only [Rel.Allows, Finset.disjoint_map, Finset.card_map] using h
  | cone =>
    have eq : Finset.univ \ (a.map σ.toEmbedding ∪ b.map σ.toEmbedding) =
        (Finset.univ \ (a ∪ b)).map σ.toEmbedding := by
      rw [Finset.map_sdiff, Finset.map_univ_equiv, Finset.map_union]
    simpa only [Rel.Allows, eq, Finset.card_map] using h

theorem Rules.rename {L : Site → Mask} (h : Rules L) (σ : Equiv.Perm (Fin 5)) :
    Rules (fun i => (L i).map σ.toEmbedding) where
  size i := by simpa using h.size i
  pair i h' := by simpa using h.pair i h'
  edge i j := Rel.map (h.edge i j) σ

namespace Check

/-- A 5-bit mask. A *domain* will be a Nat with bit `m` set for every
possible whole value `m : Code`; the two kinds of bitset are different. -/
abbrev Code := Fin 32

def pack (S : Mask) : Code := Fin.ofNat 32 <|
  (if 0 ∈ S then 1 else 0) + (if 1 ∈ S then 2 else 0) + (if 2 ∈ S then 4 else 0) +
  (if 3 ∈ S then 8 else 0) + (if 4 ∈ S then 16 else 0)

def two (n : Nat) : Bool := (n &&& (n-1)) != 0

def compatible : Rel → Code → Code → Bool
  | .free, _, _ => true
  | .apart, a, b => a.val &&& b.val == 0
  | .pin, a, b => (a.val &&& b.val == 0) || (two a.val && two b.val)
  | .cone, a, b => two (31 ^^^ (a.val ||| b.val))

private theorem packed_compat (r : Rel) : ∀ a b : Mask, r.Allows a b →
    compatible r (pack a) (pack b) = true := by
  cases r <;> unfold Rel.Allows <;> decide +kernel

/-- Only the first four slots of `H` are normalized, by renaming the five
names. There is no normalization of the second hexagon. -/
def initDom (i : Site) : Nat :=
  if i = rim false 0 then 2^3       -- {0,1}
  else if i = rim false 1 then 2^12 -- {2,3}
  else if i = rim false 2 then 2^17 -- {0,4}
  else if i = rim false 3 then 2^6  -- {1,2}
  else if (site i).UnitTest then 0x1161668 -- two-element lists
  else 0x117177e -- nonempty lists with at most two elements

structure Model (X : Site → Code) : Prop where
  dom : ∀ i, (initDom i).testBit (X i).val = true
  edge : ∀ i j, compatible (relation i j) (X i) (X j) = true

def Framed (L : Site → Mask) : Prop :=
  L (rim false 0) = {0,1} ∧ L (rim false 1) = {2,3} ∧
  L (rim false 2) = {0,4} ∧ L (rim false 3) = {1,2}

theorem pack_model {L : Site → Mask} (h : Rules L) (hf : Framed L) : Model (pack ∘ L) := by
  refine ⟨?_,fun i j => packed_compat _ _ _ (h.edge i j)⟩
  intro i; simp only [Function.comp_apply, initDom]
  split_ifs with h₀ h₁ h₂ h₃ hr
  · rw [h₀,hf.1]; decide
  · rw [h₁,hf.2.1]; decide
  · rw [h₂,hf.2.2.1]; decide
  · rw [h₃,hf.2.2.2]; decide
  · exact (show ∀ S : Mask, S.card = 2 → (0x1161668 : Nat).testBit (pack S).val = true by
      decide +kernel) _ (h.pair i hr)
  · exact (show ∀ S : Mask, 1 ≤ S.card ∧ S.card ≤ 2 → (0x117177e : Nat).testBit (pack S).val = true by
      decide +kernel) _ (h.size i)

end Check
end Erdos508.Fivefold
