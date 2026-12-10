import Submission.Trident.Fan

/-!
# The 25-sheet trident

The cells are `(logical point, slot)`, where slots 0 through 8 are three seed
triples. Slots from 9 on are assigned to flags in line order, then to padding.
Red and blue indices are separate: the first 21 reds and 42 blues are seeds,
then the flag owners and leaves of the real lines come first, before padding.
-/

namespace Trident
open SimpleGraph Finset

namespace TriIndex

abbrev Cell := Fin 7 × Fin 13
abbrev Label := Fin 29 ⊕ Fin 62

/-- In each row the first point is the red flag. The last two rows have no third flag. -/
def first : Fin 8 → Fin 7 := ![0,2,0,1,0,1,4,4]
def second : Fin 8 → Fin 7 := ![1,3,2,3,3,2,5,6]
def third : Fin 8 → Fin 7 := ![4,4,5,5,6,6,5,6]

end TriIndex

/-- Ordinary flag relation: rows `ABX CDX ACY BDY ADZ BCZ XY XZ`, points `ABCDXYZ`. -/
def F2Inc (p : Fin 7) (l : Fin 8) : Prop :=
  p = TriIndex.first l ∨ p = TriIndex.second l ∨ (l.val < 6 ∧ p = TriIndex.third l)

instance (p : Fin 7) (l : Fin 8) : Decidable (F2Inc p l) := by unfold F2Inc; infer_instance

/-- All fifteen logical objects have distinct images. No nonedge requirements. -/
def F2Flags {V : Type*} (Q : SimpleGraph V) (f : (Fin 7 ⊕ Fin 8) ↪ V) : Prop :=
  ∀ p l, F2Inc p l → Q.Adj (f (.inl p)) (f (.inr l))

namespace TriIndex

def redCell (r : Fin 29) : Cell :=
  if h : r.val < 21 then (⟨r.val / 3, by omega⟩, ⟨3 * (r.val % 3), by omega⟩)
  else (![(0,9),(2,9),(0,10),(1,10),(0,11),(1,11),(4,11),(4,12)] : Fin 8 → Cell)
    ⟨r.val - 21, by omega⟩

def blueCell (b : Fin 62) : Cell :=
  if h : b.val < 42 then
    (⟨b.val / 6, by omega⟩, ⟨3 * (b.val % 6 / 2) + 1 + b.val % 2, by omega⟩)
  else (![(1,9),(4,9),(3,9),(4,10),(2,10),(5,9),(3,10),(5,10),(3,11),(6,9),
           (2,11),(6,10),(5,11),(6,11),(0,12),(1,12),(2,12),(3,12),(5,12),(6,12)] :
            Fin 20 → Cell) ⟨b.val - 42, by omega⟩

def seedR (g : Fin 7) (i : Fin 3) : Fin 29 := ⟨3 * g.val + i.val, by omega⟩
def seedB (g : Fin 7) (i : Fin 3) (t : Fin 2) : Fin 62 :=
  ⟨6 * g.val + 2 * i.val + t.val, by omega⟩
def seedZ (g : Fin 7) (i : Fin 3) : Fin 27 := ⟨3 * g.val + i.val, by omega⟩

def realR (l : Fin 8) : Fin 29 := ⟨21 + l.val, by omega⟩
def realB (l : Fin 8) : Fin 62 :=
  ⟨if l.val < 6 then 42 + 2 * l.val else 54 + (l.val - 6), by split <;> omega⟩

/-- Slot-to-color index for the last four slots of each logical point. -/
def extra : Fin 7 → Fin 4 → Label :=
  ![![.inl 21,.inl 23,.inl 25,.inr 56], ![.inr 42,.inl 24,.inl 26,.inr 57],
    ![.inl 22,.inr 46,.inr 52,.inr 58], ![.inr 44,.inr 48,.inr 50,.inr 59],
    ![.inr 43,.inr 45,.inl 27,.inl 28], ![.inr 47,.inr 49,.inr 54,.inr 60],
    ![.inr 51,.inr 53,.inr 55,.inr 61]]

def label (a : Cell) : Label :=
  let s := a.2.val
  if h : s < 9 then
    if h' : s % 3 = 0 then .inl (seedR a.1 ⟨s / 3, by omega⟩)
    else .inr (seedB a.1 ⟨s / 3, by omega⟩ ⟨s % 3 - 1, by omega⟩)
  else extra a.1 ⟨s - 9, by dsimp [s] at *; omega⟩

def cell : Label → Cell := Sum.elim redCell blueCell

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def coords : Label ≃ Cell where
  toFun := cell
  invFun := label
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Degree-two line multiplicities. Two nonseeds share such lines just for
flag positions 1 and 2 of the same real line. -/
def requests (r : Fin 29) (b : Fin 62) : ℕ :=
  if hr : r.val < 21 then
    if b.val < 42 then
      if r.val / 3 = b.val / 6 then (if b.val = 2 * r.val then 12 else 13) else 0
    else if (redCell r).1 = (blueCell b).1 ∧ r.val % 3 < 2 then 13 else 0
  else if b.val < 42 then
    if (redCell r).1 = (blueCell b).1 ∧ (b.val % 6 = 0 ∨ b.val % 6 = 2) then 13 else 0
  else if b = realB ⟨r.val - 21, by omega⟩ then (if r.val < 27 then 12 else 13) else 0

end TriIndex

open TriIndex

/-- The trident with `k = 25`, `h = 13`. The blue leaves of center `z` have
indices `2*z` and `2*z+1`, in the specified order. -/
def tri : Fan 29 62 27 where
  owner := ⟨Fin.castLE (by decide), fun _ _ h => Fin.ext (congrArg (fun t : Fin 29 => t.val) h)⟩
  leaf := ⟨fun a => ⟨2 * a.1.val + a.2.val, by omega⟩, by
    rintro ⟨z,t⟩ ⟨z',t'⟩ h
    have he : 2*z.val + t.val = 2*z'.val + t'.val := congrArg Fin.val h
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega⟩
  req := requests

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem tri_capped : tri.Capped 25 := by
  constructor <;> decide

theorem tri_bipartite : tri.graph.IsBipartite := by
  refine ⟨Coloring.mk (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1)) ?_⟩
  rintro (a|b) (c|d) h
  · exact False.elim h
  · exact (by decide : (0 : Fin 2) ≠ 1)
  · exact (by decide : (1 : Fin 2) ≠ 0)
  · exact False.elim h

open scoped Classical in
theorem tri_two_edges : 2 ≤ tri.graph.edgeFinset.card := by
  let x : tri.Vertex := .inl (.inl 0)
  let y : tri.Vertex := .inl (.inr 0)
  let z : tri.Vertex := .inr (.inl 0)
  have hx : tri.graph.Adj x z := rfl
  have hy : tri.graph.Adj y z := Or.inl rfl
  exact Finset.one_lt_card_iff.mpr ⟨s(x,z), s(y,z), by simpa using hx, by simpa using hy,
    by simp [x, y, z]⟩

namespace TriIndex

/-- Decidable incidence without relying on classical choice. -/
instance decInc (p : tri.Point) (l : tri.Line) : Decidable (tri.Inc p l) := by
  rcases p with a|b <;> rcases l with z|c <;> unfold Fan.Inc <;> infer_instance

theorem req_self₀ (g : Fin 7) (i : Fin 3) :
    12 ≤ tri.req (seedR g i) (seedB g i 0) := by decide +revert

theorem req_self₁ (g : Fin 7) (i : Fin 3) :
    13 ≤ tri.req (seedR g i) (seedB g i 1) := by decide +revert

theorem req_cross (g : Fin 7) (i j : Fin 3) (h : i ≠ j) (t : Fin 2) :
    13 ≤ tri.req (seedR g i) (seedB g j t) := by decide +revert

theorem seedR_ne {g : Fin 7} {i j : Fin 3} (h : i ≠ j) : seedR g i ≠ seedR g j := by
  intro e; apply h; exact Fin.ext (by have := congrArg Fin.val e; simpa [seedR] using this)

theorem seedB_ne {g : Fin 7} {i j : Fin 3} (h : i ≠ j) : seedB g i 0 ≠ seedB g j 0 := by
  intro e; apply h; exact Fin.ext (by have := congrArg Fin.val e; simpa [seedB] using this)

theorem seed_incR (g : Fin 7) (i : Fin 3) :
    tri.Inc (.inl (seedR g i)) (.inl (seedZ g i)) := rfl

theorem seed_incB (g : Fin 7) (i : Fin 3) (t : Fin 2) :
    tri.Inc (.inr (seedB g i t)) (.inl (seedZ g i)) := by decide +revert

/-- Every red is a seed, or has two full fans to blue seeds in its group. -/
theorem red_cases (r : Fin 29) : let g := (redCell r).1
    (∃ i, seedR g i = r) ∨
      (13 ≤ tri.req r (seedB g 0 0) ∧ 13 ≤ tri.req r (seedB g 1 0)) := by decide +revert

/-- Every blue is a seed, or has two full fans to red seeds in its group. -/
theorem blue_cases (b : Fin 62) : let g := (blueCell b).1
    (∃ i t, seedB g i t = b) ∨
      (13 ≤ tri.req (seedR g 0) b ∧ 13 ≤ tri.req (seedR g 1) b) := by decide +revert

end TriIndex
end Trident
