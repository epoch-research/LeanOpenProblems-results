import Submission.CapLiftSupport

/-! # Lifts from ordinary non-Fano and square copies in the active quotient

For both lifts we use the same private arms for ties: full/left/right share a
hub, the pure columns have their own site, and the auxiliary row is a fresh
neighbor of the hub. The only layout-specific work is on the seven names and
27 main packets. No computation enumerates the vertices of `H`.
-/

namespace Cap713
open SimpleGraph Function
namespace Lift

/-- For each unordered pair, its line and its packet index on that line.
The final case is unreachable on `Pair`, which has increasing endpoints. -/
private def nCode (z : Pair) : Fin 9 × Fin 3 :=
  match z.1.1.val, z.1.2.val with
  -- ABE
  | 0, 1 => (0, 0)
  | 0, 4 => (0, 1)
  | 1, 4 => (0, 2)
  -- CDE
  | 2, 3 => (1, 0)
  | 2, 4 => (1, 1)
  | 3, 4 => (1, 2)
  -- ACF
  | 0, 2 => (2, 0)
  | 0, 5 => (2, 1)
  | 2, 5 => (2, 2)
  -- BDF
  | 1, 3 => (3, 0)
  | 1, 5 => (3, 1)
  | 3, 5 => (3, 2)
  -- ADG
  | 0, 3 => (4, 0)
  | 0, 6 => (4, 1)
  | 3, 6 => (4, 2)
  -- BCG
  | 1, 2 => (5, 0)
  | 1, 6 => (5, 1)
  | 2, 6 => (5, 2)
  -- EF, FG, GE
  | 4, 5 => (6, 0)
  | 5, 6 => (7, 0)
  | 4, 6 => (8, 0)
  | _, _ => (0, 0)

private def nLine : Kind → Fin 9
  | .inl j => ⟨j.val, by omega⟩
  | .inr z => (nCode z).1

private def nStart : Kind → ℕ
  | .inl _ => 21*s
  | .inr z => (nCode z).2.val * (7*s)

/-- For the non-Fano core, every side line carries `3 * (7*s) + 1` labels;
each diagonal carries just `14*s`. Principals have separate sites per name. -/
private def nLayout : Layout (Fin 7) (Fin 9) where
  points := {
    site := id
    start := fun _ ↦ 0
    fit := by decide
    apart := fun _ _ hn he ↦ (hn he).elim }
  main := {
    site := fun k ↦ .inl (nLine k)
    start := nStart
    fit := by decide
    apart := by decide }

private theorem nFlags : ∀ i k, incident i k → i ∈ block (nLine k) := by decide
private theorem nActive : ∀ i : Fin 7, ∃ l, i ∈ block l := by decide

/-- The row corners of the square: name A alone versus the other six names. -/
private def sqPoint (i : Fin 7) : Bool := decide (0 < i.val)

/-- Split the six A-pair packets evenly over the two line corners. The three
A-stars (0,2,4) split 2:1. Every other main packet uses a private neighbor. -/
private def sqSite : Kind → Bool ⊕ Kind
  | .inl j => if j.val % 2 = 0 then .inl (decide (j.val = 4)) else .inr (.inl j)
  | .inr z => if z.1.1 = 0 then .inl (decide (4 ≤ z.1.2.val)) else .inr (.inr z)

private def sqStart : Kind → ℕ
  | .inl j => if j.val % 2 = 0 then 21*s + (if j.val = 2 then 1 else 0) else 0
  | .inr z => if z.1.1 = 0 then ((z.1.2.val-1)%3)*(7*s) else 0

/-- Principal loads `4*s` and `24*s`; main crossing loads `21*s+2` and `21*s+1`. -/
private def sqLayout : Layout Bool Bool where
  points := {
    site := sqPoint
    start := fun i ↦ (i.val-1)*(4*s)
    fit := by decide
    apart := by decide }
  main := {
    site := sqSite
    start := sqStart
    fit := by decide
    apart := by decide }

private theorem sqPrivate : ∀ i k, incident i k → ∀ j, sqSite k = .inr j →
    sqPoint i = sqPoint (packetRoot j) := by decide

private def sqLabel : Bool ⊕ Bool → Fin 4
  | .inl false => 0
  | .inl true => 2
  | .inr false => 1
  | .inr true => 3

private def sqEmbedding : Bool ⊕ Bool ↪ Fin 4 := ⟨sqLabel, by decide⟩

private theorem sqEdge : ∀ (p l : Bool),
    (cycleGraph 4).Adj (sqLabel (.inl p)) (sqLabel (.inr l)) := by decide

/-- An ordinary copy of the 16-vertex incidence graph in a high-positive-degree
core forces an ordinary injective copy of `H` in its independent `t`-blowup. -/
theorem of_nonFano {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hd : ActiveDegree G peelThreshold) (hn : N ⊑ G) : H ⊑ blow G := by
  classical
  obtain ⟨f⟩ := hn
  apply nLayout.contains_of_core G hd f.toEmbedding (by decide)
  · intro i
    obtain ⟨l, hl⟩ := nActive i
    exact (f.toHom.map_adj (show N.Adj (.inl i) (.inr l) from hl)).degree_pos_left
  · intro i k h l he
    change Sum.inl (α := Fin 9) (β := Kind) (nLine k) = .inl l at he
    cases Sum.inl.inj he
    exact f.toHom.map_adj (show N.Adj (.inl i) (.inr (nLine k)) from nFlags i k h)
  · intro i k h j he
    contradiction

/-- Same lift for an ordinary square; its four distinct vertices provide two
row and two column sites, even when the host has chords or triangles. -/
theorem of_square {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hd : ActiveDegree G peelThreshold) (hc : cycleGraph 4 ⊑ G) : H ⊑ blow G := by
  classical
  obtain ⟨f⟩ := hc
  apply sqLayout.contains_of_core G hd (sqEmbedding.trans f.toEmbedding) (by decide)
  · intro i
    exact (f.toHom.map_adj (sqEdge (sqPoint i) false)).degree_pos_left
  · intro i k h l he
    exact f.toHom.map_adj (sqEdge (sqPoint i) l)
  · exact sqPrivate

open scoped Classical in
/-- Literal minimum-degree version of the two lifts. The support version above
is what permits the final statement to retain all `m` sites. -/
theorem of_minDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hd : peelThreshold ≤ G.minDegree) (hc : (cycleGraph 4 ⊑ G) ∨ (N ⊑ G)) : H ⊑ blow G := by
  have ha : ActiveDegree G peelThreshold := fun v _ ↦ hd.trans (G.minDegree_le_degree v)
  exact hc.elim (of_square G ha) (of_nonFano G ha)

end Lift
end Cap713
