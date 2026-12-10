import Submission.ShortHit
import Submission.BallCover
import Submission.LayerGlue

/-!
# Layers around the endpoints of the hitting sets

At scale `i` mark the endpoints of the first `i + 1` deletion sets, and let
`S i` contain the vertices within `i` steps of a mark. In the next layer,
none of the edges from deletion set `i` occur. Moreover the next set is still
covered by short walks to marks after those edges are deleted: truncate a walk
at the first edge that is no longer present.
-/

namespace E74

open SimpleGraph

variable {V : Type*}

/-- The centers through stage `i` come from `i + 1` sets of at most `i` edges. -/
private def centerCount (i : ℕ) := (i + 1) * (i * 2)

/-- At stage `i`, clear the short odd loops that could obstruct coloring the next layer. -/
private def walkBudget (i : ℕ) := max i (coverBound (centerCount (i + 1)) (i + 1))

/-- Size up to which the edge-deletion budget `i` is required. -/
def testSize (i : ℕ) := hitBound (walkBudget i) i

/-- A bounded walk to a center survives edge deletion, possibly after stopping
at an earlier center. -/
private theorem truncate_to_center (G : SimpleGraph V) (D : Finset (Sym2 V)) (X : Finset V)
    (hX : ∀ {a b : V}, s(a,b) ∈ D → a ∈ X) {x z : V} (p : G.Walk x z) (hz : z ∈ X) :
    ∃ z' ∈ X, ∃ p' : (G.deleteEdges (D : Set (Sym2 V))).Walk x z', p'.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, hz, .nil, le_rfl⟩
  | @cons a b c hab rest ih =>
    by_cases he : s(a,b) ∈ D
    · exact ⟨a, hX he, .nil, Nat.zero_le _⟩
    · obtain ⟨z', hz', p', hp'⟩ := ih hz
      exact ⟨z', hz', .cons (deleteEdges_adj.mpr ⟨hab, he⟩) p', Nat.succ_le_succ hp'⟩

/-- If all the local tests pass, the bounded hitting sets at each scale give
bipartite layers, and hence a finite coloring of the entire graph. -/
theorem colorable_of_local_tests (G : SimpleGraph V)
    (hloc : ∀ (i : ℕ) (s : Finset V), s.card ≤ testSize i → ∃ D : Finset (Sym2 V),
      D.card ≤ i ∧ ((G.deleteEdges (D : Set (Sym2 V))).induce (s : Set V)).Colorable 2) :
    G.Colorable 6 := by
  classical
  choose D hcard heven using fun i => short_delete G (walkBudget i) i (hloc i)
  let ends (j : ℕ) : Finset V := (D j).biUnion Sym2.toFinset
  let X (i : ℕ) : Finset V := (Finset.range (i + 1)).biUnion ends
  have hXcard (i : ℕ) : (X i).card ≤ centerCount i := by
    have hj (j : ℕ) : (ends j).card ≤ (D j).card * 2 := by
      apply Finset.card_biUnion_le_card_mul
      intro e _
      rw [Sym2.card_toFinset]
      split <;> decide
    simpa only [X, centerCount, Finset.card_range] using
      (Finset.range (i + 1)).card_biUnion_le_card_mul ends (i * 2) (fun j hj' =>
        (hj j).trans (Nat.mul_le_mul_right 2 ((hcard j).trans (Finset.mem_range_succ_iff.mp hj'))))
  have hXmono : Monotone X := by
    intro i j hij x hx
    obtain ⟨k, hk, hxe⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range_succ_iff.mpr
      ((Finset.mem_range_succ_iff.mp hk).trans hij), hxe⟩
  have hmark (i : ℕ) {a b : V} (h : s(a,b) ∈ D i) : a ∈ X i :=
    Finset.mem_biUnion.mpr ⟨i, (Finset.mem_range_succ_iff.mpr le_rfl), Finset.mem_biUnion.mpr
      ⟨s(a,b), h, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩⟩
  let S (i : ℕ) : Set V := {x | ∃ z ∈ X i, ∃ p : G.Walk x z, p.length ≤ i}
  have hcenter (i : ℕ) {a : V} (ha : a ∈ X i) : a ∈ S i := ⟨a, ha, .nil, Nat.zero_le _⟩
  have hmono : Monotone S := by
    rintro i j hij x ⟨z, hz, p, hp⟩
    exact ⟨z, hXmono hij hz, p, hp.trans hij⟩
  have hneigh (i : ℕ) {x y : V} (hx : x ∈ S i) (hxy : G.Adj x y) : y ∈ S (i + 1) := by
    obtain ⟨z, hz, p, hp⟩ := hx
    exact ⟨z, hXmono (Nat.le_succ i) hz, .cons hxy.symm p, Nat.succ_le_succ hp⟩
  have hzero : S 0 = ∅ := by
    have hD : D 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard 0))
    simp [S, X, ends, hD]
  -- A set outside S i cannot contain an edge of D i.
  have hkeep (i : ℕ) (t : Set V) (ht : ∀ x ∈ t, x ∉ S i) :
      G.induce t ≤ (G.deleteEdges (D i : Set (Sym2 V))).induce t := by
    intro a b hab
    exact deleteEdges_adj.mpr ⟨hab, fun he => ht a a.property (hcenter i (hmark i he))⟩
  apply colorable_of_layers G S hzero hmono hneigh
  · intro i
    let t := S (i + 1) \ S i
    apply Colorable.mono_left (hkeep i t fun _ hx => hx.2)
    apply colorable_of_cover _ _ (X (i + 1)) (centerCount (i + 1)) (i + 1) (hXcard _)
    · intro x hx
      obtain ⟨z, hz, p, hp⟩ := hx.1
      obtain ⟨z', hz', p', hp'⟩ := truncate_to_center G (D i) (X (i + 1))
        (fun h => hXmono (Nat.le_succ i) (hmark i h)) p hz
      exact ⟨z', hz', p', hp'.trans hp⟩
    · exact fun x p hp => heven i x p (hp.trans (le_max_right ..))
  · -- A closed walk in the remainder survives even at its own length scale.
    let R : Set V := {x | ∀ i, x ∉ S i}
    apply two_colorable_iff_forall_loop_even.mpr
    intro x w
    let i := w.length
    let H := G.deleteEdges (D i : Set (Sym2 V))
    let φ : G.induce R →g H :=
      ⟨Subtype.val, fun {a b} hab => hkeep i R (fun _ hx => hx i) hab⟩
    have hw : (w.map φ).length ≤ walkBudget i := by
      rw [Walk.length_map]
      exact le_max_left ..
    simpa using heven i _ (w.map φ) hw

end E74
