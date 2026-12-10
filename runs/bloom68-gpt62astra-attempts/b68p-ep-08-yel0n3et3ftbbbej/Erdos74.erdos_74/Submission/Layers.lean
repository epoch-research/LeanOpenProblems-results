import Submission.Balls
import Submission.LayerColor

/-!
# Layers around short-walk transversals

Suppose a sequence of edge sets `F i`, each of size at most `i`, kills successively
longer odd walks. At step `i`, add their endpoints and a one-step neighborhood of
the previous region. Consecutive differences of the regions will be bipartite:
for the new region we use the short-walk bound from the *previous* step. All
vertices of the new region are still covered by a bounded number of balls after
that deletion, and the edges actually deleted are in the old region.
-/

namespace Erdos74Proof

open SimpleGraph

variable {V : Type*}

/-- All endpoints of a finite edge set (including any diagonal pairs). -/
private noncomputable def ends (E : Finset (Sym2 V)) : Finset V := by
  classical
  exact E.biUnion Sym2.toFinset

private lemma ends_left {x y : V} {E : Finset (Sym2 V)} (h : s(x, y) ∈ E) : x ∈ ends E := by
  classical
  exact Finset.mem_biUnion.mpr ⟨_, h, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩

private lemma ends_right {x y : V} {E : Finset (Sym2 V)} (h : s(x, y) ∈ E) : y ∈ ends E := by
  classical
  exact Finset.mem_biUnion.mpr ⟨_, h, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right ..)⟩

private lemma ends_card (E : Finset (Sym2 V)) : (ends E).card ≤ E.card * 2 := by
  classical
  apply Finset.card_biUnion_le_card_mul E _ 2
  intro e _
  rw [Sym2.card_toFinset]
  split <;> decide

/-- The roots used in the first `n` steps. -/
private noncomputable def centers (F : ℕ → Finset (Sym2 V)) (n : ℕ) : Finset V := by
  classical
  exact (Finset.range n).biUnion fun i ↦ ends (F i)

private lemma ends_subset_centers (F : ℕ → Finset (Sym2 V)) {n i : ℕ} (hi : i < n) :
    ends (F i) ⊆ centers F n := by
  classical
  exact fun x hx ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hx⟩

private lemma centers_card (F : ℕ → Finset (Sym2 V)) (hF : ∀ i, (F i).card ≤ i) (n : ℕ) :
    (centers F n).card ≤ n * (n * 2) := by
  classical
  unfold centers
  simpa only [Finset.card_range] using Finset.card_biUnion_le_card_mul (Finset.range n)
    (fun i ↦ ends (F i)) (n * 2) (fun i hi ↦ (ends_card _).trans
      (Nat.mul_le_mul_right _ ((hF i).trans (Finset.mem_range.mp hi).le)))

/-- At each stage take the endpoints of the new transversal together with the
previous region and all its neighbors. -/
private def region (G : SimpleGraph V) (F : ℕ → Finset (Sym2 V)) : ℕ → Set V
  | 0 => ∅
  | n+1 => (ends (F n) : Set V) ∪ (region G F n ∪ {x | ∃ y ∈ region G F n, G.Adj y x})

/-- The balls covering a region can also be taken in a graph with edges deleted,
provided the endpoints of the deleted edges are among the centers. Upon reaching
a deleted edge, restart the covering walk at its endpoint. -/
private lemma region_covered (G : SimpleGraph V) (F : ℕ → Finset (Sym2 V))
    (E : Finset (Sym2 V)) (S : Finset V) (hE : ends E ⊆ S) (n : ℕ)
    (hc : ∀ i < n, ends (F i) ⊆ S) {x : V} (hx : x ∈ region G F n) :
    ∃ a ∈ S, Near (G.deleteEdges E) n a x := by
  classical
  induction n generalizing x with
  | zero => exact False.elim hx
  | succ n ih =>
    have prev := @ih (fun i hi ↦ hc i (Nat.lt_succ_of_lt hi))
    rcases hx with hx | hx | ⟨y, hy, hyx⟩
    · exact ⟨x, hc n (Nat.lt_succ_self n) hx, .nil, Nat.zero_le _⟩
    · obtain ⟨a, ha, p, hp⟩ := prev hx
      exact ⟨a, ha, p, Nat.le_succ_of_le hp⟩
    · by_cases he : s(y, x) ∈ E
      · exact ⟨x, hE (ends_right he), .nil, Nat.zero_le _⟩
      · obtain ⟨a, ha, p, hp⟩ := prev hy
        exact ⟨a, ha, p.concat (deleteEdges_adj.mpr ⟨hyx, he⟩), by simpa using hp⟩

/-- The length of the closed walks treated at stage `i` is enough to color
all the balls needed for the next layer. -/
def layerLength (i : ℕ) : ℕ := ballBound ((i+2) * ((i+2) * 2)) (i+2)

private lemma le_layerLength (i : ℕ) : i ≤ layerLength i := calc
  i ≤ 2 * (i + 2) + 1 := by omega
  _ ≤ layerLength i := Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < (3 : ℕ)) _)

/-- Bounding the repairs for odd walks at these lengths already implies
four-colorability, including for an infinite vertex type. -/
lemma colorable_of_transversals (G : SimpleGraph V) (F : ℕ → Finset (Sym2 V))
    (hF : ∀ i, (F i).card ≤ i)
    (hshort : ∀ i, ShortEven (G.deleteEdges (F i : Set (Sym2 V))) (layerLength i)) :
    G.Colorable 4 := by
  classical
  let X := region G F
  apply colorable_of_layers G X rfl (fun n x y hx hxy ↦ Or.inr (Or.inr ⟨x, hx, hxy⟩))
  · -- The first region is empty. Each later difference is inside the covered
    -- region but disjoint from the endpoints of the previous transversal.
    intro n
    cases n with
    | zero =>
      have hF0 := Finset.card_eq_zero.mp (Nat.le_zero.mp (hF 0))
      refine ⟨fun _ ↦ 0, ?_⟩
      simp [X, region, hF0, ends]
    | succ i =>
      let S := centers F (i+2)
      have cov := @region_covered V G F (F i) S (ends_subset_centers F (by omega : i < i+2))
        (i+2) (fun j hj ↦ ends_subset_centers F hj)
      obtain ⟨c, hc⟩ := color_near (G.deleteEdges (F i)) _ _ S (centers_card F hF _) (hshort i)
      refine ⟨c, ?_⟩
      intro x y hx hy hxy
      apply hc (cov hx.1) (cov hy.1)
      refine deleteEdges_adj.mpr ⟨hxy, fun he ↦ ?_⟩
      exact hx.2 (Or.inl (ends_left he))
  · -- The vertices never reached by the regions avoid every transversal.
    let U : Set V := {x : V | ∀ n, x ∉ X n}
    change (G.induce U).Colorable 2
    have incl (i : ℕ) : G.induce U →g G.deleteEdges (F i) := by
      refine ⟨Subtype.val, ?_⟩
      intro x y hxy
      exact deleteEdges_adj.mpr ⟨induce_adj.mp hxy, fun he ↦ x.property (i+1) (Or.inl (ends_left he))⟩
    apply two_colorable_iff_forall_loop_even.mpr
    intro x p
    let q := p.map (incl p.length)
    have hlen : q.length = p.length := Walk.length_map ..
    simpa only [hlen] using hshort p.length _ q (hlen.le.trans (le_layerLength _))

end Erdos74Proof
