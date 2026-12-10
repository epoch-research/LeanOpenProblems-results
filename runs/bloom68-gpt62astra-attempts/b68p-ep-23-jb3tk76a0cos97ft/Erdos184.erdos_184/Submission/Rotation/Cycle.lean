import FormalConjecturesUtil
import Submission.Rotation.Ends

/-!
# A common cycle for the reachable ends

The least original position adjacent to any reachable end is never crossed by a
rotation. Closing a suitable suffix from that position gives a cycle containing all ends.
-/

namespace ErdosGallaiRotation.Path

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- Convert an interval of an indexed path to a Mathlib path, keeping track of its
support as well as its length. -/
private lemma segment_walk (P : Path G n) (k d : ℕ) (hd : k + d ≤ n) :
    ∃ w : G.Walk (P.v k) (P.v (k + d)), w.IsPath ∧ w.length = d ∧
      ∀ x, x ∈ w.support ↔ ∃ i, k ≤ i ∧ i ≤ k + d ∧ P.v i = x := by
  induction d with
  | zero =>
    refine ⟨.nil, .nil, rfl, ?_⟩
    intro x
    simp only [Walk.support_nil, List.mem_singleton, Nat.add_zero]
    constructor
    · rintro rfl
      exact ⟨k, le_rfl, le_rfl, rfl⟩
    · rintro ⟨i, hki, hik, he⟩
      obtain rfl := le_antisymm hik hki
      exact he.symm
  | succ d ih =>
    obtain ⟨w, hw, hl, hs⟩ := ih (by omega)
    have e := P.adj (k + d) (by omega)
    have hf : P.v (k+d+1) ∉ w.support := by
      intro hx
      obtain ⟨i, _, hi, he⟩ := (hs _).mp hx
      have := P.inj (by omega) (by omega) he
      omega
    refine ⟨w.concat e, hw.concat hf e, by rw [Walk.length_concat, hl], ?_⟩
    intro x
    rw [Walk.support_concat, List.mem_append, List.mem_singleton, hs]
    constructor
    · rintro (⟨i, hki, hi, he⟩ | rfl)
      · exact ⟨i, hki, by omega, he⟩
      · exact ⟨k+d+1, by omega, le_rfl, rfl⟩
    · rintro ⟨i, hki, hi, he⟩
      by_cases h : i ≤ k+d
      · exact .inl ⟨i, hki, h, he⟩
      · obtain rfl : i = k+d+1 := by omega
        exact .inr he.symm

private lemma suffix_walk (P : Path G n) {k : ℕ} (hk : k ≤ n) :
    ∃ w : G.Walk (P.v k) (P.v n), w.IsPath ∧ w.length = n-k ∧
      ∀ x, x ∈ w.support ↔ ∃ i, k ≤ i ∧ i ≤ n ∧ P.v i = x := by
  have e := Nat.add_sub_of_le hk
  obtain ⟨w, hw, hl, hs⟩ := segment_walk P k (n-k) (by omega)
  refine ⟨w.copy rfl (congrArg P.v e), (Walk.isPath_copy _ _ _).mpr hw,
    (Walk.length_copy _ _ _).trans hl, ?_⟩
  intro x
  rw [Walk.support_copy, hs, e]

variable [Fintype V]

/-- Being adjacent to a reachable end; this does not exclude the index's vertex
from being a reachable end itself. -/
private def Hits (P : Path G n) (i : ℕ) : Prop := ∃ b ∈ P.ends, G.Adj (P.v i) b

private lemma Reach.fixed_prefix {P Q : Path G n} (hr : Reach P Q) {k : ℕ}
    (hmin : ∀ j, Hits P j → k ≤ j) : ∀ i, i ≤ k → Q.v i = P.v i := by
  induction hr with
  | base => intros; rfl
  | @step Q hr j hj hc ih =>
    have hkj : k ≤ j := by
      by_contra! hlt
      have hit : Hits P j := ⟨_, hr.end_mem, (ih j hlt.le) ▸ hc⟩
      exact (not_le_of_gt hlt) (hmin j hit)
    intro i hi
    change Q.v (flip n j i) = P.v i
    rw [flip_of_le (hi.trans hkj), ih i hi]

variable [DecidableRel G.Adj]

private lemma early_neighbor (P : Path G n) (hm : MaxLength G n) (hd : 2 ≤ G.degree (P.v n)) :
    ∃ i, i+2 ≤ n ∧ Hits P i := by
  have hc : 1 < (G.neighborFinset (P.v n)).card := hd
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hc
  have hax := (G.mem_neighborFinset (P.v n) x).mp hx
  have hay := (G.mem_neighborFinset (P.v n) y).mp hy
  obtain ⟨ix, hix, rfl⟩ := P.neighbor_position hm hax
  obtain ⟨iy, hiy, rfl⟩ := P.neighbor_position hm hay
  have hxy : ix ≠ iy := fun h ↦ hne (congrArg P.v h)
  have hb := (Reach.base (P := P)).end_mem
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨ix, by omega, P.v n, hb, hax.symm⟩
  · exact ⟨iy, by omega, P.v n, hb, hay.symm⟩

/-- All reachable ends of this longest path lie on one simple cycle. Only its
original last vertex needs to have at least two neighbors. -/
lemma ends_on_cycle (P : Path G n) (hm : MaxLength G n) (hd : 2 ≤ G.degree (P.v n)) :
    ∃ z, ∃ c : G.Walk z z, c.IsCycle ∧ ∀ b ∈ P.ends, b ∈ c.support := by
  classical
  obtain ⟨s, hs, hhit⟩ := early_neighbor P hm hd
  have he : ∃ j, Hits P j := ⟨s, hhit⟩
  let k := Nat.find he
  have hmin : ∀ j, Hits P j → k ≤ j := fun _ ↦ Nat.find_min' he
  have hk : k+2 ≤ n := by have := hmin s hhit; omega
  obtain ⟨y, hy, ha⟩ : Hits P k := Nat.find_spec he
  obtain ⟨Q, hQ, rfl⟩ := mem_ends.mp hy
  have hclose : G.Adj (Q.v n) (Q.v k) := by
    rw [hQ.fixed_prefix hmin k le_rfl]
    exact ha.symm
  obtain ⟨w, hw, hl, hsupp⟩ := suffix_walk Q (k := k) (by omega)
  refine ⟨Q.v n, .cons hclose w, ?_, ?_⟩
  · apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    constructor
    · rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr hw
    · rw [Walk.length_cons, hl]
      omega
  · intro b hb
    obtain ⟨R, hR, heR⟩ := mem_ends.mp hb
    have hmemR : R.HasVertex b := ⟨n, le_rfl, heR⟩
    obtain ⟨t, ht, het⟩ := (hQ.same_vertices b).mpr ((hR.same_vertices b).mp hmemR)
    have hkt : k ≤ t := by
      by_contra! htk
      have heq : R.v t = R.v n := calc
        R.v t = P.v t := hR.fixed_prefix hmin t htk.le
        _ = Q.v t := (hQ.fixed_prefix hmin t htk.le).symm
        _ = R.v n := het.trans heR.symm
      have := R.inj ht le_rfl heq
      omega
    exact List.mem_cons_of_mem _ ((hsupp _).mpr ⟨t, hkt, ht, het⟩)

end ErdosGallaiRotation.Path
