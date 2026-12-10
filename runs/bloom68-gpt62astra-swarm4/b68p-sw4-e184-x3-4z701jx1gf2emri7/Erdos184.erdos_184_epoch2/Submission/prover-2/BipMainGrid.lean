import Submission.BipSplit
import Submission.BipOrbits
import Submission.BipSchedule

/-!
# Decomposing a finite grid edge set

After parity trimming, the schedule gives nonempty orbit trails. Their edge multisets
sum to a finset, so each trail is edge-simple and can be split. The split counts are
bounded by the total winding; the discarded edges are the singleton pieces.
-/

namespace Erdos184.Bip

variable {A B : Type*} [LinearOrder A] [LinearOrder B]

/-- Split a family of trails, keeping the one unit of winding saved per original trail. -/
private theorem split_grid_orbits (F₀ : Multiset (List (A × B))) (hne : ∀ L ∈ F₀, L ≠ [])
    (hn : (F₀.map gridEdges).sum.Nodup) :
    ∃ F : Multiset (List (A × B)), (∀ L ∈ F, gridSimple L) ∧
      (F.map gridEdges).sum = (F₀.map gridEdges).sum ∧
      F.card + F₀.card ≤ (F₀.map gridWind).sum := by
  induction F₀ using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons L R ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.nodup_add] at hn
    obtain ⟨G, hsG, heG, hcG⟩ := split_grid_loop L hn.1 (hne _ (Multiset.mem_cons_self _ _))
    obtain ⟨F, hsF, heF, hcF⟩ := ih (fun l hl => hne l (Multiset.mem_cons_of_mem hl)) hn.2.1
    refine ⟨G + F, fun l hl => (Multiset.mem_add.mp hl).elim (hsG l) (hsF l), ?_, ?_⟩
    · rw [Multiset.map_add, Multiset.sum_add, heG, heF, Multiset.map_cons, Multiset.sum_cons]
    · rw [Multiset.card_add, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      omega

/-- The even-fiber part needs only cycles, at most one per unit of scheduled winding. -/
private theorem decomp_even_grid [Fintype A] [Fintype B] (S : Finset (A × B)) (hEven : fiberEven S) :
    ∃ F : Multiset (List (A × B)), (∀ L ∈ F, gridSimple L) ∧
      (F.map gridEdges).sum = S.val ∧ F.card ≤ Fintype.card A + Fintype.card B := by
  obtain ⟨R, p, _, hpartition, hcost⟩ := grid_schedule S hEven
  let blue (i : R) : A × B := ((p i).1.1, i.1.2)
  change Finset.univ.val.map blue + R.val = S.val at hpartition
  have hfix (i : R) : p i ≠ i := by
    intro hi
    have hn : (Finset.univ.val.map blue + R.val).Nodup := hpartition.symm ▸ S.nodup
    have hb : i.val ∈ Finset.univ.val.map blue :=
      Multiset.mem_map.mpr ⟨i, Finset.mem_univ _, by simp [blue, hi]⟩
    exact Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hn) hb i.property
  obtain ⟨F₀, hne, hedges, hwind⟩ := grid_orbits p (fun i => i.1.1) (fun i => i.1.2) hfix
  have coe_red : Finset.univ.val.map (fun i : R => i.val) = R.val := by
    rw [Finset.univ_eq_attach, Finset.attach_val]
    exact Multiset.attach_map_val R.val
  change (F₀.map gridEdges).sum = Finset.univ.val.map (fun i : R => i.val) +
    Finset.univ.val.map blue at hedges
  rw [coe_red, add_comm, hpartition] at hedges
  obtain ⟨F, hs, he, hc⟩ := split_grid_orbits F₀ hne (hedges.symm ▸ S.nodup)
  exact ⟨F, hs, he.trans hedges, (Nat.le_add_right _ _).trans (hc.trans (hwind.le.trans hcost))⟩

/-- Decompose the grid edges into simple alternating cycles and singleton edges, with
at most twice as many pieces as there are rows and columns together. -/
theorem grid_decomp {A B : Type*} [Fintype A] [Fintype B] [LinearOrder A] [LinearOrder B]
    (E : Finset (A × B)) :
    ∃ (T : Finset (A × B)) (F : Multiset (List (A × B))), (∀ L ∈ F, gridSimple L) ∧
      (F.map gridEdges).sum + T.val = E.val ∧
      F.card + T.card ≤ 2 * (Fintype.card A + Fintype.card B) := by
  obtain ⟨S, hSE, hEven, hT⟩ := parity_trim E
  obtain ⟨F, hs, he, hF⟩ := decomp_even_grid S hEven
  refine ⟨E \ S, F, hs, ?_, ?_⟩
  · rw [he, Finset.sdiff_val]
    exact add_tsub_cancel_of_le (Finset.val_le_iff.mpr hSE)
  · simpa only [two_mul] using Nat.add_le_add hF hT

end Erdos184.Bip
