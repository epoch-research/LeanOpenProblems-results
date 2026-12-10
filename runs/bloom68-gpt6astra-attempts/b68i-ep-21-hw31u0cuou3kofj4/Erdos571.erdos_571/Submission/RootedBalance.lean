import Submission.RootedSubdivision
import Submission.RootedPathSlack

/-! # Exact decomposition of selected sets and preservation of balance

All counts are proved for arbitrary selected nonroot sets. The local integral
path slack is summed over original edges and combined with original balance.
-/

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
namespace RootedGraph
namespace Frame
variable {V E : Type*} [Fintype V] [Fintype E] (F : Frame V E)

noncomputable def oldSelection {k : ℕ} (S : Finset (F.AVertex k)) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => F.old k v ∈ S)
noncomputable def innerSelection {k : ℕ} (S : Finset (F.AVertex k)) (e : E) :
    Finset (Fin (k - 1)) := by
  classical
  exact Finset.univ.filter (fun j => F.inside k e j ∈ S)
noncomputable def pathSelection {k : ℕ} (S : Finset (F.AVertex k)) (e : E) :
    Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => F.path k e i.castSucc ∈ S ∨ F.path k e i.succ ∈ S)

variable {F} {k : ℕ} {S : Finset (F.AVertex k)}

omit [Fintype E] in
theorem oldSelection_nonroot (hS : ∀ v ∈ S, ¬ (F.Ak k).root v) :
    ∀ v ∈ F.oldSelection S, ¬ F.root v := by
  classical
  intro v hv
  exact hS _ (Finset.mem_filter.mp hv).2

omit [Fintype V] [Fintype E] in
theorem anchor_not_selected (hS : ∀ v ∈ S, ¬ (F.Ak k).root v) (c : F.Anchor) :
    F.anchor k c ∉ S := fun h => hS _ h trivial

/-- A selected set is the disjoint union of its old vertices and its path interiors. -/
theorem selection_card (hS : ∀ v ∈ S, ¬ (F.Ak k).root v) :
    S.card = (F.oldSelection S).card + ∑ e, (F.innerSelection S e).card := by
  classical
  calc
    S.card = ∑ v : F.AVertex k, if v ∈ S then 1 else 0 := by simp
    _ = _ := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hanc : ∑ c : F.Anchor, (if Sum.inr (Sum.inr c) ∈ S then 1 else 0 : ℕ) = 0 := by
        apply Finset.sum_eq_zero
        intro c _
        exact if_neg (anchor_not_selected hS c)
      rw [hanc, add_zero]
      simp [oldSelection, innerSelection, old, inside]

omit [Fintype E] in
open Classical in
/-- Anchor incidence is exactly one per selected old nonroot. -/
theorem anchor_incidence (hS : ∀ v ∈ S, ¬ (F.Ak k).root v) :
    (∑ v : F.Nonroot, if F.old k v.val ∈ S then 1 else 0 : ℕ) =
      (F.oldSelection S).card := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun v => ¬ F.root v)) (by simp) (fun v => if F.old k v ∈ S then (1 : ℕ) else 0)]
  simp only [Finset.sum_filter, oldSelection, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : F.old k v ∈ S
  · have hv : ¬ F.root v := hS _ h
    simp [h, hv]
  · simp [h]

/-- No edge multiplicities: the two sums enumerate the entire incident edge set. -/
theorem selection_incident (hS : ∀ v ∈ S, ¬ (F.Ak k).root v) :
    (F.Ak k).net.incident S =
      (F.oldSelection S).card + ∑ e, (F.pathSelection S e).card := by
  classical
  let : DecidableEq (F.AVertex k) := Classical.decEq _
  rw [Ak_incident]
  unfold EdgeGraph.incident
  rw [Finset.card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  change ((∑ e : E, ∑ i : Fin k, if F.path k e i.castSucc ∈ S ∨ F.path k e i.succ ∈ S
      then 1 else 0) + (∑ v : F.Nonroot, if F.anchor k (F.anchorOf v) ∈ S ∨
      F.old k v.val ∈ S then 1 else 0)) = _
  have ha : (∑ v : F.Nonroot,
      if F.anchor k (F.anchorOf v) ∈ S ∨ F.old k v.val ∈ S then 1 else 0 : ℕ) =
      (F.oldSelection S).card := by
    simp only [anchor_not_selected hS, false_or]
    convert anchor_incidence hS using 1
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : F.old k v.val ∈ S <;> simp [h]
  rw [ha]
  rw [Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_boole]
  unfold pathSelection
  apply congrArg Finset.card
  ext i
  simp


open Classical in
theorem local_slack (hk : 0 < k) (e : E) :
    ((F.a : ℤ) + k * F.b) * (F.innerSelection S e).card +
        (if F.net.src e ∈ F.oldSelection S ∨ F.net.dst e ∈ F.oldSelection S
          then (F.a : ℤ) else 0) ≤
      ((F.a : ℤ) + (k - 1) * F.b) * (F.pathSelection S e).card := by
  classical
  have h := path_slack F.a F.b hk (fun j => F.path k e j ∈ S)
  simpa only [pathInteriors, pathIncidences, path_inside, path_zero, path_last F hk,
    oldSelection, Finset.mem_filter, Finset.mem_univ, true_and,
    innerSelection, pathSelection] using h

/-- The main rooted closure theorem. All finite counts and all local path bounds
are discharged internally; the only input inequality is balance of `F`. -/
theorem Ak_balanced (hF : F.Balanced) (hk : 0 < k) : (F.Ak k).Balanced := by
  classical
  intro S hS
  have hbase := hF (F.oldSelection S) (oldSelection_nonroot hS)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset E))
    (fun e _ => local_slack (S := S) hk e)
  have hcount : (∑ e : E, if F.net.src e ∈ F.oldSelection S ∨ F.net.dst e ∈ F.oldSelection S
      then (F.a : ℤ) else 0) = (F.a : ℤ) * F.net.incident (F.oldSelection S) := by
    simp only [EdgeGraph.incident, Finset.card_filter, Nat.cast_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> simp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcount, ← Finset.mul_sum] at hsum
  rw [selection_card hS, selection_incident hS, Ak_a, Ak_b]
  push_cast
  have hkcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [hkcast]
  nlinarith

end Frame
end RootedGraph
