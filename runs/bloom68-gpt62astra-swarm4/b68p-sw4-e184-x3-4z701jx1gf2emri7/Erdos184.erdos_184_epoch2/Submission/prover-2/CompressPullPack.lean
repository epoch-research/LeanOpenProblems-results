import Submission.CompressPullCycle

/-! Turn the final all-real simple circuits back into the canonical packing. -/

namespace Erdos184.Local
variable {V I : Type*}

/-- The two descriptions of the full vertex list of a chain coincide. -/
theorem Chain.sources_append_end {x z : V} {c : List (Arc V I)} (h : Chain x c z) :
    c.map Arc.src ++ [z] = x :: c.map Arc.dst := by
  induction h with
  | nil => rfl
  | cons a hx _ ih => simp [ih,hx]

/-- Zipping the sources of a closed chain with their cyclic successors recovers
its actual edge traversal, in order. No assumption about marks is needed. -/
theorem Circuit.cycEdges_src {c : List (Arc V I)} (h : Circuit c) :
    cycEdges (c.map Arc.src) = c.map Arc.edge := by
  obtain ⟨x,hx⟩ := h.2.1
  have rot : (c.map Arc.src).rotate 1 = c.map Arc.dst := by
    cases c with
    | nil => rfl
    | cons a t =>
      have ⟨ha,ht⟩ := List.cons.inj hx.sources_append_end
      simpa [ha] using ht
  rw [cycEdges,rot]
  clear rot h hx
  induction c with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- A monogon would be a loop; a digon would use the same unordered edge twice. -/
theorem Circuit.three_le_length {c : List (Arc V I)} (h : Circuit c)
    (loop : ∀ a ∈ c, a.src ≠ a.dst) (nodup : (c.map Arc.edge).Nodup) : 3 ≤ c.length := by
  obtain ⟨ne,⟨x,hx⟩,_⟩ := h
  cases c with
  | nil => contradiction
  | cons a t =>
    cases t with
    | nil =>
      have eq : a.src = x ∧ x = a.dst := by simpa using hx.sources_append_end
      exact False.elim (loop _ (.head _) (eq.1.trans eq.2))
    | cons b t =>
      cases t with
      | nil =>
        have eq : a.src = x ∧ b.src = a.dst ∧ x = b.dst := by simpa using hx.sources_append_end
        have same : a.edge = b.edge := Sym2.eq_iff.mpr (.inr ⟨eq.1.trans eq.2.2,eq.2.1.symm⟩)
        simp [same] at nodup
      | cons d t => simp

/-- Normalization at the end of routing. `partition` implies global edge
nodup (including disjointness from `singles`). It is stated using the same real
filter as the pullback; `real` ensures that no virtual arc is discarded here. -/
def packingOfCircuits {E : Edges V} (cs : List (List (Arc V I))) (singles : Edges V)
    (loop : Loopless E) (circuits : ∀ c ∈ cs, Circuit c)
    (real : ∀ a ∈ cs.flatten, a.mark = none)
    (partition : ((realTokens cs.flatten).map Arc.edge : Multiset _) + singles.val = E.val) :
    Packing E := by
  have unmark : realTokens cs.flatten = cs.flatten :=
    List.filter_eq_self.mpr fun a h => by simp [real a h]
  rw [unmark] at partition
  have le : (cs.flatten.map Arc.edge : Multiset _) ≤ E.val :=
    partition ▸ Multiset.le_add_right _ _
  have nd : (cs.flatten.map Arc.edge).Nodup := Multiset.coe_nodup.mp (Multiset.nodup_of_le le E.nodup)
  refine ⟨cs.map (List.map Arc.src), singles, ?_, ?_⟩
  · intro vs hv
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    have sc := List.sublist_flatten_of_mem hc
    refine ⟨(circuits c hc).2.2, (List.length_map _).symm ▸ (circuits c hc).three_le_length ?_
      ((sc.map Arc.edge).nodup nd)⟩
    intro a ha heq
    have he : a.edge ∈ E := Multiset.mem_of_le le
      (Multiset.mem_coe.mpr <| List.mem_map_of_mem (sc.subset ha))
    exact loop a.src (by simpa [Arc.edge,← heq] using he)
  · have eq : (cs.map (List.map Arc.src)).flatMap cycEdges = cs.flatten.map Arc.edge := by
      rw [List.flatMap_map, List.map_flatten]
      exact List.flatMap_congr fun c hc => (circuits c hc).cycEdges_src
    rwa [eq]

/-- Variant that only assumes a globally edge-nodup family lying in `E`.
Every unused edge of `E` becomes a singleton; no partition equation is required
from the caller. If the singleton set is already specified, use `packingOfCircuits`. -/
noncomputable def packingOfNodupCircuits {E : Edges V} (cs : List (List (Arc V I)))
    (loop : Loopless E) (circuits : ∀ c ∈ cs, Circuit c)
    (real : ∀ a ∈ cs.flatten, a.mark = none) (edges : ∀ a ∈ cs.flatten, a.edge ∈ E)
    (nd : (cs.flatten.map Arc.edge).Nodup) : Packing E := by
  classical
  let A := (cs.flatten.map Arc.edge).toFinset
  have valA : A.val = (cs.flatten.map Arc.edge : Multiset _) := by
    rw [List.toFinset_val, List.dedup_eq_self.mpr nd]
  have sub : A ⊆ E := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact edges a ha
  apply packingOfCircuits cs (E \ A) loop circuits real
  have unmark : realTokens cs.flatten = cs.flatten :=
    List.filter_eq_self.mpr fun a h => by simp [real a h]
  rw [unmark, ← valA, Finset.sdiff_val, add_comm]
  exact tsub_add_cancel_of_le (Finset.val_le_iff.mpr sub)

end Erdos184.Local
