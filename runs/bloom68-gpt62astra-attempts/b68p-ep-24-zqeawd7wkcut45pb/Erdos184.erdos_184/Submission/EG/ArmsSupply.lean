import Submission.EG.ArmsGreedy
import Submission.EG.ArmsBudget

/-! # Usable spare arms on the full slot domain -/
namespace EG.Arms

/-- The port function is total for convenience; only `slots S U` are used.
`picks.unique_edge` is injectivity on this whole domain, not per color. -/
structure Supply (E : Edges) (S : VSet) (U : Fin 3 → VSet) where
  port : Slot → ℕ
  cap : ℕ
  picks : Picks E U (slots S U) port cap
  small : (cap : ℝ) + 6 ≤ portCap S.card

namespace Supply
variable {E : Edges} {S : VSet} {U : Fin 3 → VSet} (a : Supply E S U)

/-- Curried access to the two spare ports. -/
abbrev z (i : Fin 3) (v : ℕ) (b : Fin 2) := a.port (i,v,b)

/-- All reserved arms and no other edges. -/
def edges : Edges := (slots S U).image (armEdge a.port)

theorem z_neighbor {i v} (hv : v ∈ S \ U i) (b : Fin 2) : a.z i v b ∈ nbr E v (U i) :=
  a.picks.neighbor (i,v,b) (mem_slots.mpr hv)

theorem z_mem {i v} (hv : v ∈ S \ U i) (b : Fin 2) : a.z i v b ∈ U i :=
  (Finset.mem_filter.mp (a.z_neighbor hv b)).1

theorem edge_mem {i v} (hv : v ∈ S \ U i) (b : Fin 2) : s(v,a.z i v b) ∈ a.edges :=
  Finset.mem_image_of_mem (armEdge a.port) ((mem_slots (t := (i,v,b))).mpr hv)

theorem edges_subset : a.edges ⊆ E := Finset.image_subset_iff.mpr fun t ht =>
  (Finset.mem_filter.mp (a.picks.neighbor t ht)).2

theorem z_injective {i v} (hv : v ∈ S \ U i) : Function.Injective (a.z i v) := by
  intro b c h
  exact congrArg (fun t : Slot => t.2.2) (a.picks.unique_edge
    ((mem_slots (t := (i,v,b))).mpr hv) ((mem_slots (t := (i,v,c))).mpr hv) (congrArg (fun w => s(v,w)) h))

theorem two_distinct {i v} (hv : v ∈ S \ U i) : a.z i v 0 ≠ a.z i v 1 :=
  (a.z_injective hv).ne (by decide)

theorem card_edges : a.edges.card = (slots S U).card := Finset.card_image_of_injOn a.picks.unique_edge

theorem card_edges_le : a.edges.card ≤ 6*S.card := a.card_edges.le.trans (card_slots_le S U)

/-- Count occurrences, not just distinct ports and not just choices of one color. -/
theorem load_le (v : ℕ) : (portLoad (slots S U) a.port v : ℝ) ≤ portCap S.card := by
  have h : (portLoad (slots S U) a.port v : ℝ) ≤ a.cap := by exact_mod_cast a.picks.load v
  linarith only [h, a.small]

theorem load_le_route (v : ℕ) : (portLoad (slots S U) a.port v : ℝ) ≤ Reservoir.loadCap S.card :=
  (a.load_le v).trans (portCap_le_loadCap _)

/-- Load in the exact filter format of `Reservoir.Good.route_finset`. Each
request lists its two arm slots; different requests need disjoint *slots*,
not disjoint ports. A request with equal ports is charged only once. -/
theorem request_load_le_route {ι : Type*} (I : Finset ι) (l r : ι → Slot)
    (active : ∀ j ∈ I, l j ∈ slots S U ∧ r j ∈ slots S U)
    (separate : (I : Set ι).PairwiseDisjoint (fun j => ({l j,r j} : Finset Slot))) (v : ℕ) :
    ((I.filter fun j => v = a.port (l j) ∨ v = a.port (r j)).card : ℝ) ≤ Reservoir.loadCap S.card := by
  classical
  let J := I.filter fun j => v = a.port (l j) ∨ v = a.port (r j)
  let hit (j : ι) := if v = a.port (l j) then l j else r j
  have used (j) : hit j ∈ ({l j,r j} : Finset Slot) := by
    by_cases h : v = a.port (l j) <;> simp [hit,h]
  have count : J.card ≤ portLoad (slots S U) a.port v := by
    apply Finset.card_le_card_of_injOn hit
    · intro j hj
      obtain ⟨hjI, hv⟩ := Finset.mem_filter.mp hj
      by_cases hl : v = a.port (l j)
      · rw [show hit j = l j from if_pos hl]
        exact Finset.mem_filter.mpr ⟨(active j hjI).1, hl.symm⟩
      · rw [show hit j = r j from if_neg hl]
        exact Finset.mem_filter.mpr ⟨(active j hjI).2, (hv.resolve_left hl).symm⟩
    · intro j hj k hk he
      by_contra hne
      exact Finset.disjoint_left.mp (separate (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1 hne)
        (used j) (he.symm ▸ used k)
  exact (Nat.cast_le.mpr count).trans (a.load_le_route v)

/-- Even counting *both* incoming and outgoing arms at `v` fits in `n^.53`. -/
theorem incident_le (v : ℕ) : ((a.edges.filter (v ∈ ·)).card : ℝ) ≤ portCap S.card := by
  let I := slots S U
  have hf : (I.filter fun t => v ∈ armEdge a.port t) =
      (I.filter fun t => t.source = v) ∪ (I.filter fun t => a.port t = v) := by
    ext t; simp [armEdge, eq_comm (a := v), and_or_left]
  have hc : (a.edges.filter (v ∈ ·)).card ≤ a.cap + 6 := by
    rw [edges, Finset.filter_image]
    apply Finset.card_image_le.trans
    change (I.filter fun t => v ∈ armEdge a.port t).card ≤ a.cap + 6
    rw [hf]
    apply (Finset.card_union_le ..).trans
    rw [Nat.add_comm a.cap]
    exact Nat.add_le_add (card_source_le I v) (a.picks.load v)
  have hc' : ((a.edges.filter (v ∈ ·)).card : ℝ) ≤ (a.cap : ℝ) + 6 := by exact_mod_cast hc
  exact hc'.trans a.small

end Supply
end EG.Arms
