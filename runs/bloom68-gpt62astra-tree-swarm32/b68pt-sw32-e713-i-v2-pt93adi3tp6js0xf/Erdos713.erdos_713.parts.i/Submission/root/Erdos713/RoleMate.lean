import FormalConjecturesUtil

/-! # Selecting a fresh, reroutable controller mate -/

namespace E713.RoleMate
open Finset SimpleGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

open scoped Classical in
/-- Select a controller mate when only budgeted numbers of candidates are unsafe, initially
incompatible, adjacent to a used label, or themselves reserved. Candidate set `N` may be a
proper subneighborhood (e.g., the image of the current dense subgraph). -/
theorem exists_good_mate (a : V) (N S U : Finset V) (ok safe : V → Prop) (b₀ b₁ : ℕ)
    (hN : N ⊆ G.neighborFinset a)
    (hbad : (N.filter (fun z ↦ ¬ok z)).card ≤ b₀) (hunsafe : (N.filter (fun z ↦ ¬safe z)).card ≤ b₁)
    (hsize : b₀ + b₁ + (∑ w ∈ S, ((G.neighborFinset a) ∩ (G.neighborFinset w)).card) + U.card < N.card) :
    ∃ z ∈ N, z ∉ U ∧ ok z ∧ safe z ∧ ∀ w ∈ S, ¬ G.Adj z w := by
  classical
  let B₀ := N.filter fun z ↦ ¬ok z
  let B₁ := N.filter fun z ↦ ¬safe z
  let C := S.biUnion fun w ↦ G.neighborFinset a ∩ G.neighborFinset w
  let X := B₀ ∪ B₁ ∪ C ∪ U
  have hc : C.card ≤ ∑ w ∈ S, ((G.neighborFinset a) ∩ (G.neighborFinset w)).card := card_biUnion_le
  have hx : X.card < N.card := calc
    _ ≤ (B₀ ∪ B₁ ∪ C).card + U.card := card_union_le _ _
    _ ≤ ((B₀ ∪ B₁).card + C.card) + U.card := by gcongr; exact card_union_le _ _
    _ ≤ (b₀ + b₁ + (∑ w ∈ S, ((G.neighborFinset a) ∩ (G.neighborFinset w)).card)) + U.card := by
      gcongr
      exact (card_union_le _ _).trans (add_le_add hbad hunsafe)
    _ < N.card := hsize
  have hns : ¬ N ⊆ X := fun hs ↦ hx.not_ge (card_le_card hs)
  obtain ⟨z, hzN, hzX⟩ := not_subset.mp hns
  have hz : ((z ∉ B₀ ∧ z ∉ B₁) ∧ z ∉ C) ∧ z ∉ U := by simpa only [X,mem_union,not_or] using hzX
  refine ⟨z,hzN,hz.2,?_,?_,?_⟩
  · simpa [B₀,hzN] using hz.1.1.1
  · simpa [B₁,hzN] using hz.1.1.2
  · intro w hw hzw; exact hz.1.2 (mem_biUnion.mpr ⟨w, hw, mem_inter.mpr
      ⟨hN hzN, (G.mem_neighborFinset w z).mpr hzw.symm⟩⟩)

open scoped Classical in
/-- Variant for scheduling: the mate itself avoids previously committed marks as well as core
labels. The far test still refers just to marks; its cost is the total codegree at the role. -/
theorem exists_fresh_reroutable (a : V) (N S U : Finset V) (ok safe : V → Prop) (b₀ b₁ : ℕ)
    (hN : N ⊆ G.neighborFinset a)
    (hbad : (N.filter (fun z ↦ ¬ok z)).card ≤ b₀) (hunsafe : (N.filter (fun z ↦ ¬safe z)).card ≤ b₁)
    (hsize : b₀ + b₁ + (∑ w ∈ S, ((G.neighborFinset a) ∩ (G.neighborFinset w)).card) + U.card + S.card < N.card) :
    ∃ z ∈ N, z ∉ U ∧ z ∉ S ∧ ok z ∧ safe z ∧ ∀ w ∈ S, ¬G.Adj z w := by
  classical
  obtain ⟨z, hz, hzs, hrest⟩ := exists_good_mate G a N S (U ∪ S) ok safe b₀ b₁ hN hbad hunsafe <| by
    have := card_union_le U S; omega
  exact ⟨z, hz, (not_or.mp (fun h ↦ hzs (mem_union.mpr h))).1,
    (not_or.mp (fun h ↦ hzs (mem_union.mpr h))).2, hrest⟩

omit [Fintype V] in
open scoped Classical in
/-- A union budget for the original candidate pool: if the mark list of a candidate intersects
any forbidden block, it counts in the sum of the individual (role-pair) losses. -/
theorem card_bad_lists_le {I W : Type*} (N : Finset V) (mark : V → Finset W)
    (idx : Finset I) (T : I → Finset W) :
    (N.filter fun z ↦ ¬ Disjoint (mark z) (idx.biUnion T)).card ≤
      ∑ i ∈ idx, (N.filter fun z ↦ ¬ Disjoint (mark z) (T i)).card := by
  classical
  apply (card_le_card ?_).trans (card_biUnion_le (s := idx)
    (t := fun i ↦ N.filter fun z ↦ ¬ Disjoint (mark z) (T i)))
  rintro z hz
  obtain ⟨hzN, hzbad⟩ := mem_filter.mp hz
  obtain ⟨w, hwm, hwT⟩ := not_disjoint_iff.mp hzbad
  obtain ⟨i, hi, hwTi⟩ := mem_biUnion.mp hwT
  exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hzN, not_disjoint_iff.mpr ⟨w,hwm,hwTi⟩⟩⟩

end E713.RoleMate
