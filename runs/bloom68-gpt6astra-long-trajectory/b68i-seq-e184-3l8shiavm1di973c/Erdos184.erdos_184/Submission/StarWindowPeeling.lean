import Submission.StarWindowPeelingEdges

/-!
# Terminating finite trim/split preparation

A `Peeling` is an actual recursive execution on induced pieces. Low-degree
trims have priority. A split records its smaller nonempty shore and its actual
low boundary. Terminal pieces carry proved local cut tests, not a spectral
inequality. `exists_peeling` constructs such an execution for every finite
simple graph; no evenness, connectivity, or ambient helper bound is required.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators
noncomputable section

namespace StarWindow

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Finite execution, indexed by the current original-label set. -/
inductive Peeling (d a : ℝ) : Finset V → Type _
  | empty : Peeling d a ∅
  | core {U : Finset V} (h : IsCore G d a U) : Peeling d a U
  | trim {U : Finset V} (v : V) (hv : v ∈ U)
      (low : (degreeWithin G U v : ℝ) < d)
      (next : Peeling d a (U.erase v)) : Peeling d a U
  | split {U : Finset V} (S : Finset V) (hSU : S ⊆ U) (hS : S.Nonempty)
      (small : 2 * S.card ≤ U.card)
      (ready : ∀ v ∈ U, d ≤ (degreeWithin G U v : ℝ))
      (low : ((cutEdges G U S).card : ℝ) < a * (S.card : ℝ))
      (left : Peeling d a S) (right : Peeling d a (U \ S)) : Peeling d a U

/-- Termination by the strict decrease of current piece cardinality, including
both children of every nontrivial split. This is an unconditional existence theorem. -/
theorem exists_peeling (d a : ℝ) (U : Finset V) : Nonempty (Peeling G d a U) := by
  classical
  suffices h : ∀ n : ℕ, ∀ U : Finset V, U.card = n → Nonempty (Peeling G d a U) by
    exact h U.card U rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hn
    by_cases he : U = ∅
    · subst U
      exact ⟨Peeling.empty⟩
    by_cases ht : ∃ v ∈ U, (degreeWithin G U v : ℝ) < d
    · obtain ⟨v, hv, hlow⟩ := ht
      have hlt : (U.erase v).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hv
      obtain ⟨next⟩ := ih _ hlt _ rfl
      exact ⟨Peeling.trim v hv hlow next⟩
    have hmin : ∀ v ∈ U, d ≤ (degreeWithin G U v : ℝ) := by
      intro v hv
      exact le_of_not_gt fun h => ht ⟨v, hv, h⟩
    by_cases hs : ∀ S ⊆ U, 2 * S.card ≤ U.card →
        a * (S.card : ℝ) ≤ (cutEdges G U S).card
    · exact ⟨Peeling.core ⟨Finset.nonempty_iff_ne_empty.mpr he, hmin, hs⟩⟩
    · push Not at hs
      obtain ⟨S, hSU, hsmall, hlow⟩ := hs
      have hS : S.Nonempty := by
        by_contra hne
        have hz := Finset.not_nonempty_iff_eq_empty.mp hne
        subst S
        simpa [cutEdges, SimpleGraph.interedges, Rel.interedges] using hlow
      have hcardS : 0 < S.card := Finset.card_pos.mpr hS
      have hltS : S.card < n := by omega
      have hdiff := Finset.card_sdiff_add_card_eq_card hSU
      have hltR : (U \ S).card < n := by omega
      obtain ⟨left⟩ := ih _ hltS S rfl
      obtain ⟨right⟩ := ih _ hltR (U \ S) rfl
      exact ⟨Peeling.split S hSU hS hsmall hmin hlow left right⟩

namespace Peeling

variable {G} {d a : ℝ} {U : Finset V}

/-- Terminal nonempty original-label sets. -/
def cores : {U : Finset V} → Peeling G d a U → Finset (Finset V)
  | _, .empty => ∅
  | U, .core _ => {U}
  | _, .trim _ _ _ next => next.cores
  | _, .split _ _ _ _ _ _ left right => left.cores ∪ right.cores

/-- Labels trimmed exactly once during the execution. -/
def trimmed : {U : Finset V} → Peeling G d a U → Finset V
  | _, .empty => ∅
  | _, .core _ => ∅
  | _, .trim v _ _ next => insert v next.trimmed
  | _, .split _ _ _ _ _ _ left right => left.trimmed ∪ right.trimmed

/-- All original edges assigned to a splitting cut. -/
def cuts : {U : Finset V} → Peeling G d a U → Finset (Sym2 V)
  | _, .empty => ∅
  | _, .core _ => ∅
  | _, .trim _ _ _ next => next.cuts
  | U, .split S _ _ _ _ _ left right => cutEdges G U S ∪ (left.cuts ∪ right.cuts)

/-- Noncut edges are recorded at their first trimmed endpoint. The current
piece contains neither earlier trimmed labels nor labels across earlier cuts. -/
def record : {U : Finset V} → Peeling G d a U → V → Finset (Sym2 V)
  | _, .empty, _ => ∅
  | _, .core _, _ => ∅
  | U, .trim v _ _ next, x => if x = v then trimEdges G U v else next.record x
  | _, .split _ _ _ _ _ _ left right, x => left.record x ∪ right.record x

/-- Exact pre-discard surviving edge supply. -/
def kept (T : Peeling G d a U) : Finset (Sym2 V) :=
  T.cores.biUnion (internalEdges G)

/-- The original loss ledger, before any later whole-core discards. -/
def loss (T : Peeling G d a U) : Finset (Sym2 V) := internalEdges G U \ T.kept

lemma cores_valid (T : Peeling G d a U) : ∀ W ∈ T.cores, IsCore G d a W := by
  induction T with
  | empty => simp [cores]
  | core h => simpa [cores] using h
  | trim v hv low next ih => exact ih
  | split S hSU hS small ready low left right ihl ihr =>
    intro W hW
    rcases Finset.mem_union.mp hW with hW | hW
    · exact ihl W hW
    · exact ihr W hW

lemma cores_subset (T : Peeling G d a U) : ∀ W ∈ T.cores, W ⊆ U := by
  induction T with
  | empty => simp [cores]
  | core h => simp [cores]
  | trim v hv low next ih =>
    intro W hW
    exact (ih W hW).trans (Finset.erase_subset _ _)
  | split S hSU hS small ready low left right ihl ihr =>
    intro W hW
    rcases Finset.mem_union.mp hW with hW | hW
    · exact (ihl W hW).trans hSU
    · exact (ihr W hW).trans Finset.sdiff_subset

lemma trimmed_subset (T : Peeling G d a U) : T.trimmed ⊆ U := by
  induction T with
  | empty => simp [trimmed]
  | core h => simp [trimmed]
  | trim v hv low next ih =>
    exact Finset.insert_subset hv (ih.trans (Finset.erase_subset _ _))
  | split S hSU hS small ready low left right ihl ihr =>
    exact Finset.union_subset (ihl.trans hSU) (ihr.trans Finset.sdiff_subset)

lemma cuts_subset (T : Peeling G d a U) : T.cuts ⊆ internalEdges G U := by
  induction T with
  | empty => simp [cuts]
  | core h => simp [cuts]
  | trim v hv low next ih => exact ih.trans (internalEdges_mono G (Finset.erase_subset _ _))
  | split S hSU hS small ready low left right ihl ihr =>
    rw [cuts, internalEdges_split G _ _ hSU]
    exact Finset.union_subset_union (Finset.Subset.refl _) (Finset.union_subset_union ihl ihr)

lemma record_subset (T : Peeling G d a U) (x : V) : T.record x ⊆ internalEdges G U := by
  induction T with
  | empty => simp [record]
  | core h => simp [record]
  | trim v hv low next ih =>
    by_cases hx : x = v
    · simp only [record, hx, if_true]
      exact Finset.filter_subset _ _
    · simp only [record, hx, if_false]
      exact ih.trans (internalEdges_mono G (Finset.erase_subset _ _))
  | split S hSU hS small ready low left right ihl ihr =>
    exact Finset.union_subset (ihl.trans (internalEdges_mono G hSU))
      (ihr.trans (internalEdges_mono G Finset.sdiff_subset))

lemma record_empty_of_not_mem (T : Peeling G d a U) {x : V} (hx : x ∉ U) :
    T.record x = ∅ := by
  induction T with
  | empty => rfl
  | core h => rfl
  | trim v hv low next ih =>
    have hxv : x ≠ v := fun he => hx (he ▸ hv)
    simp only [record, hxv, if_false]
    exact ih (fun h => hx (Finset.mem_of_mem_erase h))
  | split S hSU hS small ready low left right ihl ihr =>
    rw [record, ihl (fun h => hx (hSU h)), ihr (fun h => hx (Finset.mem_sdiff.mp h).1)]
    simp

lemma kept_subset (T : Peeling G d a U) : T.kept ⊆ internalEdges G U := by
  intro e he
  obtain ⟨W, hW, he⟩ := Finset.mem_biUnion.mp he
  exact internalEdges_mono G (T.cores_subset W hW) he

/-- All output cores are pairwise disjoint original-label sets. -/
lemma cores_disjoint (T : Peeling G d a U) : (↑T.cores : Set (Finset V)).PairwiseDisjoint id := by
  induction T with
  | empty => simp [cores]
  | core h => simp [cores, Set.PairwiseDisjoint]
  | trim v hv low next ih => exact ih
  | split S hSU hS small ready low left right ihl ihr =>
    intro A hA B hB hne
    rcases Finset.mem_union.mp hA with hA | hA <;>
      rcases Finset.mem_union.mp hB with hB | hB
    · exact ihl hA hB hne
    · exact Finset.disjoint_left.mpr fun x hxA hxB =>
        (Finset.mem_sdiff.mp (right.cores_subset B hB hxB)).2 (left.cores_subset A hA hxA)
    · exact Finset.disjoint_left.mpr fun x hxA hxB =>
        (Finset.mem_sdiff.mp (right.cores_subset A hA hxA)).2 (left.cores_subset B hB hxB)
    · exact ihr hA hB hne

lemma labels_partition (T : Peeling G d a U) : T.trimmed ∪ T.cores.biUnion id = U := by
  induction T with
  | empty => simp [trimmed, cores]
  | core h => simp [trimmed, cores]
  | @trim U v hv low next ih =>
    change insert v next.trimmed ∪ next.cores.biUnion id = U
    rw [Finset.insert_union, ih, Finset.insert_erase hv]
  | @split U S hSU hS small ready low left right ihl ihr =>
    simp only [trimmed, cores, Finset.union_biUnion]
    calc
      (left.trimmed ∪ right.trimmed) ∪ (left.cores.biUnion id ∪ right.cores.biUnion id) =
          (left.trimmed ∪ left.cores.biUnion id) ∪ (right.trimmed ∪ right.cores.biUnion id) := by
        ext x; simp only [Finset.mem_union]; tauto
      _ = U := by rw [ihl, ihr, Finset.union_sdiff_of_subset hSU]

lemma trimmed_disjoint_cores (T : Peeling G d a U) :
    Disjoint T.trimmed (T.cores.biUnion id) := by
  induction T with
  | empty => simp [trimmed]
  | core h => simp [trimmed]
  | trim v hv low next ih =>
    simp only [trimmed, cores, Finset.disjoint_insert_left]
    refine ⟨?_, ih⟩
    intro he
    obtain ⟨W, hW, hvW⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_erase.mp (next.cores_subset W hW hvW)).1 rfl
  | split S hSU hS small ready low left right ihl ihr =>
    simp only [trimmed, cores, Finset.union_biUnion, Finset.disjoint_union_left,
      Finset.disjoint_union_right]
    refine ⟨⟨ihl, ?_⟩, ⟨?_, ihr⟩⟩
    · apply Finset.disjoint_left.mpr
      intro x hx he
      obtain ⟨W, hW, hxW⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_sdiff.mp (right.trimmed_subset hx)).2 (left.cores_subset W hW hxW)
    · apply Finset.disjoint_left.mpr
      intro x hx he
      obtain ⟨W, hW, hxW⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_sdiff.mp (right.cores_subset W hW hxW)).2 (left.trimmed_subset hx)

lemma sum_core_card_le (T : Peeling G d a U) : (∑ W ∈ T.cores, W.card) ≤ U.card := by
  change (∑ W ∈ T.cores, (id W).card) ≤ U.card
  rw [← Finset.card_biUnion T.cores_disjoint]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨W, hW, hxW⟩ := Finset.mem_biUnion.mp hx
  exact T.cores_subset W hW hxW

end Peeling
end StarWindow
