import Submission.Rigidity713.DenseCounts

/-! # Constructing the clean chart without restricting the pencils -/

open Finset SimpleGraph
open scoped Classical

namespace Rigidity713.Dense

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (a : Fin 3 ↪ V)

/-- Remove the center and its neighbors, the neighbors of each anchor, and
the omitted joins of each anchor (including the anchor itself). -/
noncomputable def forbidden : Finset V :=
  insert o (G.neighborFinset o) ∪
    univ.biUnion fun i => G.neighborFinset (a i) ∪ omitted G (a i)

private theorem available {u : V} (hu : u ∈ (forbidden G o a)ᶜ) :
    u ≠ o ∧ ¬ G.Adj u o ∧ ∀ i, ¬ G.Adj (a i) u ∧ u ∉ omitted G (a i) := by
  have h := mem_compl.mp hu
  have ho : u ∉ insert o (G.neighborFinset o) := fun h' => h (mem_union_left _ h')
  refine ⟨fun e => ho (mem_insert.mpr (.inl e)), ?_, fun i => ?_⟩
  · exact fun e => ho (mem_insert.mpr (.inr ((G.mem_neighborFinset _ _).mpr e.symm)))
  · have hi : u ∉ G.neighborFinset (a i) ∪ omitted G (a i) := fun h' =>
      h (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, h'⟩))
    exact ⟨fun e => hi (mem_union_left _ ((G.mem_neighborFinset _ _).mpr e)),
      fun e => hi (mem_union_right _ e)⟩

/-- Keep every permissible affine point. The bound on pencil sizes is used
as is: there is no deletion or relabeling of lines in this construction. -/
noncomputable def chartOfFlags {q : ℕ} (hf : ∀ i, G.Adj (a i) o) (hd : ∀ i, G.degree (a i) ≤ q) :
    Chart G q where
  o := o
  a := a
  flags := hf
  bound := hd
  T := (forbidden G o a)ᶜ
  clean := by
    intro u hu
    obtain ⟨huo, _, hi⟩ := available G o a hu
    exact ⟨huo, fun i => ⟨(notMem_omitted G (hi i).2).1, (hi i).1⟩⟩
  joins := by
    intro u hu i
    obtain ⟨_, huo, hi⟩ := available G o a hu
    obtain ⟨l, hal, hul⟩ := (notMem_omitted G (hi i).2).2
    exact ⟨l, hal, hul, fun e => huo (e ▸ hul)⟩

/-- Union bound on all the points removed when making the chart. -/
theorem card_le_chart_add_losses {q : ℕ} (hf : ∀ i, G.Adj (a i) o)
    (hd : ∀ i, G.degree (a i) ≤ q) :
    Fintype.card V ≤ (chartOfFlags G o a hf hd).T.card + (G.degree o + 1) +
      ∑ i, (G.degree (a i) + (omitted G (a i)).card) := by
  let block := fun i => G.neighborFinset (a i) ∪ omitted G (a i)
  have hblock : (univ.biUnion block).card ≤ ∑ i, (G.degree (a i) + (omitted G (a i)).card) :=
    card_biUnion_le.trans <| sum_le_sum fun i _ => by
      simpa only [G.card_neighborFinset_eq_degree] using
        card_union_le (G.neighborFinset (a i)) (omitted G (a i))
  have hins : (insert o (G.neighborFinset o)).card ≤ G.degree o + 1 := by
    simpa only [G.card_neighborFinset_eq_degree] using card_insert_le o (G.neighborFinset o)
  have hb : (forbidden G o a).card ≤ G.degree o + 1 +
      ∑ i, (G.degree (a i) + (omitted G (a i)).card) :=
    (card_union_le _ _).trans (add_le_add hins hblock)
  change _ ≤ (forbidden G o a)ᶜ.card + _ + _
  have := card_compl_add_card (forbidden G o a)
  omega

end Rigidity713.Dense
