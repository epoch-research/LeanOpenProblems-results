import Submission.NonFano.Gadget

/-! # Lifting a pattern copy to a gadget copy

The base indices of the pattern are reserved for the branches, line centers, and
cross witnesses. All remaining roles are placed at distinct unused neighbors of
one semantic point each. No common-neighbor condition on the host is needed.
-/

namespace NonFano.Gadget
open SimpleGraph Function

/-- Greedily choose distinct representatives, avoiding `used`. Choosing the
first representative adds one forbidden vertex but leaves one fewer request. -/
private theorem greedyFin {V : Type*} (n : ℕ) (used : Finset V) (N : Fin n → Finset V)
    (h : ∀ i, used.card + n ≤ (N i).card) :
    ∃ g : Fin n ↪ V, ∀ i, g i ∈ N i ∧ g i ∉ used := by
  classical
  induction n generalizing used with
  | zero => exact ⟨Embedding.ofIsEmpty, fun i => i.elim0⟩
  | succ n ih =>
    have hlt : used.card < (N 0).card := by have := h 0; omega
    obtain ⟨v, hv, hvs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨f, hf⟩ := ih (insert v used) (fun i => N i.succ) (by
      intro i
      rw [Finset.card_insert_of_notMem hvs]
      have := h i.succ
      omega)
    have hvr : v ∉ Set.range f := by
      rintro ⟨i, rfl⟩
      exact (hf i).2 (Finset.mem_insert_self _ _)
    refine ⟨Fin.Embedding.cons f hvr, Fin.cases ?_ (fun i => ?_)⟩
    · exact ⟨hv, hvs⟩
    · exact ⟨(hf i).1, fun hm => (hf i).2 (Finset.mem_insert_of_mem hm)⟩

private theorem greedy {I V : Type*} [Fintype I] (used : Finset V) (N : I → Finset V)
    (h : ∀ i, used.card + Fintype.card I ≤ (N i).card) :
    ∃ g : I ↪ V, ∀ i, g i ∈ N i ∧ g i ∉ used := by
  let e := Fintype.equivFin I
  obtain ⟨f, hf⟩ := greedyFin _ used (fun j => N (e.symm j)) (fun j => h (e.symm j))
  refine ⟨e.toEmbedding.trans f, fun i => ?_⟩
  simpa using hf (e i)

/-- `some k` specifies a base index of the pattern; `none` requests a fresh one. -/
private def reserved : Vertex → Option (P ⊕ L)
  | .inl x => some (.inl (owner x))
  | .inr (.inl (.line l)) | .inr (.inr ⟨.cross l, _⟩) => some (.inr l)
  | _ => none

private abbrev Fresh := {v : Vertex // reserved v = none}
private abbrev Site := (P ⊕ L) ⊕ Fresh

/-- Both endpoints of a fresh private role belong to its start point. -/
private def freshPoint : Fresh → P
  | ⟨.inr (.inl (.atom p _)), _⟩ => p
  | ⟨.inr (.inr ⟨d, _⟩), _⟩ => owner d.start

set_option maxRecDepth 4096 in
private lemma fresh_count : Fintype.card Fresh = 540 := by decide

set_option maxRecDepth 4096 in
/-- Count the fibers in the fixed gadget: at most six alias leaves plus three
flags at a point, and one center plus five cross witnesses at a line. -/
private lemma reserved_count (k : P ⊕ L) :
    Fintype.card {v : Vertex // reserved v = some k} ≤ k.elim (fun _ => 9) (fun _ => 6) := by
  decide +revert

private noncomputable def slots (k : P ⊕ L) : {v : Vertex // reserved v = some k} ↪ Fin 9 :=
  Classical.choice (Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]
    exact (reserved_count k).trans (by cases k <;> simp)))

/-- Distinguish roles in a reserved fiber by their slot; fresh roles have
individual sites and can all use slot zero. -/
private noncomputable def packed (v : Vertex) : Site × Fin 9 :=
  match h : reserved v with
  | some k => (.inl k, slots k ⟨v, h⟩)
  | none => (.inr ⟨v, h⟩, 0)

private lemma packed_injective : Injective packed := by
  intro u v h
  unfold packed at h
  split at h <;> split at h
  · rename_i k hu l hv
    have hkl : k = l := Sum.inl.inj (congrArg Prod.fst h)
    subst l
    exact congrArg Subtype.val ((slots k).injective (congrArg Prod.snd h))
  · exact (Sum.inl_ne_inr (congrArg Prod.fst h)).elim
  · exact (Sum.inr_ne_inl (congrArg Prod.fst h)).elim
  · exact congrArg Subtype.val (Sum.inr.inj (congrArg Prod.fst h))

private lemma point_incident (p : P) : ∃ l : L, flag p l := by decide +revert

open scoped Classical in
/-- In any finite host with minimum positive degree at least `555`, a copy of the
pattern lifts to a copy of the gadget in the nine-fold clone. The bound pays for
15 reserved base vertices and 540 fresh representatives. -/
theorem contained_clone_of_pattern {V : Type*} [Fintype V] (Q : SimpleGraph V)
    (hdeg : ∀ v, 0 < Q.degree v → 555 ≤ Q.degree v) (hcopy : pattern ⊑ Q) :
    graph ⊑ clone Q 9 := by
  classical
  obtain ⟨c⟩ := hcopy
  have hflag (p : P) (l : L) (h : flag p l) : Q.Adj (c (.inl p)) (c (.inr l)) :=
    c.toHom.map_rel' (show pattern.Adj (.inl p) (.inr l) from h)
  have hpoint (p : P) : 555 ≤ Q.degree (c (.inl p)) := by
    obtain ⟨l, hl⟩ := point_incident p
    exact hdeg _ (hflag p l hl).degree_pos_left
  let used := (Finset.univ : Finset (P ⊕ L)).map c.toEmbedding
  obtain ⟨g, hg⟩ := greedy used (fun r : Fresh => Q.neighborFinset (c (.inl (freshPoint r)))) (by
    intro r
    calc used.card + Fintype.card Fresh = 555 := by simp [used, fresh_count, P, L]
         _ ≤ _ := hpoint (freshPoint r))
  have hadj (r : Fresh) : Q.Adj (c (.inl (freshPoint r))) (g r) :=
    (Q.mem_neighborFinset _ _).1 (hg r).1
  let base : Site ↪ V := ⟨Sum.elim c.toEmbedding g,
    c.injective.sumElim g.injective (by
      intro k r h
      exact (hg r).2 (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, h⟩))⟩
  let f : Vertex ↪ V × Fin 9 := (⟨packed, packed_injective⟩ : Vertex ↪ Site × Fin 9).trans
    (base.prodMap (Function.Embedding.refl _))
  apply copy_of_labels _ f
  · intro x
    cases x with
    | red p i => exact hadj ⟨center (.atom p i), rfl⟩
    | blue p i _ => exact hadj ⟨center (.atom p i), rfl⟩
    | flag a => exact hflag _ _ a.property
  · intro d j
    cases d with
    | «alias» p a b t =>
      have ha := hadj ⟨priv (.alias p a b t) j, rfl⟩
      exact ⟨ha, ha⟩
    | tie a i =>
      have ha := hadj ⟨priv (.tie a i) j, rfl⟩
      exact ⟨ha, ha⟩
    | cross l => exact ⟨hflag _ _ (leftFlag l), hflag _ _ (rightFlag l)⟩

end NonFano.Gadget
