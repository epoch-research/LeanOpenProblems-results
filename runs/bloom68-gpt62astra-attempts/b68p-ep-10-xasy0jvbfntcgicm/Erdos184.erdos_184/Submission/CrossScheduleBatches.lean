import Submission.CrossScheduleColors

/-! Refine each matching by its ordered pair of blocks and by a row of
source vertices. The column of the source is injective on each fiber. -/

open SimpleGraph Finset Function
namespace EGSolve.Pool.CrossSchedule

variable {V : Type*} {G : SimpleGraph V} {T : Finset V} {P : Finset (Finset V)}

open Classical in
/-- The information about a partition of physical edges needed to buy it. -/
structure Batching (H : SimpleGraph V) (P : Finset (Finset V)) (cap : ℕ) (J : Type*) where
  label : H.edgeSet → J
  fits : ∀ j, Nat.card {e // label e = j} ≤ cap
  blocks : ∀ j, ∃ B ∈ P, ∃ C ∈ P, ∀ e, label e = j → src e ∈ B ∧ dst e ∈ C
  matching : ∀ ⦃e f⦄, e ≠ f → label e = label f → Disjoint ({src e, dst e} : Finset V) {src f, dst f}

/-- Even an empty fiber has its two prescribed blocks. If `P` itself is
empty, the index type is empty as well. -/
abbrev Classes (P : Finset (Finset V)) (Δ rows : ℕ) := (P × P) × Fin (2*Δ + 1) × Fin rows

variable [Fintype V]

open Classical in
/-- Place all vertices in a `rows × cap` rectangle. In any matching, at
most one edge has a given source, so each row contains at most `cap` edges
of the matching, also after restriction to a block pair. -/
theorem batches {Δ rows cap : ℕ} (hΔ : (across G T P).maxDegree ≤ Δ)
    (space : Fintype.card V ≤ rows * cap) :
    Nonempty (Batching (across G T P) P cap (Classes P Δ rows)) := by
  classical
  let H := across G T P
  obtain ⟨color, separated⟩ := matching_colors H hΔ
  have locations (e : H.edgeSet) : ∃ bc : P × P, src e ∈ bc.1.val ∧ dst e ∈ bc.2.val := by
    obtain ⟨B, hB, C, hC, _, hx, hy⟩ := (ends_adj e).1.2
    exact ⟨(⟨B, hB⟩, ⟨C, hC⟩), hx, hy⟩
  choose bc loc using locations
  obtain ⟨slot⟩ : Nonempty (V ↪ Fin rows × Fin cap) := Embedding.nonempty_of_card_le (by simpa using space)
  let label (e : H.edgeSet) : Classes P Δ rows := (bc e, color e, (slot (src e)).1)
  have matching {e f : H.edgeSet} (hne : e ≠ f) (heq : label e = label f) :
      Disjoint ({src e, dst e} : Finset V) {src f, dst f} :=
    separated hne (congrArg (fun j : Classes P Δ rows => j.2.1) heq)
  refine ⟨⟨label, ?_, ?_, fun {_ _} => matching⟩⟩
  · intro j
    let col (a : {e // label e = j}) := (slot (src a.val)).2
    have inj : Injective col := by
      intro a b hab
      have same : label a.val = label b.val := a.prop.trans b.prop.symm
      have row := congrArg (fun k : Classes P Δ rows => k.2.2) same
      have hs : src a.val = src b.val := slot.injective (Prod.ext row hab)
      apply Subtype.ext
      by_contra hn
      exact Finset.disjoint_left.mp (matching hn same) (mem_insert_self ..) (by rw [hs]; simp)
    simpa using Nat.card_le_card_of_injective col inj
  · intro j
    refine ⟨j.1.1.val, j.1.1.prop, j.1.2.val, j.1.2.prop, ?_⟩
    intro e he
    have hb : bc e = j.1 := congrArg Prod.fst he
    rw [← hb]
    exact loc e

end EGSolve.Pool.CrossSchedule
