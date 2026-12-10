import Submission.NonFano.TwinQuotEdges
import Submission.NonFano.TwinQuotExcess
import Submission.NonFano.TwinPick

/-!
# Finite quantitative extraction of the nine-clone quotient

`extract` returns the canonical graph on the deduplicated classes, with a
balanced clone copy, an edge bound, and transfer of ordered codegree excess.
`exists_fin` relabels this very graph on `Fin s`. Neither statement requires
that `T` be nonempty, that the discarded vertices be isolated in `G`, or that
the neighborhoods inside a class agree exactly.
-/

namespace NonFano.TwinQuotient

open Finset SimpleGraph
open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Direct adapter from the selection produced by `NonFano.TwinPick.select`. -/
theorem NinePartition.ofSelection {G : SimpleGraph V} [DecidableRel G.Adj] {d u : ℝ}
    {X T : Finset V} {S : V → Finset V} (h : TwinPick.IsTwinSelection G d u X S T) :
    NinePartition T S := ⟨h.mem_block, h.block_card, h.block_subset, h.agree⟩

omit [Fintype V] in
/-- The copy uses exactly the surviving vertices. -/
theorem NinePartition.range_copy {T : Finset V} {S : V → Finset V} (p : NinePartition T S)
    (G : SimpleGraph V) : Set.range (p.copy G) = (T : Set V) := by
  ext w
  constructor
  · rintro ⟨a,rfl⟩
    exact (p.labels a).property
  · intro hw
    obtain ⟨a,ha⟩ := p.labels.surjective ⟨w,hw⟩
    exact ⟨a, congrArg Subtype.val ha⟩

/-- Natural error budgets; `n` is the number of ambient vertices. For the
slightly sharper version with `T.card` in both survivor terms see `edge_bound`. -/
theorem extract (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (S : V → Finset V)
    (p : NinePartition T S) (D d0 : ℕ) (hD : ∀ w, G.degree w ≤ D)
    (hδ : ∀ w ∈ T, ∀ z ∈ S w, ((G.neighborFinset w) ∆ (G.neighborFinset z)).card ≤ d0) :
    let Q := quotient G T S
    let n := Fintype.card V
    clone Q 9 ⊑ G ∧ 9 * Fintype.card (Class T S) = T.card ∧
    G.edgeFinset.card ≤ 81 * Q.edgeFinset.card + (univ \ T).card * D + 9 * n + 729 * n * d0 ∧
    9 ^ 3 * excess Q 1 ≤ excess G 9 := by
  refine ⟨p.clone_contained G, p.nine_mul_card, (edge_bound G p D d0 hD hδ).trans ?_,
    excess_le_of_clone_contained (p.clone_contained G) 1⟩
  gcongr <;> exact T.card_le_univ

/-- Real absolute degree and symmetric-difference budgets. In particular one
can use `d0 = 4*u*d` and `h.symmDiff_le` directly after `TwinPick.select`. -/
theorem extract_real (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (S : V → Finset V)
    (p : NinePartition T S) (D d0 : ℝ) (hD₀ : 0 ≤ D) (hδ₀ : 0 ≤ d0)
    (hD : ∀ w, (G.degree w : ℝ) ≤ D)
    (hδ : ∀ w ∈ T, ∀ z ∈ S w, (((G.neighborFinset w) ∆ (G.neighborFinset z)).card : ℝ) ≤ d0) :
    let Q := quotient G T S
    let n : ℝ := Fintype.card V
    clone Q 9 ⊑ G ∧ 9 * Fintype.card (Class T S) = T.card ∧
    (G.edgeFinset.card : ℝ) ≤ 81 * (Q.edgeFinset.card : ℝ) + (univ \ T).card * D +
      9 * n + 729 * n * d0 ∧
    9 ^ 3 * excess Q 1 ≤ excess G 9 := by
  obtain ⟨hc, hs, he, ht⟩ := extract G T S p ⌊D⌋₊ ⌊d0⌋₊
    (fun w => Nat.le_floor (hD w)) (fun w hw z hz => Nat.le_floor (hδ w hw z hz))
  refine ⟨hc, hs, ?_, ht⟩
  calc
    _ ≤ 81 * ((quotient G T S).edgeFinset.card : ℝ) + (univ \ T).card * (⌊D⌋₊ : ℝ) +
        9 * (Fintype.card V : ℝ) + 729 * (Fintype.card V : ℝ) * (⌊d0⌋₊ : ℝ) := by exact_mod_cast he
    _ ≤ _ := by gcongr <;> first | exact Nat.floor_le hD₀ | exact Nat.floor_le hδ₀

/-- Copy the base coordinate, keeping the clone coordinate unchanged. -/
def cloneCopy {A B : Type*} {Q : SimpleGraph A} {R : SimpleGraph B} (f : Copy Q R) (k : ℕ) :
    Copy (clone Q k) (clone R k) where
  toHom := ⟨fun a => (f a.1, a.2), fun h => f.toHom.map_rel' h⟩
  injective' := fun _ _ h => Prod.ext (f.injective (congrArg (fun q : B × Fin k => q.1) h))
    (congrArg (fun q : B × Fin k => q.2) h)

open Classical in
/-- Existential API on `Fin s`. The witness comes from relabeling the canonical
complete-block graph, rather than choosing an extremal graph. -/
theorem exists_fin (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (S : V → Finset V)
    (p : NinePartition T S) (D d0 : ℕ) (hD : ∀ w, G.degree w ≤ D)
    (hδ : ∀ w ∈ T, ∀ z ∈ S w, ((G.neighborFinset w) ∆ (G.neighborFinset z)).card ≤ d0) :
    ∃ (s : ℕ) (Q : SimpleGraph (Fin s)), clone Q 9 ⊑ G ∧ 9 * s = T.card ∧
      G.edgeFinset.card ≤ 81 * Q.edgeFinset.card + (univ \ T).card * D +
        9 * Fintype.card V + 729 * Fintype.card V * d0 ∧
      9 ^ 3 * excess Q 1 ≤ excess G 9 := by
  let B := quotient G T S
  let s := Fintype.card (Class T S)
  let Q : SimpleGraph (Fin s) := B.overFin rfl
  let e : B ≃g Q := B.overFinIso rfl
  obtain ⟨hc, hs, he, _⟩ := extract G T S p D d0 hD hδ
  have hc' := (cloneCopy e.symm.toCopy 9).isContained.trans hc
  refine ⟨s, Q, hc', hs, ?_, excess_le_of_clone_contained hc' 1⟩
  rw [← e.card_edgeFinset_eq]
  exact he

end NonFano.TwinQuotient
