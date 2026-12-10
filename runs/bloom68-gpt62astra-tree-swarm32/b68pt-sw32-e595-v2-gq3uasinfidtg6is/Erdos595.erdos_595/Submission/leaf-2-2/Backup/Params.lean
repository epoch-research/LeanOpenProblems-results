import Submission.Backup.ER
import Submission.Backup.Sizes
import Submission.Backup.Staged

/-! Partition parameters for the triangle construction. -/
namespace Erdos595.Backup

open Erdos595

universe u

private def finPair (i j : Fin 3) (h : i < j) : Fin 2 ↪o Fin 3 :=
  .ofStrictMono (fun p => if p.val = 0 then i else j) (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)

/-- Ordered two-element partition relation with complete 3-vertex target. -/
theorem pair3 (C : Type) [Nonempty C] : ∃ (X : Type) (_ : LinearOrder X), WellFoundedLT X ∧
    ∀ c : X → X → C, ∃ i j k, i < j ∧ j < k ∧ c i j = c i k ∧ c i k = c j k := by
  classical
  obtain ⟨X, o, w, h⟩ := ER.exists_tuple_partition 2 C (Fin 3)
  let _ := o
  refine ⟨X, o, w, fun c => ?_⟩
  obtain ⟨f, col, hc⟩ := h (fun t => c (t 0) (t 1))
  refine ⟨f 0, f 1, f 2, f.strictMono (by decide), f.strictMono (by decide), ?_, ?_⟩
  · exact (hc (finPair 0 1 (by decide))).trans (hc (finPair 0 2 (by decide))).symm
  · exact (hc (finPair 0 2 (by decide))).trans (hc (finPair 1 2 (by decide))).symm

structure Tag (I : Type u) [LT I] where
  src : I
  dst : I
  lt' : src < dst

abbrev Tag.Linked {I : Type u} [LT I] (t s : Tag I) : Prop := t.dst = s.src ∨ s.dst = t.src

theorem Tag.no_triangle {I : Type u} [LinearOrder I] (t s w : Tag I)
    (h : t.Linked s) (h' : t.Linked w) (h'' : s.Linked w) : False := by
  have ht := t.lt'; have hs := s.lt'; have hw := w.lt'
  rcases h with h|h <;> rcases h' with h'|h' <;> rcases h'' with h''|h'' <;> order

theorem tag_parameter (C : Type) [Nonempty C] : ∃ (I : Type) (_ : LinearOrder I),
    ∀ c : Tag I → C, ∃ t s : Tag I, t.dst = s.src ∧ c t = c s := by
  classical
  obtain ⟨I, o, w, hI⟩ := pair3 C
  let _ := o
  refine ⟨I, o, fun c => ?_⟩
  let F (i j : I) := if h : i < j then c ⟨i,j,h⟩ else Classical.arbitrary C
  obtain ⟨i,j,k,hij,hjk,h1,h2⟩ := hI F
  exact ⟨⟨i,j,hij⟩,⟨j,k,hjk⟩,rfl,by simpa [F,hij,hjk] using h1.trans h2⟩
end Erdos595.Backup
