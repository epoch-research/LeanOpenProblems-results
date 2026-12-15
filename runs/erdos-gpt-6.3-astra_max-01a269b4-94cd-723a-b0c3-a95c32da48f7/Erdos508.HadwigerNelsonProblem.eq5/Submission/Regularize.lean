import Mathlib
import Submission.RegFreeze

/-!
Regularize an a.e. coloring by meeting the members of a countable basis in
succession. The auxiliary measurable palettes need not have a limit; we take
unions only of the increasing open patches.
-/

open MeasureTheory Set TopologicalSpace

namespace HN.Regular

private lemma stages (s : Stage) :
    ∃ S : ℕ → Stage, Monotone (fun n ↦ (S n).O) ∧ Dense (⋃ i, ⋃ n, (S n).O i) := by
  obtain ⟨b, hc, he, hb⟩ := exists_countable_basis ℂ
  obtain ⟨v, hv, _, _⟩ := hb.exists_subset_of_mem_open (mem_univ (0 : ℂ)) isOpen_univ
  obtain ⟨U, hU⟩ := hc.exists_eq_range ⟨v, hv⟩
  subst b
  have H (n : ℕ) (r : Stage) :
      ∃ t : Stage, r.O ≤ t.O ∧ (U n ∩ ⋃ i, t.O i).Nonempty :=
    r.progress (hb.isOpen (mem_range_self n))
      (nonempty_iff_ne_empty.mpr fun hn ↦ he ⟨n, hn⟩)
  choose step hmono hmeet using H
  let S : ℕ → Stage := Nat.rec (motive := fun _ ↦ Stage) s step
  refine ⟨S, monotone_nat_of_le_succ (fun n ↦ hmono n (S n)), hb.dense_iff.mpr ?_⟩
  rintro _ ⟨n, rfl⟩ -
  obtain ⟨x, hx, hs⟩ := hmeet n (S n)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hs
  exact ⟨x, hx, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨n + 1, hi⟩⟩⟩

/-- Replace a measurable a.e. proper cover by disjoint open color classes
whose union is dense and which avoid all pairs at distance one. -/
theorem dense_open (A : Fin 5 → Set ℂ) (hm : ∀ i, MeasurableSet (A i))
    (hc : ∀ᵐ x ∂(volume : Measure ℂ), ∃ i, x ∈ A i)
    (he : ∀ i, Apart (A i) (A i)) :
    ∃ O : Fin 5 → Set ℂ, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧
      (∀ i j, i ≠ j → Disjoint (O i) (O j)) ∧
      ∀ i x y, x ∈ O i → y ∈ O i → dist x y ≠ 1 := by
  let s : Stage := {
    E := A
    O := fun _ ↦ ∅
    measurable := hm
    covers := hc
    apart := he
    opened := fun _ ↦ isOpen_empty
    included := fun _ ↦ empty_subset _
    disjoint := fun _ _ _ ↦ by simp
  }
  obtain ⟨S, hmono, hdense⟩ := stages s
  refine ⟨fun i ↦ ⋃ n, (S n).O i, fun i ↦ isOpen_iUnion fun n ↦ (S n).opened i,
    hdense, ?_, ?_⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp ((S (max m n)).disjoint i j hij)
      (hmono (le_max_left m n) i hm) (hmono (le_max_right m n) j hn)
  · intro i x y hx hy
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    exact (S (max m n)).proper i
      (hmono (le_max_left m n) i hm) (hmono (le_max_right m n) i hn)

end HN.Regular
