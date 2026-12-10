import Submission.PathAssemble
import Submission.PathLift
import Submission.PathSegments
import Submission.PathRun

/-! # Linear path decomposition with bounded endpoint loads -/

namespace EG184
universe u
open Equiv SimpleGraph
open scoped Classical

private theorem exists_hit_cut {V : Type u} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (D : RunData G) (e : D.E) : ∃ j : ℕ, (D.f ^ j) e ∈ D.cut := by
  classical
  let I (a : D.E) := Finset.univ.filter (fun x => x ∈ Set.uIcc (D.src a) (D.dst a))
  have shrink (a : D.E) (ha : a ∉ D.cut) : (I (D.f a)).card < (I a).card := by
    have ho := D.orient a
    have hn := D.orient (D.f a)
    have hg := D.good a ha
    rw [D.flip, D.flow] at hn
    have h {x : V} (hx : x ∈ I (D.f a)) : x ∈ I a ∧ D.src a ≠ x := by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, D.flow] at hx ⊢
      cases h : D.hi a <;> simp [h] at ho hn hg
      · rw [Set.uIcc_of_gt hn] at hx
        rw [Set.uIcc_of_lt ho]
        exact ⟨⟨hg.le.trans hx.1, hx.2⟩, (hg.trans_le hx.1).ne⟩
      · rw [Set.uIcc_of_lt hn] at hx
        rw [Set.uIcc_of_gt ho]
        exact ⟨⟨hx.1, hx.2.trans hg.le⟩, (hx.2.trans_lt hg).ne'⟩
    apply Finset.card_lt_card
    refine lt_of_le_of_ne (fun x hx => (h hx).1) ?_
    intro he
    have hmem : D.src a ∈ I (D.f a) := by rw [he]; simp [I]
    exact (h hmem).2 rfl
  by_contra! H
  let score (n : ℕ) := (I ((D.f^n) e)).card
  apply not_strictAnti_of_wellFoundedLT score
  apply strictAnti_nat_of_succ_lt
  intro j
  simpa only [score, pow_succ', Perm.mul_apply] using shrink _ (H j)

/-- Any graph on `n` vertices has an edge partition into at most `2n` simple paths and
at most `2n` singletons, with at most four path ends at any vertex. -/
theorem exists_path_decomp {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    HasPathDecomp G := by
  classical
  let : LinearOrder V := (Fintype.equivFin V).linearOrder
  obtain ⟨D⟩ := exists_runData G
  obtain ⟨A⟩ := exists_segs D.f D.cut (exists_hit_cut D)
  convert! path_decomp_of_runs D A (exists_runPath D A)

end EG184
