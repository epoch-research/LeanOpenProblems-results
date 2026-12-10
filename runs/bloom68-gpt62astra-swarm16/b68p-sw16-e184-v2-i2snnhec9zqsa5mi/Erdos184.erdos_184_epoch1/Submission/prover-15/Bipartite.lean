import Submission.Angles.Initialize
import Submission.OrbitSplit
import Submission.FinalSystem

/-! # Every bipartite graph decomposes into at most `2 * n` cycles and edges -/

open SimpleGraph
open scoped Classical
namespace Erdos184.Angles

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem even_bipartite (hbi : G.IsBipartite) (he : ∀ v, Even (G.degree v)) :
    Reduction.Good G (Fintype.card V) := by
  classical
  let : LinearOrder V := linearOrderOfSTO WellOrderingRel
  obtain ⟨c,s,hrev,hstep,hd⟩ := initial_system G he
  let T := {d : G.Dart | c d = true}
  have hT (d : G.Dart) : d ∈ T ↔ d.symm ∉ T := by
    have hh := hrev d
    change c d = true ↔ c d.symm ≠ true
    cases h : c d <;> cases h' : c d.symm <;> simp_all
  let u : T → V := fun d ↦ d.val.fst
  let v : T → V := fun d ↦ d.val.snd
  let color := hbi.some
  let side (x : V) := finTwoEquiv (color x)
  have hside (d : T) : side (v d) = !(side (u d)) := by
    have h : side (u d) ≠ side (v d) := fun he ↦ (color.valid d.val.adj) (finTwoEquiv.injective he)
    cases h₁ : side (u d) <;> cases h₂ : side (v d) <;> simp_all
  obtain ⟨p,hp,simp_p,card_p⟩ := simplify_system u v s hstep side hside
  apply (good_of_final T hT p hp simp_p).mono
  apply le_trans (le_of_eq (b := orbitCount p) (congrArg (@Fintype.card _) (Subsingleton.elim _ _)))
  apply card_p.trans
  let D := Finset.univ.filter fun d : T ↦ v (s d) ≤ u d
  change D.card ≤ Fintype.card V
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn v (fun _ _ ↦ Finset.mem_univ _)
  intro a ha b hb hv
  apply (Finset.card_le_one_iff.mp (hd (v a)))
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,(Finset.mem_filter.mp ha).2⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv.symm,(Finset.mem_filter.mp hb).2⟩

theorem good_bipartite (hbi : G.IsBipartite) : Reduction.Good G (2 * Fintype.card V) := by
  rw [two_mul]
  exact Reduction.of_even_bipartite hbi fun _ ↦ even_bipartite

end Erdos184.Angles
