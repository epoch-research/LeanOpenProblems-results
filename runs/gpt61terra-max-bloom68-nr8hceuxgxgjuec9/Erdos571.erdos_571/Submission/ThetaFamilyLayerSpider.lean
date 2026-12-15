import Submission.ThetaFamilyParity

/-!
# Rooted spiders in bipartite layers

A nonempty bipartite graph of large minimum degree has a rooted spider
whose tips all lie on a prescribed side.  The length may be zero.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ThetaFamily

set_option maxHeartbeats 1000000 in
/-- A spider of branch length `s` with all tips on the right side, embedded
in `G` through a nonempty bipartite subgraph `H` of minimum support-degree
at least `p*s`. -/
theorem exists_bipartite_spider_tips_right {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s p : ℕ) (hp : 0 < p) (A B : Finset V) (hdisj : Disjoint A B)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hHG : H ≤ G)
    (hcross : ∀ u v, H.Adj u v →
      (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hs : H.support.Nonempty) (hmin : ∀ v ∈ H.support, p*s ≤ H.degree v) :
    ∃ R : Fin p → Fin (s+1) → V,
      BranchData G s p R ∧
      (∀ i u, R i u ∈ A ∨ R i u ∈ B) ∧
      (∀ i, R i ⟨s, by omega⟩ ∈ B) := by
  classical
  have hAB (a : V) (ha : a ∈ A) (hb : a ∈ B) : False :=
    Finset.disjoint_left.mp hdisj ha hb
  have hsup : ∀ v ∈ H.support, v ∈ A ∨ v ∈ B := by
    intro v hv
    obtain ⟨w, hvw⟩ := H.mem_support.mp hv
    rcases hcross v w hvw with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, huv⟩ := H.mem_support.mp hu
  have hv : v ∈ H.support := huv.mem_support_right
  have hchoose : ∃ z : H.support, (z.val ∈ A ↔ s % 2 ≠ 0) := by
    rcases hcross u v huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · by_cases heven : s % 2 = 0
      · refine ⟨⟨v, hv⟩, ?_⟩
        have hvA : v ∉ A := fun ha => hAB v ha hvB
        simp [hvA, heven]
      · refine ⟨⟨u, hu⟩, ?_⟩
        simp [huA, heven]
    · by_cases heven : s % 2 = 0
      · refine ⟨⟨u, hu⟩, ?_⟩
        have huA : u ∉ A := fun ha => hAB u ha huB
        simp [huA, heven]
      · refine ⟨⟨v, hv⟩, ?_⟩
        simp [hvA, heven]
  obtain ⟨z, hz⟩ := hchoose
  let Hs := H.induce H.support
  let As : Set H.support := {w | w.val ∈ A}
  have hcut : ∀ ⦃a b : H.support⦄, Hs.Adj a b → (a ∈ As ↔ b ∉ As) := by
    intro a b hab
    change H.Adj a.val b.val at hab
    change (a.val ∈ A ↔ b.val ∉ A)
    rcases hcross a.val b.val hab with ⟨haA, hbB⟩ | ⟨haB, hbA⟩
    · exact ⟨fun _ hbA => hAB b.val hbA hbB, fun _ => haA⟩
    · exact ⟨fun haA => False.elim (hAB a.val haA haB), fun h => False.elim (h hbA)⟩
  have hminS : ∀ w : H.support, p*s ≤ Hs.degree w := by
    intro w
    change p*s ≤ (H.induce H.support).degree w
    rw [H.degree_induce_support]
    exact hmin w.val w.property
  obtain ⟨f, hf, hfroot⟩ := exists_rooted_branchData Hs z s p hp hminS
  let R : Fin p → Fin (s+1) → V := fun i w => (f i w).val
  have hR : BranchData G s p R := by
    refine ⟨?_, ?_, ?_⟩
    · intro i a b hab
      have hh : H.Adj (R i a) (R i b) := hf.1 i a b hab
      exact hHG hh
    · intro i j a b hab
      have hh : f i a = f j b := Subtype.ext hab
      exact hf.2.1 i j a b hh
    · intro i j
      exact congrArg Subtype.val (hf.2.2 i j)
  have hRtipB (i : Fin p) : R i ⟨s, by omega⟩ ∈ B := by
    have hparity := path_cut_parity Hs As s (f i) (hf.1 i) hcut ⟨s, by omega⟩
    change (f i ⟨s, by omega⟩).val ∈ A ↔
      (s % 2 = 0 ↔ (f i ⟨0, by omega⟩).val ∈ A) at hparity
    rw [hfroot i] at hparity
    have hnotA : R i ⟨s, by omega⟩ ∉ A := by
      change (f i ⟨s, by omega⟩).val ∉ A
      tauto
    rcases hsup (R i ⟨s, by omega⟩) (f i ⟨s, by omega⟩).property with ha | hb
    · exact False.elim (hnotA ha)
    · exact hb
  exact ⟨R, hR, fun i w => hsup (R i w) (f i w).property, hRtipB⟩

end E571ThetaFamily
