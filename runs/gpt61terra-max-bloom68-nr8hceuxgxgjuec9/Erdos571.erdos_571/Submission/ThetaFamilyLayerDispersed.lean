import Submission.ThetaFamilyDispersed
import Submission.ThetaFamilyLayerSpider
import Submission.ThetaFamilyPeeling

/-!
# Dispersed-neighborhood sparsity for a rooted layer

For a rooted collection of paths with disjoint first branches, the
high-degree portion of a bipartite layer is sparse whenever every vertex on
the outer side has sufficiently many neighbors outside any `p-1` branches.
This is the dispersed part of the blow-up method; it does not assert the
general Faudree–Simonovits bound.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ThetaFamily

section FiniteGraph
variable {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

set_option maxHeartbeats 2000000 in
/-- A high-minimum-degree dispersed layer forces a theta graph.  The root
paths have length `t`, the selected spider has branch length `s`, and one
joining edge makes the theta paths length `t+1+s`. -/
theorem theta_of_dispersed_layer_min_degree
    (t s p : ℕ) (hk : 2 ≤ t+1+s) (hp : 0 < p)
    (A B : Finset V) (hdisj : Disjoint A B) (label : V → L) (root : V)
    (P : V → Fin (t+1) → V)
    (hroot : ∀ w ∈ A, P w ⟨0, by omega⟩ = root)
    (htip : ∀ w ∈ A, P w ⟨t, by omega⟩ = w)
    (hP_adj : ∀ w ∈ A, ∀ u v, (pathGraph (t+1)).Adj u v → G.Adj (P w u) (P w v))
    (hP_meet : ∀ w ∈ A, ∀ w' ∈ A, ∀ u v, P w u = P w' v →
      u = v ∧ (u.val = 0 ∨ label w = label w'))
    (hinterior : ∀ w ∈ A, ∀ u, u.val < t → P w u ∉ A ∧ P w u ∉ B)
    (hdisp : ∀ b ∈ B, ∀ I : Finset L, I.card < p → p*(s+1) <
      (((A.filter fun w => G.Adj w b).filter fun w => label w ∉ I).card))
    (H : SimpleGraph V) [DecidableRel H.Adj] (hHG : H ≤ G)
    (hcross : ∀ u v, H.Adj u v →
      (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hs : H.support.Nonempty) (hmin : ∀ v ∈ H.support, p*s ≤ H.degree v) :
    (theta (t+1+s) hk p).IsContained G := by
  classical
  obtain ⟨R, hR, hRside, hRtip⟩ :=
    exists_bipartite_spider_tips_right G s p hp A B hdisj H hHG hcross hs hmin
  let forbidden : Finset V := univ.image fun q : Fin p × Fin (s+1) => R q.1 q.2
  have hforbid : forbidden.card ≤ p*(s+1) := by
    calc
      _ ≤ (univ : Finset (Fin p × Fin (s+1))).card := Finset.card_image_le
      _ = p*(s+1) := by simp [Fintype.card_prod]
  have hsep : ∀ w ∈ A, w ∉ forbidden → ∀ j u v, P w u ≠ R j v := by
    intro w hw hnot j u v heq
    by_cases hu : u.val < t
    · obtain ⟨hnA, hnB⟩ := hinterior w hw u hu
      have hside := hRside j v
      rcases hside with hA | hB
      · exact hnA (heq ▸ hA)
      · exact hnB (heq ▸ hB)
    · have hu' : u = ⟨t, by omega⟩ := by
        apply Fin.ext
        change u.val = t
        have := u.isLt
        omega
      rw [hu', htip w hw] at heq
      apply hnot
      exact Finset.mem_image.mpr ⟨(j,v), Finset.mem_univ _, heq.symm⟩
  apply theta_contained_of_dispersed_tips G t s p hk hp A forbidden label root P R
    hroot htip hP_adj hP_meet hR hsep
  intro i I hI
  have hh := hdisp (R i ⟨s, by omega⟩) (hRtip i) I hI
  have hh' := hforbid.trans_lt hh
  convert hh' using 1 <;> try rfl
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter]

set_option maxHeartbeats 2000000 in
/-- The dispersed layer is `(p*s-1)`-degenerate and hence has a linear
edge bound, including the case `s=0`. -/
theorem dispersed_layer_edges_le
    (t s p : ℕ) (hk : 2 ≤ t+1+s) (hp : 0 < p)
    (hfree : (theta (t+1+s) hk p).Free G)
    (A B : Finset V) (hdisj : Disjoint A B) (label : V → L) (root : V)
    (P : V → Fin (t+1) → V)
    (hroot : ∀ w ∈ A, P w ⟨0, by omega⟩ = root)
    (htip : ∀ w ∈ A, P w ⟨t, by omega⟩ = w)
    (hP_adj : ∀ w ∈ A, ∀ u v, (pathGraph (t+1)).Adj u v → G.Adj (P w u) (P w v))
    (hP_meet : ∀ w ∈ A, ∀ w' ∈ A, ∀ u v, P w u = P w' v →
      u = v ∧ (u.val = 0 ∨ label w = label w'))
    (hinterior : ∀ w ∈ A, ∀ u, u.val < t → P w u ∉ A ∧ P w u ∉ B)
    (hdisp : ∀ b ∈ B, ∀ I : Finset L, I.card < p → p*(s+1) <
      (((A.filter fun w => G.Adj w b).filter fun w => label w ∉ I).card))
    (H : SimpleGraph V) [DecidableRel H.Adj] (hHG : H ≤ G)
    (hcross : ∀ u v, H.Adj u v →
      (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    H.edgeFinset.card ≤ (p*s-1)*(A.card+B.card) := by
  classical
  have hlow : ∀ (J : SimpleGraph V) [DecidableRel J.Adj], J ≤ H → J.support.Nonempty →
      ∃ v ∈ J.support, J.degree v ≤ p*s-1 := by
    intro J inst hJH hJs
    by_contra hnone
    have hmin : ∀ v ∈ J.support, p*s ≤ J.degree v := by
      intro v hv
      by_cases hzero : p*s = 0
      · simp [hzero]
      · have hn : ¬ J.degree v ≤ p*s-1 := fun hh => hnone ⟨v, hv, hh⟩
        omega
    have hcrossJ : ∀ a b, J.Adj a b →
        (a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A) :=
      fun a b hab => hcross a b (hJH hab)
    have hcopy := theta_of_dispersed_layer_min_degree G t s p hk hp A B hdisj label root P
      hroot htip hP_adj hP_meet hinterior hdisp J (hJH.trans hHG) hcrossJ hJs hmin
    exact hfree hcopy
  have hedges := E571ThetaFamilyPeeling.edges_le_support_of_hereditary_low_degree H (p*s-1) hlow
  have hsub : ∀ v ∈ H.support, v ∈ A ∪ B := by
    intro v hv
    obtain ⟨w, hvw⟩ := H.mem_support.mp hv
    rcases hcross v w hvw with h | h
    · exact Finset.mem_union.mpr (Or.inl h.1)
    · exact Finset.mem_union.mpr (Or.inr h.1)
  let e : H.support ↪ ↥(A ∪ B) :=
    ⟨fun v => ⟨v.val, hsub v.val v.property⟩,
      fun x y h => Subtype.ext (congrArg (fun z : ↥(A ∪ B) => z.val) h)⟩
  have hcard : Fintype.card H.support ≤ A.card+B.card := by
    calc
      _ ≤ Fintype.card ↥(A ∪ B) := Fintype.card_le_of_injective e e.injective
      _ = (A ∪ B).card := Fintype.card_coe _
      _ ≤ A.card+B.card := Finset.card_union_le _ _
  exact hedges.trans (Nat.mul_le_mul_left _ hcard)

end FiniteGraph
end E571ThetaFamily
