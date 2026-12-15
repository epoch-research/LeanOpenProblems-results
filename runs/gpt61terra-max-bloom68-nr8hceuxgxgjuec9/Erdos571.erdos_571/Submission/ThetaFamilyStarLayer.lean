import Submission.ThetaFamilyDispersed
import Submission.ThetaFamilyParity
import Submission.ThetaFamilyPeeling

/-!
# Sparsity of the first rooted-tree layer

A key case of the theta blow-up method says that if `A` is contained in the
neighborhood of a root and `B` is disjoint from the root, then the graph
between `A` and `B` is linearly sparse.  Here we first prove the high-degree
embedding step, then derive a support-sensitive peeling estimate.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ThetaFamilyStarLayer

open E571ThetaFamily

section FiniteGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

set_option maxHeartbeats 2000000 in
/-- A high-minimum-degree bipartite layer, together with sufficiently many
root-neighbors at every vertex on its right side, contains a theta graph. -/
theorem theta_of_star_layer_min_degree
    (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (root : V) (A B : Finset V) (hrootA : root ∉ A) (hrootB : root ∉ B)
    (hdisj : Disjoint A B) (hstar : ∀ a ∈ A, G.Adj root a)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hHG : H ≤ G)
    (hcross : ∀ u v, H.Adj u v →
      (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hs : H.support.Nonempty)
    (hmin : ∀ v ∈ H.support, p*k ≤ H.degree v)
    (hB : ∀ b ∈ B, p*k ≤ (A.filter fun a => G.Adj a b).card) :
    (theta k hk p).IsContained G := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hks : 1+1+s = 2+s := rfl
  have hsk : s ≤ 2+s := by omega
  have hAB (a : V) (ha : a ∈ A) (hb : a ∈ B) : False :=
    Finset.disjoint_left.mp hdisj ha hb
  have hsup : ∀ v ∈ H.support, v ∈ A ∨ v ∈ B := by
    intro v hv
    obtain ⟨w, hvw⟩ := H.mem_support.mp hv
    rcases hcross v w hvw with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hsuproot : ∀ v ∈ H.support, v ≠ root := by
    intro v hv hvr
    rcases hsup v hv with ha | hb
    · exact hrootA (hvr ▸ ha)
    · exact hrootB (hvr ▸ hb)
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
    exact (Nat.mul_le_mul_left p hsk).trans (hmin w.val w.property)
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
  have hRroot (i : Fin p) (w : Fin (s+1)) : R i w ≠ root :=
    hsuproot (R i w) (f i w).property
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
  let forbidden : Finset V := univ.image fun q : Fin p × Fin (s+1) => R q.1 q.2
  have hforbid : forbidden.card ≤ p*(s+1) := by
    calc
      _ ≤ (univ : Finset (Fin p × Fin (s+1))).card := Finset.card_image_le
      _ = p*(s+1) := by simp [Fintype.card_prod]
  let P : V → Fin (1+1) → V := fun w a => if a.val = 0 then root else w
  have hP_root : ∀ w ∈ A, P w ⟨0, by omega⟩ = root := by simp [P]
  have hP_tip : ∀ w ∈ A, P w ⟨1, by omega⟩ = w := by simp [P]
  have hP_adj : ∀ w ∈ A, ∀ a b, (pathGraph (1+1)).Adj a b → G.Adj (P w a) (P w b) := by
    intro w hw a b hab
    fin_cases a <;> fin_cases b <;> simp_all [P, pathGraph_adj]
    exact (hstar w hw).symm
  have hP_meet : ∀ w ∈ A, ∀ w' ∈ A, ∀ a b, P w a = P w' b →
      a = b ∧ (a.val = 0 ∨ id w = id w') := by
    intro w hw w' hw' a b hab
    fin_cases a <;> fin_cases b <;> simp_all [P]
  have hsep : ∀ w ∈ A, w ∉ forbidden → ∀ j a b, P w a ≠ R j b := by
    intro w hw hnot j a b hab
    fin_cases a
    · have heq : R j b = root := by simpa [P] using hab.symm
      exact hRroot j b heq
    · have heq : R j b = w := by simpa [P] using hab.symm
      apply hnot
      exact Finset.mem_image.mpr ⟨(j,b), Finset.mem_univ _, heq⟩
  have havoid : ∀ i (I : Finset V), I.card < p → forbidden.card <
      (((A.filter fun w => G.Adj w (R i ⟨s, by omega⟩)).filter
        fun w => id w ∉ I).card) := by
    intro i I hI
    let C := A.filter fun w => G.Adj w (R i ⟨s, by omega⟩)
    have hC : p*(2+s) ≤ C.card := hB _ (hRtipB i)
    have hkprod : p*(2+s) = p*(s+1)+p := by ring
    rw [hkprod] at hC
    have hc := Finset.card_le_card_sdiff_add_card (s := C) (t := I)
    have heq : (C.filter fun w => id w ∉ I) = C \ I := by
      ext w
      simp
    change forbidden.card < (C.filter fun w => id w ∉ I).card
    rw [heq]
    omega
  have hcopy : (theta (1+1+s) (by omega) p).IsContained G := by
    apply theta_contained_of_dispersed_tips G 1 s p (by omega) hp A forbidden id root P R
      hP_root hP_tip hP_adj hP_meet hR hsep
    intro i I hI
    have hh := havoid i I hI
    convert hh using 1
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_filter]
  exact hcopy

set_option maxHeartbeats 2000000 in
/-- The first-layer sparsity lemma.  In a theta-free host, any subgraph whose
edges run between a set `A` of neighbors of `root` and a disjoint set `B`
outside the root has at most `(pk-1)(|A|+|B|)` edges. -/
theorem star_layer_edges_le
    (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hfree : (theta k hk p).Free G)
    (root : V) (A B : Finset V) (hrootA : root ∉ A) (hrootB : root ∉ B)
    (hdisj : Disjoint A B) (hstar : ∀ a ∈ A, G.Adj root a)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hHG : H ≤ G)
    (hcross : ∀ u v, H.Adj u v →
      (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    H.edgeFinset.card ≤ (p*k-1)*(A.card+B.card) := by
  classical
  have hAB (a : V) (ha : a ∈ A) (hb : a ∈ B) : False :=
    Finset.disjoint_left.mp hdisj ha hb
  have hlow : ∀ (J : SimpleGraph V) [DecidableRel J.Adj], J ≤ H → J.support.Nonempty →
      ∃ v ∈ J.support, J.degree v ≤ p*k-1 := by
    intro J inst hJH hJs
    by_contra hnone
    have hpos : 0 < p*k := Nat.mul_pos hp (by omega)
    have hmin : ∀ v ∈ J.support, p*k ≤ J.degree v := by
      intro v hv
      have hn : ¬ J.degree v ≤ p*k-1 := fun hh => hnone ⟨v, hv, hh⟩
      omega
    have hJbound (b : V) (hb : b ∈ B) :
        J.degree b ≤ (A.filter fun a => G.Adj a b).card := by
      rw [← J.card_neighborFinset_eq_degree]
      apply Finset.card_le_card
      intro a ha
      have hja : J.Adj b a := (J.mem_neighborFinset b a).mp ha
      have hha : H.Adj b a := hJH hja
      have haA : a ∈ A := by
        rcases hcross b a hha with h | h
        · exact False.elim (hAB b h.1 hb)
        · exact h.2
      exact Finset.mem_filter.mpr ⟨haA, (hHG hha).symm⟩
    let Bhigh := B.filter fun b => p*k ≤ (A.filter fun a => G.Adj a b).card
    have hbhigh (b : V) (hb : b ∈ B) (hbs : b ∈ J.support) : b ∈ Bhigh := by
      apply Finset.mem_filter.mpr
      exact ⟨hb, (hmin b hbs).trans (hJbound b hb)⟩
    have hrootBhigh : root ∉ Bhigh := by
      intro hr
      exact hrootB (Finset.mem_filter.mp hr).1
    have hdisjhigh : Disjoint A Bhigh := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact hAB a ha (Finset.mem_filter.mp hb).1
    have hcrossJ : ∀ a b, J.Adj a b →
        (a ∈ A ∧ b ∈ Bhigh) ∨ (a ∈ Bhigh ∧ b ∈ A) := by
      intro a b hab
      rcases hcross a b (hJH hab) with h | h
      · exact Or.inl ⟨h.1, hbhigh b h.2 hab.mem_support_right⟩
      · exact Or.inr ⟨hbhigh a h.1 hab.mem_support_left, h.2⟩
    have hBhigh : ∀ b ∈ Bhigh, p*k ≤ (A.filter fun a => G.Adj a b).card := by
      intro b hb
      exact (Finset.mem_filter.mp hb).2
    have hcopy := theta_of_star_layer_min_degree G k hk p hp root A Bhigh hrootA hrootBhigh
      hdisjhigh hstar J (hJH.trans hHG) hcrossJ hJs hmin hBhigh
    exact hfree hcopy
  have hedges := E571ThetaFamilyPeeling.edges_le_support_of_hereditary_low_degree H (p*k-1) hlow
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
end E571ThetaFamilyStarLayer
