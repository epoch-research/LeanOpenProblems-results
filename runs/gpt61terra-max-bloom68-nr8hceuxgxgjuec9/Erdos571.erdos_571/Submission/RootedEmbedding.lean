import Submission.Greedy

/-!
# Counting all rooted embeddings from integer balance

For any finite balanced forest and any host with uniformly bounded common
`t`-neighborhoods, this proves the exact `C^a` bound for labeled rooted
embeddings. The embeddings may overlap arbitrarily; no deletion argument or
algebraic-geometric point-count theorem is used.
-/

open Finset
open scoped Classical

namespace E571Rooted

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- Injective adjacency-preserving maps that agree with `root` outside U. -/
noncomputable def rootedCopies (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (root : W → V) : Finset (W → V) :=
  Finset.univ.filter fun f => Function.Injective f ∧
    (∀ u v, T.Adj u v → G.Adj (f u) (f v)) ∧ ∀ w ∉ U, f w = root w

@[simp] theorem mem_rootedCopies (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (root f : W → V) :
    f ∈ rootedCopies T G U root ↔ Function.Injective f ∧
      (∀ u v, T.Adj u v → G.Adj (f u) (f v)) ∧ ∀ w ∉ U, f w = root w := by
  simp [rootedCopies]

/-- `p` distinct labeled embeddings sharing the same fixed roots; embeddings
    may overlap at any number of unrooted vertices. -/
noncomputable def HasRootedPower (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (p : ℕ) : Prop :=
  ∃ (root : W → V) (copies : Fin p → (W → V)),
    Function.Injective copies ∧ ∀ i, copies i ∈ rootedCopies T G U root

/-- A uniform rooted-copy bound excludes a power with one more copy. -/
theorem no_rootedPower_of_card_bound (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (C : ℕ)
    (hbound : ∀ root, (rootedCopies T G U root).card ≤ C) :
    ¬ HasRootedPower T G U (C+1) := by
  classical
  rintro ⟨root, copies, hcopies, hmem⟩
  let S := Finset.univ.image copies
  have hcard : S.card = C+1 := by
    rw [Finset.card_image_of_injective _ hcopies]
    simp
  have hsub : S ⊆ rootedCopies T G U root := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    exact hmem i
  have hh := (Finset.card_le_card hsub).trans (hbound root)
  omega

/-- Rooted embeddings of an integer-balanced forest have at most C choices at
    every step when every t-tuple of distinct host vertices has at most C
    common neighbors. This uniform bound includes overlapping embeddings. -/
theorem card_rootedCopies_le_pow (T : SimpleGraph W) (hacyc : T.IsAcyclic)
    (G : SimpleGraph V) (t C : ℕ)
    (hcommon : ∀ r : Fin t → V, Function.Injective r →
      (E571Branching.commonNeighbors G r).card ≤ C)
    (U : Finset W) (hbal : E571Greedy.BalancedAtLeast T U t) (root : W → V) :
    (rootedCopies T G U root).card ≤ C ^ U.card := by
  classical
  induction U using Finset.strongInduction generalizing root with
  | H U ih =>
    by_cases hU : U = ∅
    · subst U
      have hsub : rootedCopies T G ∅ root ⊆ {root} := by
        intro f hf
        have hfixed := (mem_rootedCopies T G ∅ root f).mp hf |>.2.2
        have heq : f = root := funext fun w => hfixed w (by simp)
        simpa [heq]
      have hc := Finset.card_le_card hsub
      simpa using hc
    · let S := rootedCopies T G U root
      by_cases hS : S.Nonempty
      · obtain ⟨f₀, hf₀⟩ := hS
        have hf₀props := (mem_rootedCopies T G U root f₀).mp hf₀
        obtain ⟨v, hv, hdegree⟩ := E571Greedy.exists_high_external_degree T hacyc U U t hbal
          (Finset.Subset.refl _) (Finset.nonempty_iff_ne_empty.mpr hU)
        let E := T.neighborFinset v \ U
        have hsize : Fintype.card (Fin t) ≤ Fintype.card ↥E := by
          change t ≤ (T.neighborFinset v \ U).card at hdegree
          simpa only [Fintype.card_fin, Fintype.card_coe, E] using hdegree
        let e : Fin t ↪ ↥E := (Function.Embedding.nonempty_of_card_le hsize).some
        let pred : Fin t → W := fun i => (e i).1
        have hpred_inj : Function.Injective pred := by
          intro i j hij
          apply e.injective
          exact Subtype.ext hij
        have hpred_out (i : Fin t) : pred i ∉ U := (Finset.mem_sdiff.mp (e i).2).2
        have hpred_adj (i : Fin t) : T.Adj (pred i) v := by
          exact ((T.mem_neighborFinset v (pred i)).mp (Finset.mem_sdiff.mp (e i).2).1).symm
        let anchors : Fin t → V := fun i => root (pred i)
        have hanchors : Function.Injective anchors := by
          intro i j hij
          apply hpred_inj
          apply hf₀props.1
          calc
            f₀ (pred i) = root (pred i) := hf₀props.2.2 (pred i) (hpred_out i)
            _ = root (pred j) := hij
            _ = f₀ (pred j) := (hf₀props.2.2 (pred j) (hpred_out j)).symm
        let choices := E571Branching.commonNeighbors G anchors
        have hchoices : choices.card ≤ C := hcommon anchors hanchors
        have hbal' : E571Greedy.BalancedAtLeast T (U.erase v) t := by
          intro A hA
          exact hbal A (hA.trans (Finset.erase_subset _ _))
        let family (x : V) : Finset (W → V) :=
          rootedCopies T G (U.erase v) (Function.update root v x)
        have hfamily (x : V) : (family x).card ≤ C ^ (U.erase v).card := by
          exact ih (U.erase v) (Finset.erase_ssubset hv) hbal' (Function.update root v x)
        have hsub : S ⊆ choices.biUnion family := by
          intro f hf
          have hfprops := (mem_rootedCopies T G U root f).mp hf
          have hchoice : f v ∈ choices := by
            change f v ∈ E571Branching.commonNeighbors G anchors
            simp only [E571Branching.commonNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
            intro i
            have hadj := hfprops.2.1 (pred i) v (hpred_adj i)
            rw [hfprops.2.2 (pred i) (hpred_out i)] at hadj
            exact hadj
          have hfix : ∀ w ∉ U.erase v, f w = (Function.update root v (f v)) w := by
            intro w hw
            by_cases hwv : w = v
            · subst w
              simp
            · have hwU : w ∉ U := by
                intro hwU
                exact hw (Finset.mem_erase.mpr ⟨hwv, hwU⟩)
              rw [Function.update_of_ne hwv]
              exact hfprops.2.2 w hwU
          refine Finset.mem_biUnion.mpr ⟨f v, hchoice, ?_⟩
          exact (mem_rootedCopies T G (U.erase v) (Function.update root v (f v)) f).mpr
            ⟨hfprops.1, hfprops.2.1, hfix⟩
        have hcard : S.card ≤ C * C ^ (U.erase v).card := by
          calc
            S.card ≤ (choices.biUnion family).card := Finset.card_le_card hsub
            _ ≤ choices.card * C ^ (U.erase v).card :=
              Finset.card_biUnion_le_card_mul choices family _ (fun x _ => hfamily x)
            _ ≤ C * C ^ (U.erase v).card := Nat.mul_le_mul_right _ hchoices
        have hUcard : (U.erase v).card + 1 = U.card := Finset.card_erase_add_one hv
        rw [← hUcard, pow_succ]
        simpa [mul_comm] using hcard
      · have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        have hzero : S.card ≤ C ^ U.card := by rw [hz]; simp
        exact hzero

/-- For any finite graph, K_{t,C+1}-freeness implies that every t distinct
    vertices have at most C common neighbors. Roots and common neighbors are
    automatically disjoint because the graph has no loops. -/
theorem commonNeighbors_le_of_completeBipartite_free (G : SimpleGraph V) (t C : ℕ)
    (hfree : (completeBipartiteGraph (Fin t) (Fin (C+1))).Free G)
    (r : Fin t → V) (hr : Function.Injective r) :
    (E571Branching.commonNeighbors G r).card ≤ C := by
  classical
  by_contra hnot
  have hsize : Fintype.card (Fin (C+1)) ≤ Fintype.card ↥(E571Branching.commonNeighbors G r) := by
    simp only [Fintype.card_fin, Fintype.card_coe]
    omega
  let e : Fin (C+1) ↪ ↥(E571Branching.commonNeighbors G r) :=
    (Function.Embedding.nonempty_of_card_le hsize).some
  let f : Fin t ⊕ Fin (C+1) → V := Sum.elim r (fun j => (e j).1)
  have hadj (i : Fin t) (j : Fin (C+1)) : G.Adj (r i) (e j).1 := by
    have hh := (Finset.mem_filter.mp (e j).2).2
    exact hh i
  have hf : Function.Injective f := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        apply congrArg Sum.inl
        exact hr hab
      | inr j => exact False.elim ((hadj i j).ne hab)
    | inr i =>
      cases b with
      | inl j => exact False.elim ((hadj j i).ne hab.symm)
      | inr j =>
        apply congrArg Sum.inr
        apply e.injective
        exact Subtype.ext hab
  apply hfree
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro a b hab
  cases a with
  | inl i =>
    cases b with
    | inl j => simpa using hab
    | inr j => exact hadj i j
  | inr i =>
    cases b with
    | inl j => exact (hadj j i).symm
    | inr j => simpa using hab

/-- A reusable extremal corollary: every integer-balanced forest has at most
    C^a rooted labeled copies in any K_{t,C+1}-free graph. -/
theorem card_rootedCopies_le_of_completeBipartite_free (T : SimpleGraph W)
    (hacyc : T.IsAcyclic) (G : SimpleGraph V) (t C : ℕ)
    (hfree : (completeBipartiteGraph (Fin t) (Fin (C+1))).Free G)
    (U : Finset W) (hbal : E571Greedy.BalancedAtLeast T U t) (root : W → V) :
    (rootedCopies T G U root).card ≤ C^U.card :=
  card_rootedCopies_le_pow T hacyc G t C
    (commonNeighbors_le_of_completeBipartite_free G t C hfree) U hbal root

section NormGraph

open E571NormCore
variable {F : Type*} [Field F] [Fintype F]
variable {L : Type*} [Field L] [Fintype L] [Algebra F L]

/-- The quadratic norm graph bounds every rooted copy count for every
    density-at-least-three balanced forest by 2^a. -/
theorem normGraph_rootedCopies_le (T : SimpleGraph W) (hacyc : T.IsAcyclic)
    (U : Finset W) (hbal : E571Greedy.BalancedAtLeast T U 3)
    (root : W → TaggedVertex F L) (hdim : Module.finrank F L = 2) :
    (rootedCopies T (normGraph (F := F) (L := L)) U root).card ≤ 2^U.card :=
  card_rootedCopies_le_pow T hacyc (normGraph (F := F) (L := L)) 3 2
    (E571Branching.normGraph_common_three hdim) U hbal root

end NormGraph
end E571Rooted
