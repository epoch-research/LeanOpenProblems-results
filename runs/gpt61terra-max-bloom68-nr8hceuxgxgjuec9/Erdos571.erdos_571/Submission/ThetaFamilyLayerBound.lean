import Submission.ThetaFamilyLayerPaths
import Submission.ThetaFamilyLayerCount

/-!
# Linear sparsity of a rooted-tree layer

We prove a reusable finite version of the Faudree–Simonovits blow-up
lemma, expressed through explicit level-respecting root paths.  The proof
splits outer vertices into low-degree, dispersed, and concentrated classes.
The concentrated part is passed to the first-child path systems and handled
by induction on depth.  This lemma is combined with a breadth-first
growth argument in `ThetaFamilyBFSGrowth`.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace E571ThetaFamily

/-- An explicit coefficient for the rooted-layer sparsity estimate. -/
def layerConstant (k p : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => p*(p*(k+1)) + p*k + p*layerConstant k p t

/-- Changing the proof and value of the length by equality preserves theta
freeness. -/
theorem theta_free_of_length_eq {V : Type*} (G : SimpleGraph V) (p k l : ℕ)
    (hk : 2 ≤ k) (hl : 2 ≤ l) (h : k = l)
    (hfree : (theta k hk p).Free G) : (theta l hl p).Free G := by
  subst l
  exact hfree

set_option maxHeartbeats 5000000 in
/-- Rooted-layer sparsity: for every depth `t ≤ k-1`, the edges between
rooted-tree terminals `A` and an outer set `B` are at most a constant times
`|A|+|B|`.  All tree-path hypotheses and the absence of the *single* theta
graph are explicit. -/
theorem rooted_layer_interedges_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hfree : (theta k hk p).Free G) (t : ℕ) (ht : t ≤ k-1)
    (A B : Finset V) (hdisj : Disjoint A B) (D : LayerPaths G t A B) :
    (G.interedges A B).card ≤ layerConstant k p t * (A.card+B.card) := by
  classical
  induction t generalizing A B with
  | zero =>
    have hA := D.card_terminal_le_one
    have hprod := G.card_interedges_le_mul A B
    have hb := Nat.mul_le_mul_right B.card hA
    simp only [layerConstant, one_mul]
    omega
  | succ t ih =>
    let s := k-(t+2)
    have hks : (t+1)+1+s = k := by dsimp [s]; omega
    have hsk : s ≤ k := by omega
    have hts : t ≤ k-1 := by omega
    let label : V → V := fun a => D.path a ⟨1, by omega⟩
    let C (b : V) : Finset V := A.filter fun a => G.Adj a b
    let threshold := p*(p*(k+1))
    let bal (b : V) : Prop := ∀ j : V, p * ((C b).filter fun a => label a = j).card ≤ (C b).card
    let Bsmall := B.filter fun b => (C b).card < threshold
    let Bbig := B.filter fun b => ¬ (C b).card < threshold
    let Bdisp := Bbig.filter bal
    let Bconc := Bbig.filter fun b => ¬bal b
    have hsmallsub : Bsmall ⊆ B := Finset.filter_subset _ _
    have hbigsub : Bbig ⊆ B := Finset.filter_subset _ _
    have hdispsub : Bdisp ⊆ B := (Finset.filter_subset _ _).trans hbigsub
    have hconcsub : Bconc ⊆ B := (Finset.filter_subset _ _).trans hbigsub
    have hsmall : (G.interedges A Bsmall).card ≤ threshold*Bsmall.card := by
      apply interedges_le_of_right_degree G A Bsmall threshold
      intro b hb
      have hh : (C b).card < threshold := (Finset.mem_filter.mp hb).2
      exact Nat.le_of_lt hh
    have hfree' : (theta ((t+1)+1+s) (by omega) p).Free G :=
      theta_free_of_length_eq G p k _ hk (by omega) hks.symm hfree
    have hdisp_bound : (G.interedges A Bdisp).card ≤ (p*s-1)*(A.card+Bdisp.card) := by
      apply dispersed_interedges_le G (t+1) s p (by omega) hp hfree' A Bdisp
        (hdisj.mono_right hdispsub) label D.root D.path D.root_eq D.tip_eq D.adj
      · intro w hw w' hw' u v heq
        exact D.first_branch_meet w hw w' hw' u v heq
      · intro w hw u hu
        obtain ⟨hA, hB⟩ := D.interior w hw u hu
        exact ⟨hA, fun hb => hB (hdispsub hb)⟩
      · intro b hb I hI
        have hb' : b ∈ Bbig := (Finset.mem_filter.mp hb).1
        have hbal : bal b := (Finset.mem_filter.mp hb).2
        have hbig : threshold ≤ (C b).card := by
          have hh := (Finset.mem_filter.mp hb').2
          omega
        have hlarge : p*(k+1) ≤ ((C b).filter fun a => label a ∉ I).card := by
          apply E571ThetaFamilySelection.card_outside_groups_of_balanced_fibers
            (C b) label p (p*(k+1)) hp
          · exact hbig
          · exact hbal
          · exact hI
        have hlt : p*(s+1) < p*(k+1) := Nat.mul_lt_mul_of_pos_left (by omega) hp
        have hh := hlt.trans_le hlarge
        convert hh using 1 <;> try rfl
    have hconc_exists (b : V) (hb : b ∈ Bconc) :
        ∃ j : V, (C b).card < p * ((C b).filter fun a => label a = j).card := by
      have hn : ¬ bal b := (Finset.mem_filter.mp hb).2
      by_contra h
      apply hn
      intro j
      by_contra hj
      apply h
      exact ⟨j, by omega⟩
    let choose (b : V) : V :=
      if hb : b ∈ Bconc then Classical.choose (hconc_exists b hb) else D.root
    have hchosen (b : V) (hb : b ∈ Bconc) :
        (C b).card < p * ((C b).filter fun a => label a = choose b).card := by
      simp only [choose, dif_pos hb]
      exact Classical.choose_spec (hconc_exists b hb)
    let Aj (j : V) : Finset V := A.filter fun a => label a = j
    let Bj (j : V) : Finset V := Bconc.filter fun b => choose b = j
    have hconc : (G.interedges A Bconc).card ≤ p *
        ∑ j ∈ Bconc.image choose, (G.interedges (Aj j) (Bj j)).card := by
      apply interedges_le_mul_sum_chosen_classes G A Bconc label choose p
      intro b hb
      have hh := (hchosen b hb).le
      exact hh
    have hclass (j : V) :
        (G.interedges (Aj j) (Bj j)).card ≤ layerConstant k p t * ((Aj j).card+(Bj j).card) := by
      have hAj : Aj j ⊆ A := Finset.filter_subset _ _
      have hBj : Bj j ⊆ B := (Finset.filter_subset _ _).trans hconcsub
      have hchild : ∀ w ∈ Aj j, D.path w ⟨1, by omega⟩ = j := by
        intro w hw
        exact (Finset.mem_filter.mp hw).2
      let D' := D.tail (Aj j) (Bj j) hAj hBj j hchild
      exact ih hts (Aj j) (Bj j) (hdisj.mono hAj hBj) D'
    have hclasssum : (∑ j ∈ Bconc.image choose, (G.interedges (Aj j) (Bj j)).card) ≤
        layerConstant k p t * (A.card+Bconc.card) := by
      calc
        _ ≤ ∑ j ∈ Bconc.image choose, layerConstant k p t * ((Aj j).card+(Bj j).card) :=
          Finset.sum_le_sum (fun j _ => hclass j)
        _ = layerConstant k p t *
            ∑ j ∈ Bconc.image choose, ((Aj j).card+(Bj j).card) := by rw [Finset.mul_sum]
        _ ≤ layerConstant k p t * (A.card+Bconc.card) := by
          apply Nat.mul_le_mul_left
          exact sum_chosen_class_sizes_le A Bconc label choose
    have hsplit1 := interedges_card_split_right G A B (fun b => (C b).card < threshold)
    have hsplit2 := interedges_card_split_right G A Bbig bal
    have hsplit : (G.interedges A Bsmall).card + (G.interedges A Bdisp).card +
        (G.interedges A Bconc).card = (G.interedges A B).card := by
      change (G.interedges A Bsmall).card + (G.interedges A Bbig).card = _ at hsplit1
      change (G.interedges A Bdisp).card + (G.interedges A Bconc).card = _ at hsplit2
      omega
    have hsmallcard : Bsmall.card ≤ B.card := Finset.card_le_card hsmallsub
    have hdispcard : Bdisp.card ≤ B.card := Finset.card_le_card hdispsub
    have hconccard : Bconc.card ≤ B.card := Finset.card_le_card hconcsub
    let N := A.card+B.card
    have hsmallN : (G.interedges A Bsmall).card ≤ threshold*N :=
      hsmall.trans (Nat.mul_le_mul_left threshold (by dsimp [N]; omega))
    have hdispN : (G.interedges A Bdisp).card ≤ p*k*N := by
      have hcoef : p*s-1 ≤ p*k := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left p hsk)
      exact hdisp_bound.trans (Nat.mul_le_mul hcoef (by dsimp [N]; omega))
    have hconcN : (G.interedges A Bconc).card ≤ (p*layerConstant k p t)*N := by
      calc
        _ ≤ p * (layerConstant k p t * (A.card+Bconc.card)) :=
          hconc.trans (Nat.mul_le_mul_left p hclasssum)
        _ = (p*layerConstant k p t)*(A.card+Bconc.card) := by ring
        _ ≤ (p*layerConstant k p t)*N := Nat.mul_le_mul_left _ (by dsimp [N]; omega)
    calc
      (G.interedges A B).card = (G.interedges A Bsmall).card +
          (G.interedges A Bdisp).card + (G.interedges A Bconc).card := hsplit.symm
      _ ≤ threshold*N + p*k*N + (p*layerConstant k p t)*N :=
        Nat.add_le_add (Nat.add_le_add hsmallN hdispN) hconcN
      _ = layerConstant k p (t+1) * N := by simp only [layerConstant, threshold]; ring

end E571ThetaFamily
