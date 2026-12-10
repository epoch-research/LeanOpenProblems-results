import Submission.E713.PortDRC
import Submission.E713.PortUpperDefs

/-! # Greedy extension of rich triples to independent whole flags

The same bounded taboo-set induction first chooses hubs (blocks of size one), and
then private witnesses (blocks of size sixteen).  Its budget includes *all* the
previously allocated labels, not just those adjacent to the current flag.
-/

open Finset SimpleGraph
open scoped Classical BigOperators
noncomputable section
namespace E713.Port

variable {V : Type*}

/-- Choose globally disjoint local witnesses, keeping them off a fixed reference set.
`D i` can encode arbitrary constraints on the witness at `i`.  Only the upper bound
on its footprint and the one-witness extension against a small taboo are used. -/
theorem drc_greedy_pack {I : Type*} [Fintype I] {D : I → Type*}
    (A : Finset V) (s : ℕ) (foot : (i : I) → D i → Finset V)
    (hsize : ∀ i d, (foot i d).card ≤ s)
    (hnew : ∀ i (W : Finset V), W.card ≤ A.card + (Fintype.card I - 1)*s →
      ∃ d : D i, Disjoint (foot i d) W) :
    ∃ g : (i : I) → D i, (∀ i, Disjoint (foot i (g i)) A) ∧
      Pairwise (fun i j => Disjoint (foot i (g i)) (foot j (g j))) := by
  classical
  have pack (T : Finset I) : ∃ g : (i : I) → D i,
      (∀ i ∈ T, Disjoint (foot i (g i)) A) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (foot i (g i)) (foot j (g j)) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun i => (hnew i ∅ (by simp)).choose, by simp, by simp⟩
    | @insert i T hi ih =>
      obtain ⟨g, hgA, hgg⟩ := ih
      let U := T.biUnion (fun j => foot j (g j))
      have hU : U.card ≤ T.card*s := card_biUnion_le_card_mul _ _ _ (fun j _ => hsize j _)
      have hT : T.card ≤ Fintype.card I - 1 := by have := card_lt_univ_of_notMem hi; omega
      have hW : (A ∪ U).card ≤ A.card + (Fintype.card I - 1)*s :=
        (card_union_le A U).trans (Nat.add_le_add_left (hU.trans (Nat.mul_le_mul_right _ hT)) _)
      obtain ⟨d, hd⟩ := hnew i (A ∪ U) hW
      have hdA : Disjoint (foot i d) A := hd.mono_right subset_union_left
      have hdj (j : I) (hj : j ∈ T) : Disjoint (foot i d) (foot j (g j)) :=
        hd.mono_right ((subset_biUnion_of_mem (fun k => foot k (g k)) hj).trans subset_union_right)
      refine ⟨Function.update g i d, ?_, ?_⟩
      · intro j hj
        by_cases e : j = i
        · subst j; simpa using hdA
        · rw [Function.update_of_ne e]; exact hgA j ((mem_insert.mp hj).resolve_left e)
      · intro j hj k hk hjk
        by_cases e : j = i
        · subst j
          rw [Function.update_self, Function.update_of_ne hjk.symm]
          exact hdj k ((mem_insert.mp hk).resolve_left hjk.symm)
        · rw [Function.update_of_ne e]
          have hjT := (mem_insert.mp hj).resolve_left e
          by_cases e' : k = i
          · subst k; rw [Function.update_self]; exact (hdj j hjT).symm
          · rw [Function.update_of_ne e']; exact hgg j hjT k ((mem_insert.mp hk).resolve_left e') hjk
  obtain ⟨g, a, b⟩ := pack univ
  exact ⟨g, fun i => a i (mem_univ _), fun i j h => b i (mem_univ _) j (mem_univ _) h⟩

variable [Fintype V]

/-- A seven-root, eight-hub configuration. `roots h` lists the (at most three)
required neighbors of `h`, with repetitions for hubs of degree less than three.
Root and hub labels are all distinct even though the relation uses a single sort. -/
theorem drc_choose_refs {H L : Type*} [Fintype H] [Fintype L]
    (R : V → V → Prop) (hR : DRCSeven R) (hH : Fintype.card H ≤ 8) (hL : Fintype.card L ≤ 7)
    (roots : H → Fin 3 → L) :
    ∃ (y : H → V) (x : L → V), Function.Injective (Sum.elim y x) ∧
      ∀ h i, R (x (roots h i)) (y h) := by
  classical
  obtain ⟨S, hS, htriple⟩ := hR
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := L) (β := S)
    (by simpa using hL.trans hS)
  let x := fun l => (e l).val
  have hx : Function.Injective x := Subtype.val_injective.comp e.injective
  let X := univ.image x
  have hX : X.card ≤ 7 := card_image_le.trans (by simpa using hL)
  let N := fun h => drcCommon R (fun i => x (roots h i))
  have hN (h : H) : 15 ≤ (N h).card := htriple _ (fun i => (e (roots h i)).property)
  have hnew (h : H) (W : Finset V) (hW : W.card ≤ X.card + (Fintype.card H - 1)*1) :
      ∃ d : N h, Disjoint ({d.val} : Finset V) W := by
    obtain ⟨v, hv, hnot⟩ := exists_mem_notMem_of_card_lt_card (s := W) (t := N h)
      (by have := hN h; omega)
    exact ⟨⟨v,hv⟩, disjoint_singleton_left.mpr hnot⟩
  obtain ⟨g, gX, gg⟩ := drc_greedy_pack (D := fun h => ↥(N h)) X 1
    (fun _ d => {d.val}) (by simp) hnew
  refine ⟨fun h => (g h).val, x, Sum.elim_injective.mpr ⟨?_, hx, ?_⟩, ?_⟩
  · intro i j heq
    by_contra hne
    simpa [heq] using gg hne
  · intro h l heq
    exact (disjoint_singleton_left.mp (gX h)) (heq ▸ mem_image_of_mem x (mem_univ l))
  · exact fun h i => (mem_filter.mp (g h).property).2 i

namespace Whole
variable {G : SimpleGraph V} {x y : V} {W : Finset V}

def drcList (w : Whole (G := G) x y W) : List V :=
  [w.z,w.a,w.b,w.c] ++ List.ofFn w.f ++ List.ofFn w.g

def drcFoot (w : Whole (G := G) x y W) : Finset V := w.drcList.toFinset

omit [Fintype V] in
@[simp] theorem card_drcFoot (w : Whole (G := G) x y W) : w.drcFoot.card = 16 := by
  rw [drcFoot, drcList, List.toFinset_card_of_nodup w.nodup]; simp

/-- Erase the taboo *parameter* from a successful placement, retaining its labels. -/
def drcForget (w : Whole (G := G) x y W) : Whole (G := G) x y ∅ :=
  { w with fresh := fun v hv => ⟨by simp, (w.fresh v hv).2⟩ }

omit [Fintype V] in
theorem drcForget_disjoint (w : Whole (G := G) x y W) : Disjoint w.drcForget.drcFoot W :=
  disjoint_left.mpr (fun v hv => (w.fresh v (List.mem_toFinset.mp hv)).1)

end Whole

/-- Disjoint reference and private labels, as whole certificates for every flag. -/
structure DRCPlacement {H L J : Type*} [Fintype H] [Fintype L]
    (hub : J → H) (root : J → L) (G : SimpleGraph V) where
  y : H → V
  x : L → V
  refs_inj : Function.Injective (Sum.elim y x)
  w : (j : J) → Whole (G := G) (x (root j)) (y (hub j)) ∅
  private_ref : ∀ j, Disjoint (w j).drcFoot (univ.image (Sum.elim y x))
  private_private : Pairwise (fun i j => Disjoint (w i).drcFoot (w j).drcFoot)

/-- A complete placement in actual host labels. Each flag's private sixteen
vertices avoid *every* reference and every other flag's private vertices. -/
theorem drc_place_flags {H L J : Type*} [Fintype H] [Fintype L] [Fintype J]
    (hub : J → H) (root : J → L) (hH : Fintype.card H ≤ 8) (hL : Fintype.card L ≤ 7)
    (hJ : Fintype.card J ≤ 22) (roots : H → Fin 3 → L)
    (hroots : ∀ j, ∃ i, roots (hub j) i = root j)
    (G : SimpleGraph V) (hR : DRCSeven (Arc G)) : Nonempty (DRCPlacement hub root G) := by
  classical
  obtain ⟨y, x, hinj, hxy⟩ := drc_choose_refs _ hR hH hL roots
  let A := univ.image (Sum.elim y x)
  have hA : A.card ≤ 15 := by
    have hc : A.card ≤ Fintype.card (H ⊕ L) := card_image_le.trans_eq card_univ
    rw [Fintype.card_sum] at hc; omega
  let D := fun j => Whole (G := G) (x (root j)) (y (hub j)) ∅
  have hnew (j : J) (W : Finset V) (hW : W.card ≤ A.card + (Fintype.card J - 1)*16) :
      ∃ d : D j, Disjoint d.drcFoot W := by
    obtain ⟨i, hi⟩ := hroots j
    have harc := hxy (hub j) i
    rw [hi] at harc
    obtain ⟨w⟩ := harc.2 W (by dsimp [taboo]; omega)
    exact ⟨w.drcForget, w.drcForget_disjoint⟩
  obtain ⟨w, wA, ww⟩ := drc_greedy_pack (D := D) A 16
    (fun j d => Whole.drcFoot d) (fun _ d => d.card_drcFoot.le) hnew
  exact ⟨⟨y, x, hinj, w, wA, ww⟩⟩

end E713.Port
