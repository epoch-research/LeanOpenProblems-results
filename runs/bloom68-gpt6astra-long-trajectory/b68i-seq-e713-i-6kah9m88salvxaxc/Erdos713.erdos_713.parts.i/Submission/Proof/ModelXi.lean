import Submission.Proof.Triple126Endpoint
import Submission.Proof.ContextHCharge
import Submission.Proof.ModelApi

/-! Exact transport of the ordered-distinct-pair excess, including isolated vertices.
The R109 double sum is identified with the unchanged R98/R22 subtype sum. -/
open Finset
open scoped BigOperators
set_option maxHeartbeats 0

namespace TripleCore.GraphRepair
open ActualContext
variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- The finset and original subtype definitions count the same common neighbors. -/
theorem codeg_eq_original (B : SimpleGraph V) [DecidableRel B.Adj] (u v : V) :
    codeg B u v = BoundaryCriterionDepFanoWeakPair.codegree B u v := by
  classical
  unfold codeg BoundaryCriterionDepFanoWeakPair.codegree
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp

/-- No replacement moment: this is exactly the original ordered Xi. -/
theorem Xi_eq_original (B : SimpleGraph V) [DecidableRel B.Adj] :
    Xi B = BoundaryCriterionDepFanoWeakPair.Xi B := by
  classical
  unfold Xi BoundaryCriterionDepFanoWeakPair.Xi BoundaryCriterionDepFanoWeakPair.Pair
  rw [← Finset.sum_subtype (univ.filter fun p : V × V => p.1 ≠ p.2) (by simp)
    (fun p => BoundaryCriterionDepFanoWeakPair.codegree B p.1 p.2 - 1)]
  simp only [sum_filter, Fintype.sum_prod_type, codeg_eq_original]

/-- Ordinary graph isomorphisms preserve actual common-neighbor counts. -/
theorem codeg_iso {A : SimpleGraph U} {B : SimpleGraph V}
    [DecidableRel A.Adj] [DecidableRel B.Adj] (e : A ≃g B) (u v : U) :
    codeg A u v = codeg B (e u) (e v) := by
  classical
  rw [codeg_eq_original, codeg_eq_original]
  unfold BoundaryCriterionDepFanoWeakPair.codegree
  simp only [← Nat.card_eq_fintype_card]
  let f : {z // A.Adj u z ∧ A.Adj v z} ≃ {z // B.Adj (e u) z ∧ B.Adj (e v) z} :=
    { toFun := fun z => ⟨e z.val, e.map_rel_iff.mpr z.property.1, e.map_rel_iff.mpr z.property.2⟩
      invFun := fun z => ⟨e.symm z.val, by simpa using e.symm.map_rel_iff.mpr z.property.1,
        by simpa using e.symm.map_rel_iff.mpr z.property.2⟩
      left_inv := fun z => Subtype.ext (e.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (e.apply_symm_apply z.val) }
  exact Nat.card_congr f

/-- Xi is invariant under arbitrary ordinary relabeling, not only a chosen packet order. -/
theorem Xi_iso {A : SimpleGraph U} {B : SimpleGraph V}
    [DecidableRel A.Adj] [DecidableRel B.Adj] (e : A ≃g B) : Xi A = Xi B := by
  unfold Xi
  apply Fintype.sum_equiv e.toEquiv
  intro u
  apply Fintype.sum_equiv e.toEquiv
  intro v
  change (if u ≠ v then codeg A u v - 1 else 0) =
    (if e u ≠ e v then codeg B (e u) (e v) - 1 else 0)
  simp only [codeg_iso e, ne_eq, e.injective.eq_iff]

/-- For an induced embedding with only isolated vertices outside its image,
no common neighbor can escape the image. -/
theorem codeg_isolated_extension {A : SimpleGraph U} {B : SimpleGraph V}
    [DecidableRel A.Adj] [DecidableRel B.Adj] (e : U ↪ V)
    (hadj : ∀ u v, B.Adj (e u) (e v) ↔ A.Adj u v)
    (hiso : ∀ x, x ∉ Set.range e → ∀ y, ¬ B.Adj x y) (u v : U) :
    codeg A u v = codeg B (e u) (e v) := by
  classical
  rw [codeg_eq_sum, codeg_eq_sum]
  apply Fintype.sum_of_injective e e.injective
  · intro x hx
    have hn : ¬ B.Adj (e u) x := fun h => hiso x hx (e u) h.symm
    simp only [hn, false_and, if_false]
  · intro x
    simp only [hadj]

/-- Adding any number of isolated vertices preserves Xi exactly. Empty types
and isolated pairs are included; no nonemptiness or positivity is assumed. -/
theorem Xi_isolated_extension {A : SimpleGraph U} {B : SimpleGraph V}
    [DecidableRel A.Adj] [DecidableRel B.Adj] (e : U ↪ V)
    (hadj : ∀ u v, B.Adj (e u) (e v) ↔ A.Adj u v)
    (hiso : ∀ x, x ∉ Set.range e → ∀ y, ¬ B.Adj x y) : Xi A = Xi B := by
  classical
  have hz (x : V) (hx : x ∉ Set.range e) (y : V) : codeg B x y = 0 := by
    rw [codeg_eq_sum]
    simp [hiso x hx]
  have hzs (x : V) (hx : x ∉ Set.range e) (y : V) : codeg B y x = 0 := by
    rw [codeg_eq_sum]
    simp [hiso x hx]
  unfold Xi
  apply Fintype.sum_of_injective e e.injective
  · intro x hx
    simp [hz x hx]
  · intro u
    apply Fintype.sum_of_injective e e.injective
    · intro y hy
      simp [hzs y hy]
    · intro v
      rw [codeg_isolated_extension e hadj hiso]
      simp only [e.injective.ne_iff]

end TripleCore.GraphRepair
