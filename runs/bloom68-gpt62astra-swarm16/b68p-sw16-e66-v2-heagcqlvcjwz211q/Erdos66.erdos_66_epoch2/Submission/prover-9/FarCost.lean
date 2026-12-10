import Submission.FarActivation
import FormalConjecturesUtil

/-! # From finite edge costs to the bipartite activation bound

The deterministic graph is a finset `E`. Choose finite vertex supports `s`, `t` with
`hE : E ⊆ s ×ˢ t`, and take the two vertex maps to be `Subtype.val`. For minimal
supports use `s := E.image Prod.fst`, `t := E.image Prod.snd`, `hE := Finset.subset_product`.
Neither the ambient index type nor the set of outcomes has to be finite.

`costs hsmall hE` gives the joint, row and column bounds in the order expected by
`FarProb.many_hits_exp`. `hits_eq hE A ω` identifies its count (unfold `FarProb.hits`)
with the number of active edges of `E`. No probability theorem is used here.
-/

namespace Erdos66.FarCost

open Finset

variable {L R M : Type*} [DecidableEq L] [DecidableEq R]
variable {s : Finset L} {t : Finset R} {E : Finset (L × R)}

/-- The relation on the two *finite subtypes*, obtained just by looking up the edge.
This is a `def`, not an `abbrev`: guarded sums over `rel` then use classical
propositional decidability, as in a theorem about an arbitrary relation. -/
def rel (E : Finset (L × R)) (u : s) (v : t) : Prop := (u.val, v.val) ∈ E

open scoped Classical in
/-- Translate the classically decided guard on a subtype edge back to decidable
membership in the given finset. These decisions need not be definitionally equal. -/
lemma ite_rel (u : s) (v : t) (a b : M) :
    (if rel E u v then a else b) = if (u.val, v.val) ∈ E then a else b := by
  by_cases he : (u.val, v.val) ∈ E <;> simp [rel, he]

section Sums

variable [AddCommMonoid M]

/-- Enumerating a supporting box and retaining its edges counts every edge exactly once. -/
lemma sum_box (hE : E ⊆ s ×ˢ t) (w : L × R → M) :
    (∑ u ∈ s, ∑ v ∈ t, if (u, v) ∈ E then w (u, v) else 0) = ∑ e ∈ E, w e := by
  rw [← sum_product s t (fun e ↦ if e ∈ E then w e else 0), sum_ite_mem, inter_eq_right.mpr hE]

open scoped Classical in
/-- The guarded sum on the product of finite subtypes is exactly the sum on `E`. -/
lemma joint_sum (hE : E ⊆ s ×ˢ t) (w : L × R → M) :
    (∑ e : s × t, if rel E e.1 e.2 then w (e.1.val, e.2.val) else 0) = ∑ e ∈ E, w e := by
  let f (u : L) (v : R) := if (u, v) ∈ E then w (u, v) else 0
  calc
    _ = ∑ e : s × t, f e.1 e.2 := sum_congr rfl (fun e _ ↦ ite_rel e.1 e.2 _ _)
    _ = ∑ u : s, ∑ v : t, f u v := Fintype.sum_prod_type _
    _ = ∑ u : s, ∑ v ∈ t, f u v := sum_congr rfl (fun u _ ↦ sum_coe_sort t (f u))
    _ = ∑ u ∈ s, ∑ v ∈ t, f u v := sum_coe_sort s (fun u ↦ ∑ v ∈ t, f u v)
    _ = _ := sum_box hE w

/-- A row can be computed on the right support instead of filtering the edge set. -/
lemma row_sum_finset (ht : ∀ e ∈ E, e.2 ∈ t) (u : L) (w : R → M) :
    (∑ v ∈ t, if (u, v) ∈ E then w v else 0) = ∑ e ∈ E with e.1 = u, w e.2 := by
  have hs : E.filter (fun e ↦ e.1 = u) ⊆ {u} ×ˢ t := by
    intro e he
    obtain ⟨he, hu⟩ := mem_filter.mp he
    exact mem_product.mpr ⟨mem_singleton.mpr hu, ht e he⟩
  simpa using sum_box hs (fun e ↦ w e.2)

/-- A column can likewise be computed on the left support. -/
lemma col_sum_finset (hs : ∀ e ∈ E, e.1 ∈ s) (v : R) (w : L → M) :
    (∑ u ∈ s, if (u, v) ∈ E then w u else 0) = ∑ e ∈ E with e.2 = v, w e.1 := by
  have ht : E.filter (fun e ↦ e.2 = v) ⊆ s ×ˢ {v} := by
    intro e he
    obtain ⟨he, hv⟩ := mem_filter.mp he
    exact mem_product.mpr ⟨hs e he, mem_singleton.mpr hv⟩
  simpa using sum_box ht (fun e ↦ w e.1)

/-- Row reindexing over the finite subtype, also valid for an unused row. -/
lemma row_sum (ht : ∀ e ∈ E, e.2 ∈ t) (u : L) (w : R → M) :
    (∑ v : t, if (u, v.val) ∈ E then w v.val else 0) = ∑ e ∈ E with e.1 = u, w e.2 :=
  (sum_coe_sort t (fun v ↦ if (u, v) ∈ E then w v else 0)).trans (row_sum_finset ht u w)

/-- Column reindexing over the finite subtype, also valid for an unused column. -/
lemma col_sum (hs : ∀ e ∈ E, e.1 ∈ s) (v : R) (w : L → M) :
    (∑ u : s, if (u.val, v) ∈ E then w u.val else 0) = ∑ e ∈ E with e.2 = v, w e.1 :=
  (sum_coe_sort s (fun u ↦ if (u, v) ∈ E then w u else 0)).trans (col_sum_finset hs v w)

end Sums

open scoped Classical in
/-- The three real inequalities, with no loss from passing to finite vertex subtypes.
For one activation cost function on a common index type, take `p = q` and `η = exp (-c)`. -/
theorem costs {p : L → ℝ} {q : R → ℝ} {η : ℝ} (h : FarActivation.Small E p q η)
    (hE : E ⊆ s ×ˢ t) :
    (∑ e : s × t, if rel E e.1 e.2 then p e.1.val * q e.2.val else 0) ≤ η ∧
    (∀ u : s, (∑ v : t, if rel E u v then q v.val else 0) ≤ η) ∧
    (∀ v : t, (∑ u : s, if rel E u v then p u.val else 0) ≤ η) := by
  refine ⟨(joint_sum hE (fun e ↦ p e.1 * q e.2)).trans_le h.total, ?_, ?_⟩
  · intro u
    simpa only [ite_rel] using
      (row_sum (fun _ he ↦ (mem_product.mp (hE he)).2) u.val q).trans_le (h.row u)
  · intro v
    simpa only [ite_rel] using
      (col_sum (fun _ he ↦ (mem_product.mp (hE he)).1) v.val p).trans_le (h.col v)

open scoped Classical in
/-- An arbitrary further edge predicate may be imposed after reindexing. -/
lemma card_filter_rel (hE : E ⊆ s ×ˢ t) (P : L × R → Prop) [DecidablePred P] :
    #(univ.filter (fun e : s × t ↦ rel E e.1 e.2 ∧ P (e.1.val, e.2.val))) = #(E.filter P) := by
  simpa only [card_filter, ite_and] using joint_sum hE (fun e ↦ if P e then 1 else (0 : ℕ))

section OneIndex

variable {I Ω K : Type*} [DecidableEq I] {s t : Finset I} {E : Finset (I × I)}

omit [DecidableEq I] in
/-- The cross-injectivity hypothesis for the two subtype inclusions. Their individual
injectivity is `Subtype.val_injective`. -/
lemma val_ne_of_disjoint (hst : Disjoint s t) (u : s) (v : t) : u.val ≠ v.val :=
  disjoint_iff_ne.mp hst _ u.property _ v.property

/-- Disjoint ranges of era labels suffice for disjointness of the minimal vertex supports. -/
lemma disjoint_images_of_ranges (tag : I → K) {S T : Set K} (hd : Disjoint S T)
    (he : ∀ e ∈ E, tag e.1 ∈ S ∧ tag e.2 ∈ T) : Disjoint (E.image Prod.fst) (E.image Prod.snd) := by
  apply disjoint_iff_ne.mpr
  intro x hx y hy hxy
  obtain ⟨e, hem, rfl⟩ := mem_image.mp hx
  obtain ⟨e', hem', rfl⟩ := mem_image.mp hy
  exact Set.disjoint_left.mp hd (he _ hem).1 (hxy ▸ (he _ hem').2)

open scoped Classical in
/-- Pointwise hit-count identity, stated with the defining filter of `FarProb.hits` so that
this deterministic module need not import the probability development. -/
lemma hits_eq (hE : E ⊆ s ×ˢ t) (A : I → Set Ω) (ω : Ω) :
    #(univ.filter (fun e : s × t ↦ rel E e.1 e.2 ∧ ω ∈ A e.1.val ∧ ω ∈ A e.2.val)) =
      #(E.filter (fun e ↦ ω ∈ A e.1 ∧ ω ∈ A e.2)) :=
  card_filter_rel hE (fun e ↦ ω ∈ A e.1 ∧ ω ∈ A e.2)

end OneIndex

end Erdos66.FarCost
