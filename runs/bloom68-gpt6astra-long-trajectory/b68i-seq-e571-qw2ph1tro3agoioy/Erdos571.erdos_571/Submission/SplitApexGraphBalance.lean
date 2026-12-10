import Submission.SplitApexGraphGeometry

/-!
# All-subset rooted balance of the actual split-apex graph

A touched old-edge path has at least one more incident edge than selected
middles. The proof below applies that fact to an ARBITRARY nonroot subset,
counts actual unordered edges via `splitEdgeEquiv`, and invokes precisely
`AlgebraicLower.Union.Balanced` on the old nonroots. It is not an average
edge/vertex calculation, and it has no parity restriction.
-/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.SplitApex
open SimpleGraph Finset RootedGraph AlgebraicLower.Union

/-- Selected interior positions of a finite path. -/
def pathMiddles (n : ℕ) (sel : Fin (n+2) → Prop) : Finset (Fin n) :=
  univ.filter (fun i => sel ⟨i.val+1,by omega⟩)

/-- Distinct path edges meeting the selection. -/
def pathIncidence (n : ℕ) (sel : Fin (n+2) → Prop) : Finset (Fin (n+1)) :=
  univ.filter (fun i => sel i.castSucc ∨ sel i.succ)

/-- The elementary expansion inequality on a path, including length one. -/
theorem path_incident_lower (n : ℕ) (sel : Fin (n+2) → Prop)
    (ht : (pathMiddles n sel).Nonempty ∨ sel 0 ∨ sel (Fin.last (n+1))) :
    (pathMiddles n sel).card + 1 ≤ (pathIncidence n sel).card := by
  let K := pathMiddles n sel
  let C := pathIncidence n sel
  have hsub : K.image Fin.succ ⊆ C := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp hi).2⟩
  by_cases hk : K.Nonempty
  · let m := K.min' hk
    have hm : m ∈ K := min'_mem K hk
    have hmC : m.castSucc ∈ C :=
      mem_filter.mpr ⟨mem_univ _,Or.inr (mem_filter.mp hm).2⟩
    have hnot : m.castSucc ∉ K.image Fin.succ := by
      intro h
      obtain ⟨j,hj,hj'⟩ := mem_image.mp h
      have hle : m ≤ j := min'_le K j hj
      have heq := congrArg Fin.val hj'
      simp only [Fin.val_succ,Fin.val_castSucc] at heq
      have hle' : m.val ≤ j.val := hle
      omega
    have hcard := card_le_card (show insert m.castSucc (K.image Fin.succ) ⊆ C from
      insert_subset_iff.mpr ⟨hmC,hsub⟩)
    rw [card_insert_of_notMem hnot,card_image_of_injective _ (Fin.succ_injective _)] at hcard
    exact hcard
  · have hzero : K = ∅ := not_nonempty_iff_eq_empty.mp hk
    have hC : C.Nonempty := by
      rcases ht with ht | ht | ht
      · exact (hk ht).elim
      · refine ⟨0,mem_filter.mpr ⟨mem_univ _,Or.inl ?_⟩⟩
        exact ht
      · refine ⟨Fin.last n,mem_filter.mpr ⟨mem_univ _,Or.inr ?_⟩⟩
        exact ht
    have hc := card_pos.mpr hC
    change K.card+1 ≤ C.card
    simp only [hzero,card_empty,zero_add]
    exact hc

/-- Integer version of the path charge used in the balance proof. -/
theorem path_weighted (n a e : ℕ) (sel : Fin (n+2) → Prop) :
    (a+(n+1)*e)*(pathMiddles n sel).card +
        (if sel 0 ∨ sel (Fin.last (n+1)) then a else 0) ≤
      (a+n*e)*(pathIncidence n sel).card := by
  have hk : (pathMiddles n sel).card ≤ n := by
    simpa using (pathMiddles n sel).card_le_univ
  have main (h : (pathMiddles n sel).Nonempty ∨ sel 0 ∨ sel (Fin.last (n+1))) :
      (a+(n+1)*e)*(pathMiddles n sel).card + a ≤
        (a+n*e)*(pathIncidence n sel).card := by
    have hc := Nat.mul_le_mul_left (a+n*e) (path_incident_lower n sel h)
    have hk' := Nat.mul_le_mul_left e hk
    nlinarith
  split_ifs with h
  · exact main (Or.inr h)
  · by_cases hK : (pathMiddles n sel).Nonempty
    · exact (Nat.le_add_right _ a).trans (main (Or.inl hK))
    · simp [not_nonempty_iff_eq_empty.mp hK]

section Rooted
variable {R U : Type*} {F : SimpleGraph (R ⊕ U)}

/-- Selection as a predicate on old vertices and subdivision middles.
Old roots can never be selected. -/
def selected (σ : F.Coloring Bool) (n : ℕ) (W : Finset (Nonroots σ n)) :
    SubVertex F σ n → Prop
  | .inl (.inl _) => False
  | .inl (.inr u) => Sum.inl u ∈ W
  | .inr z => Sum.inr z ∈ W

@[simp] theorem selected_middle (σ : F.Coloring Bool) (n : ℕ)
    (W : Finset (Nonroots σ n)) (e : OEdge F σ) (i : Fin n) :
    selected σ n W (point σ n e ⟨i.val+1,by omega⟩) ↔ Sum.inr (e,i) ∈ W := by
  rw [point_middle]
  rfl

/-- The selection really is membership in the nonroot part of the literal child. -/
theorem selected_iff (σ : F.Coloring Bool) (n : ℕ) (W : Finset (Nonroots σ n))
    (x : SubVertex F σ n) :
    selected σ n W x ↔ ∃ u ∈ W, Sum.inr u = (reorder σ n).symm (.inr x) := by
  rcases x with (r | u) | z
  · change False ↔ ∃ u ∈ W, Sum.inr u = Sum.inl (Sum.inl r)
    simp
  · change Sum.inl u ∈ W ↔ ∃ v ∈ W, Sum.inr v = Sum.inr (Sum.inl u)
    simp
  · change Sum.inr z ∈ W ↔ ∃ v ∈ W, Sum.inr v = Sum.inr (Sum.inr z)
    simp

@[simp] theorem splitEdge_chain_incident (σ : F.Coloring Bool) (n : ℕ)
    (W : Finset (Nonroots σ n)) (e : OEdge F σ) (i : Fin (n+1)) :
    (∃ u ∈ W, Sum.inr u ∈ (splitEdgeEquiv σ n (.inl (e,i))).val) ↔
      selected σ n W (point σ n e i.castSucc) ∨ selected σ n W (point σ n e i.succ) := by
  change (∃ u ∈ W, Sum.inr u ∈ s((reorder σ n).symm (.inr (point σ n e i.castSucc)),
    (reorder σ n).symm (.inr (point σ n e i.succ)))) ↔ _
  simp only [Sym2.mem_iff,exists_or,and_or_left,← selected_iff]

@[simp] theorem splitEdge_arm_incident (σ : F.Coloring Bool) (n : ℕ)
    (W : Finset (Nonroots σ n)) (u : U) :
    (∃ v ∈ W, Sum.inr v ∈ (splitEdgeEquiv σ n (.inr u)).val) ↔ Sum.inl u ∈ W := by
  change (∃ v ∈ W, Sum.inr v ∈ s(Sum.inl (Sum.inr (apex σ moving u)),
    Sum.inr (Sum.inl u))) ↔ _
  simp [Sym2.mem_iff]

variable [Fintype R] [Fintype U]

def oldSelection (σ : F.Coloring Bool) (n : ℕ) (W : Finset (Nonroots σ n)) : Finset U :=
  univ.filter (fun u => Sum.inl u ∈ W)

def oldTouched (σ : F.Coloring Bool) (n : ℕ) (W : Finset (Nonroots σ n))
    (e : OEdge F σ) : Prop :=
  selected σ n W (.inl (OEdge.left σ e)) ∨ selected σ n W (.inl (OEdge.right σ e))

omit [Fintype R] [Fintype U] in
theorem oldTouched_def (σ : F.Coloring Bool) (n : ℕ) (W : Finset (Nonroots σ n))
    (e : OEdge F σ) : oldTouched σ n W e ↔
    selected σ n W (.inl (OEdge.left σ e)) ∨ selected σ n W (.inl (OEdge.right σ e)) := Iff.rfl

omit [Fintype R] in
@[simp] theorem selected_old_iff (σ : F.Coloring Bool) (n : ℕ)
    (W : Finset (Nonroots σ n)) (v : R ⊕ U) :
    selected σ n W (.inl v) ↔ ∃ u ∈ oldSelection σ n W, Sum.inr u = v := by
  cases v <;> simp [selected,oldSelection]

omit [Fintype R] in
theorem oldTouched_iff (σ : F.Coloring Bool) (n : ℕ) (W : Finset (Nonroots σ n))
    (e : OEdge F σ) : oldTouched σ n W e ↔
      ∃ u ∈ oldSelection σ n W, Sum.inr u ∈ (OEdge.equiv σ e).val := by
  simp only [oldTouched,selected_old_iff,OEdge.equiv_val,Sym2.mem_iff,
    exists_or,and_or_left]

theorem old_incident_count (σ : F.Coloring Bool) (n : ℕ) (W : Finset (Nonroots σ n)) :
    (incidentEdges F (oldSelection σ n W)).card =
      (univ.filter (oldTouched σ n W)).card := by
  rw [← BalancedTree.card_incident_indices F (OEdge.equiv σ)]
  simp only [oldTouched_iff]

/-- Exact decomposition of the size of an arbitrary selected nonroot set. -/
theorem selection_card (σ : F.Coloring Bool) (n : ℕ) (W : Finset (Nonroots σ n)) :
    W.card = (oldSelection σ n W).card +
      ∑ e : OEdge F σ, (pathMiddles n (selected σ n W ∘ point σ n e)).card := by
  have hw : W = univ.filter (fun u => u ∈ W) := by ext; simp
  conv_lhs => rw [hw,card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [oldSelection,pathMiddles,card_filter,Function.comp_apply,selected_middle]

/-- Exact all-subset incidence, counting unordered edges ONCE. -/
theorem split_incident_count (σ : F.Coloring Bool) (n : ℕ) (W : Finset (Nonroots σ n)) :
    (incidentEdges (split σ n) W).card = (oldSelection σ n W).card +
      ∑ e : OEdge F σ, (pathIncidence n (selected σ n W ∘ point σ n e)).card := by
  rw [← BalancedTree.card_incident_indices (split σ n) (splitEdgeEquiv σ n) W,
    card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [splitEdge_chain_incident,splitEdge_arm_incident,oldSelection,pathIncidence,
    card_filter,Function.comp_apply]
  simp only [Nat.add_comm]
  congr 1
  apply sum_congr rfl
  intro u _
  by_cases h : Sum.inl u ∈ W <;> simp [h]

/-- **ALL-SUBSET balance preservation for the actual graph**, for every length.
Neither a tree hypothesis nor strict balance nor `e ≥ a` is needed. -/
theorem split_balanced (σ : F.Coloring Bool) (n : ℕ) (hbal : Balanced F) :
    Balanced (split σ n) := by
  intro W
  let a := Fintype.card U
  let e := F.edgeFinset.card
  have hpath (d : OEdge F σ) := path_weighted n a e (selected σ n W ∘ point σ n d)
  have hsum := sum_le_sum (fun d (_ : d ∈ (univ : Finset (OEdge F σ))) => hpath d)
  simp only [Function.comp_apply,point_zero,point_last] at hsum
  simp_rw [← oldTouched_def] at hsum
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hsum
  have hi : (∑ d : OEdge F σ, if oldTouched σ n W d then a else 0) =
      a*(incidentEdges F (oldSelection σ n W)).card := by
    rw [old_incident_count,← sum_filter]
    simp [Nat.mul_comm]
  rw [hi] at hsum
  have hb := hbal (oldSelection σ n W)
  rw [split_edge_count,split_nonroot_count,selection_card σ n W,split_incident_count]
  change e*(oldSelection σ n W).card ≤ a*(incidentEdges F (oldSelection σ n W)).card at hb
  change ((n+1)*e+a)*((oldSelection σ n W).card + _) ≤
    (a+n*e)*((oldSelection σ n W).card + _)
  nlinarith

/-- The exact rational transformation, separated from all upper-bound issues. -/
theorem split_beta [Nonempty U] (σ : F.Coloring Bool) (n : ℕ)
    (he : 0 < F.edgeFinset.card) :
    1 - (Fintype.card (Nonroots σ n) : ℚ) / (split σ n).edgeFinset.card =
      1 / ((n : ℚ)+2-(1-(Fintype.card U : ℚ)/F.edgeFinset.card)) := by
  have ha : (0 : ℚ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have he' : (0 : ℚ) < F.edgeFinset.card := by exact_mod_cast he
  rw [split_nonroot_count,split_edge_count]
  push_cast
  have hd : ((n : ℚ)+1)*(F.edgeFinset.card : ℚ)+Fintype.card U ≠ 0 := by positivity
  have hf : (n : ℚ)+2-(1-(Fintype.card U : ℚ)/F.edgeFinset.card) =
      (((n : ℚ)+1)*(F.edgeFinset.card : ℚ)+Fintype.card U)/F.edgeFinset.card := by
    field_simp
    ring
  rw [hf,one_div_div]
  field_simp [hd]
  ring

/-- Positive-length spelling of the exact beta transformation requested for `E_ell`. -/
theorem E_beta [Nonempty U] (σ : F.Coloring Bool) {ell : ℕ} (hell : 1 ≤ ell)
    (he : 0 < F.edgeFinset.card) :
    1 - (Fintype.card (Nonroots σ (ell-1)) : ℚ) / (E σ ell).edgeFinset.card =
      1 / ((ell : ℚ)+1-(1-(Fintype.card U : ℚ)/F.edgeFinset.card)) := by
  have hn : ((ell-1 : ℕ) : ℚ)+2 = (ell : ℚ)+1 := by
    rw [Nat.cast_sub hell]
    push_cast
    ring
  simpa only [hn] using split_beta σ (ell-1) he

end Rooted
end Erdos571.SplitApex
