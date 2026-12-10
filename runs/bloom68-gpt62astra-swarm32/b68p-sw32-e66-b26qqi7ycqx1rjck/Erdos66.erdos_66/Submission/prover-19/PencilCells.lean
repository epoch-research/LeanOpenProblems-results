import Submission.PencilRoots

/-! # Disjoint raw cells for the punctured pencil and its vertical patch -/

namespace Erdos66.Pencil

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

abbrev Idx (U V : Finset F) := (↥U) ⊕ (↥V)

noncomputable def cell (U V : Finset F) : Idx U V → Finset (F × F)
  | .inl u => old (u:F)
  | .inr v => {(0,(v:F))}

def cellColor {h : ℕ} {U V : Finset F} (c : F → Fin h) : Idx U V → (F × F) → Fin h
  | .inl u, x => c (x.1 / (u:F))
  | .inr _, _ => c 0

omit [Field F] [Fintype F] [DecidableEq F] in
theorem idx_card (U V : Finset F) : Fintype.card (Idx U V) = U.card + V.card := by
  simp [Idx]

theorem cellUnion (U V : Finset F) : univ.biUnion (cell U V) = U.biUnion old ∪ V.image (fun y => (0,y)) := by
  classical
  ext x
  simp only [mem_biUnion, mem_union, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨i, hi⟩
    rcases i with u|v
    · exact Or.inl ⟨u,u.property, hi⟩
    · exact Or.inr ⟨v,v.property,(mem_singleton.mp hi).symm⟩
  · rintro (⟨u,hu,hx⟩|⟨v,hv,rfl⟩)
    · exact ⟨.inl ⟨u,hu⟩, hx⟩
    · exact ⟨.inr ⟨v,hv⟩, mem_singleton_self _⟩

theorem cell_sep {U V : Finset F} (hU : ∀ u∈U, u ≠ 0) {i j : Idx U V} {x}
    (hi : x ∈ cell U V i) (hj : x ∈ cell U V j) : i=j := by
  rcases i with i|i <;> rcases j with j|j
  · by_contra he
    have hd := old_disjoint (hU i i.property) (hU j j.property)
      (fun h => he (congrArg Sum.inl (Subtype.ext h)))
    exact disjoint_left.mp hd hi hj
  · have hj := mem_singleton.mp hj
    exact (False.elim ((mem_old.mp hi).1 (congrArg Prod.fst hj)))
  · have hi := mem_singleton.mp hi
    exact (False.elim ((mem_old.mp hj).1 (congrArg Prod.fst hi)))
  · have he := (mem_singleton.mp hi).symm.trans (mem_singleton.mp hj)
    exact congrArg Sum.inr (Subtype.ext (congrArg Prod.snd he))

private theorem cnt_single_left_le_one {G : Type*} [AddGroup G] [DecidableEq G]
    (A : Finset G) {a n : G} {B : Finset G} (hB : B ⊆ {a}) : cnt B A n ≤ 1 :=
  calc cnt B A n ≤ B.card := card_filter_le ..
       _ ≤ ({a}:Finset G).card := card_le_card hB
       _ = _ := card_singleton _

private theorem cnt_single_right_le_one {G : Type*} [AddGroup G] [DecidableEq G]
    (A : Finset G) {a n : G} {B : Finset G} (hB : B ⊆ {a}) : cnt A B n ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  exact sub_right_inj.mp ((mem_singleton.mp (hB (mem_filter.mp hx).2)).trans
    (mem_singleton.mp (hB (mem_filter.mp hy).2)).symm)

theorem cell_raw {U V : Finset F} (hF : ringChar F ≠ 2) (hU : ∀ u∈U, u ≠ 0)
    (hUV : ∀ u∈U, ∀ v∈U, u+v ≠ 0) (i j : Idx U V) (n : F×F) :
    cnt (cell U V i) (cell U V j) n ≤ 2 := by
  rcases i with u|v
  · rcases j with w|w
    · exact cnt_old_le_two hF u w n (hU u u.property) (hU w w.property) (hUV u u.property w w.property)
    · exact (cnt_single_right_le_one _ (a := (0,(w:F))) Subset.rfl).trans one_le_two
  · exact (cnt_single_left_le_one _ (a := (0,(v:F))) Subset.rfl).trans one_le_two

/-- Separation of endpoint colours for each ordered pair of distinct old slopes. -/
def Separating {h : ℕ} (U : Finset F) (c : F → Fin h) : Prop :=
  ∀ u∈U, ∀ v∈U, u ≠ v → ∀ m d : F, d ≠ 0 → c (m+d) = c (m-d) → c (m+(u/v)*d) ≠ c (m-(u/v)*d)

theorem cell_light {U V : Finset F} {h : ℕ} (c : F → Fin h) (h2 : (2:F) ≠ 0)
    (hU : ∀ u∈U, u ≠ 0) (hc : Separating U c) (i j : Idx U V) (hij : i ≠ j)
    (a b : Fin h) (n : F×F) :
    cnt ((cell U V i).filter fun x => cellColor c i x = a)
        ((cell U V j).filter fun x => cellColor c j x = b) n ≤ 1 := by
  rcases i with u|v
  · rcases j with w|w
    · have huw : (u:F) ≠ w := fun hf => hij (congrArg Sum.inl (Subtype.ext hf))
      exact cnt_old_refined_le_one c h2 (hU u u.property) (hU w w.property)
        (hc u u.property w w.property huw) n a b
    · exact cnt_single_right_le_one _ (Finset.filter_subset _ {(0,(w:F))})
  · exact cnt_single_left_le_one _ (Finset.filter_subset _ {(0,(v:F))})

theorem cell_section {U V : Finset F} (hU : ∀ u∈U, u ≠ 0) (i : Idx U V) (y:F) :
    ((cell U V i).filter fun q => q.2=y).card ≤ 2 := by
  rcases i with u|v
  · exact old_section_le_two (u:F) y (hU u u.property)
  · exact (card_filter_le _ _).trans ((card_singleton (0,(v:F))).le.trans one_le_two)

omit [Fintype F] in
/-- Equal-raw patch self-pairs cost at most one in all, not one per patch point. -/
theorem patch_self (V : Finset F) (h2 : (2 : F) ≠ 0) (n : F×F) :
    (∑ v : ↥V, cnt {(0,(v:F))} {(0,(v:F))} n) ≤ 1 := by
  classical
  calc
    _ ≤ ∑ v : ↥V, if (2:F)*(v:F)=n.2 then 1 else 0 := by
      apply sum_le_sum
      intro v _
      by_cases hv : (2:F)*(v:F)=n.2
      · rw [if_pos hv]
        exact cnt_single_left_le_one _ Subset.rfl
      · rw [if_neg hv]
        have hne : n - (0,(v:F)) ≠ (0,(v:F)) := by
          intro he
          have hy : n.2 - (v:F) = v := congrArg Prod.snd he
          exact hv (by linear_combination -hy)
        simp [cnt,hne]
    _ = (V.filter fun v => (2:F)*v=n.2).card := by rw [card_filter]; apply sum_coe_sort V (fun v => if 2*v=n.2 then 1 else 0)
    _ ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      exact mul_left_cancel₀ h2 ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem cell_self {U V : Finset F} (hF : ringChar F ≠ 2) (h2 : (2:F)≠0)
    (hU : ∀ u∈U, u ≠ 0) (hUV : ∀ u∈U, ∀ v∈U, u+v ≠ 0) (n : F×F) :
    (∑ i : Idx U V, cnt (cell U V i) (cell U V i) n) ≤ 2*U.card+1 := by
  classical
  rw [Fintype.sum_sum_type]
  apply Nat.add_le_add _ (patch_self V h2 n)
  calc
    _ ≤ ∑ _u : ↥U, 2 := sum_le_sum fun u _ => cell_raw hF hU hUV (.inl u) (.inl u) n
    _ = _ := by simp [Nat.mul_comm]

end Erdos66.Pencil
