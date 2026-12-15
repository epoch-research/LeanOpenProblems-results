import Submission.Critical

/-!
# Simultaneous bounds on vertex and length weights

A critical configuration satisfies a Hall condition, giving a weighted form of
its distance-set bound. No sign constraint on either weight function is needed.
-/

open EuclideanGeometry Finset
namespace Erdos89

/-- If `g` bounds sums of vertex scores along edges of each length, its average
on lengths is at least twice the average vertex score. -/
theorem Critical.sum_edge_bound {P : Finset ℝ²} (h : Critical P)
    (f : ℝ² → ℝ) (g : ℝ → ℝ)
    (hg : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → f p + f q ≤ g (dist p q)) :
    2 * (distinctDistances P : ℝ) * (∑ p ∈ P, f p) ≤
      (#P : ℝ) * ∑ d ∈ distanceSet P, g d := by
  classical
  have hn := h.size
  have h2 : 1 < #P := by omega
  obtain ⟨a,ha,hfa⟩ := exists_max_image P f (card_pos.mp (by omega))
  have hep : (P.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  obtain ⟨b,hbe,hfb⟩ := exists_max_image (P.erase a) f hep
  obtain ⟨hba,hb⟩ := mem_erase.mp hbe
  have hab := Ne.symm hba
  have hmax := hfa b hb
  let σ := Equiv.swap a b
  let u := fun p => f p + f (σ p)
  have hu : ∀ p ∈ P, u p ≤ g (dist a b) := by
    intro p hp
    apply le_trans _ (hg a ha b hb hab)
    by_cases hpa : p = a
    · simp [hpa,u,σ]
    by_cases hpb : p = b
    · simp [hpb,u,σ,add_comm]
    rw [show u p = f p + f p by simp [u,σ,Equiv.swap_apply_of_ne_of_ne hpa hpb]]
    exact add_le_add (hfa _ hp) (hfb _ (mem_erase.mpr ⟨hpa,hp⟩))
  have huv : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → u p ≤ g (dist p q) ∨ u q ≤ g (dist p q) := by
    intro p hp q hq hpq
    have hm := hg p hp q hq hpq
    by_cases hpa : p = a
    · subst p
      by_cases hqb : q = b
      · subst q; exact Or.inl (hu _ ha)
      right
      simp only [u,σ,Equiv.swap_apply_of_ne_of_ne (Ne.symm hpq) hqb]
      linarith [hfa q hq]
    by_cases hqa : q = a
    · subst q
      by_cases hpb : p = b
      · subst p; rw [dist_comm]; exact Or.inl (hu _ hb)
      left
      simp only [u,σ,Equiv.swap_apply_of_ne_of_ne hpa hpb]
      exact (add_le_add le_rfl (hfa _ hp)).trans hm
    have hpm := hfb p (mem_erase.mpr ⟨hpa,hp⟩)
    have hqm := hfb q (mem_erase.mpr ⟨hqa,hq⟩)
    by_cases hpb : p = b
    · subst p
      right
      simp only [u,σ,Equiv.swap_apply_of_ne_of_ne hqa (Ne.symm hpq)]
      linarith
    by_cases hqb : q = b
    · subst q
      left
      simp only [u,σ,Equiv.swap_apply_of_ne_of_ne hpa hpb]
      linarith
    simp only [u,σ,Equiv.swap_apply_of_ne_of_ne hpa hpb,Equiv.swap_apply_of_ne_of_ne hqa hqb]
    rcases le_total (f p) (f q) with hx | hx
    · left; linarith
    · right; linarith
  let S := P ×ˢ distanceSet P
  let T : ↥S → Finset (ℝ² × ℝ) := fun i => S.filter fun j => u i.val.1 ≤ g j.2
  have hall : ∀ X : Finset ↥S, #X ≤ #(X.biUnion T) := by
    intro X
    by_cases hx : X.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp hx]
    let Q := X.image (fun i => i.val.1)
    have hQP : Q ⊆ P := by
      intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact (mem_product.mp i.prop).1
    have hc : #X ≤ #Q * distinctDistances P := by
      rw [distinctDistances, ← card_product]
      refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
      intro i hi
      exact mem_product.mpr ⟨mem_image_of_mem (fun j : ↥S => j.val.1) hi,
        (mem_product.mp i.prop).2⟩
    by_cases hq : 2 ≤ #Q
    · have hsub : P ×ˢ distanceSet Q ⊆ X.biUnion T := by
        rintro ⟨p,d⟩ hp
        obtain ⟨hp,hd⟩ := mem_product.mp hp
        obtain ⟨⟨r,s⟩,hrs,rfl⟩ := mem_image.mp hd
        obtain ⟨hr,hs,hne⟩ := mem_offDiag.mp hrs
        have hm := hQP hr
        have hm' := hQP hs
        have hmS : (p,dist r s) ∈ S := mem_product.mpr ⟨hp,mem_image.mpr
          ⟨(r,s),mem_offDiag.mpr ⟨hm,hm',hne⟩,rfl⟩⟩
        rcases huv _ hm _ hm' hne with he | he
        · obtain ⟨i,hi,hi'⟩ := mem_image.mp hr
          exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hmS,hi' ▸ he⟩⟩
        · obtain ⟨i,hi,hi'⟩ := mem_image.mp hs
          exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hmS,hi' ▸ he⟩⟩
      refine hc.trans (le_trans ?_ (card_le_card hsub))
      rw [card_product]
      by_cases heq : Q = P
      · subst Q; simp [heq,distinctDistances]
      exact (h.dense Q hq (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hQP,heq⟩))).le
    · obtain ⟨i,hi⟩ := hx
      have hsub : P ×ˢ {dist a b} ⊆ X.biUnion T := by
        rintro ⟨p,d⟩ hp
        obtain ⟨hp,hd⟩ := mem_product.mp hp
        change d ∈ ({dist a b} : Finset ℝ) at hd
        rw [mem_singleton] at hd
        subst d
        exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_product.mpr ⟨hp,mem_image.mpr
          ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,hab⟩,rfl⟩⟩,hu _ (mem_product.mp i.prop).1⟩⟩
      refine hc.trans (le_trans ?_ (card_le_card hsub))
      rw [card_product,card_singleton,mul_one]
      have hq1 : #Q ≤ 1 := by omega
      exact (Nat.mul_le_mul_right _ hq1).trans (by rw [one_mul]; omega)
  obtain ⟨e,hei,he⟩ := (all_card_le_biUnion_card_iff_exists_injective T).mp hall
  have heq : univ.image e = S := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact (mem_filter.mp (he i)).1
    · rw [card_image_of_injective _ hei, card_univ, Fintype.card_coe]
  have hsum : ∑ i ∈ S, u i.1 ≤ ∑ j ∈ S, g j.2 := calc
    _ = ∑ i : ↥S, u i.val.1 := (sum_coe_sort S (fun i => u i.1)).symm
    _ ≤ ∑ i : ↥S, g (e i).2 := sum_le_sum fun i _ => (mem_filter.mp (he i)).2
    _ = ∑ j ∈ S, g j.2 := by
      have h1 : ∑ j ∈ univ.image e, g j.2 = ∑ i : ↥S, g (e i).2 := sum_image hei.injOn
      rw [heq] at h1
      exact h1.symm
  have hσ : ∑ p ∈ P, f (σ p) = ∑ p ∈ P, f p := by
    refine sum_bijective σ σ.bijective ?_ (fun _ _ => rfl)
    intro p
    by_cases hpa : p = a
    · simp [hpa,σ,ha,hb]
    by_cases hpb : p = b
    · simp [hpb,σ,ha,hb]
    simp [σ,Equiv.swap_apply_of_ne_of_ne hpa hpb]
  simp only [S, sum_product, sum_const, nsmul_eq_mul, ← mul_sum, u, sum_add_distrib,
    hσ] at hsum
  unfold distinctDistances
  linarith

end Erdos89
