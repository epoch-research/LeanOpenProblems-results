import Submission.Proof.Work6.Defs

/-! Subset-product support reassembly for the exact summed error. -/
namespace LocalBrun6
open Finset

theorem errSum_step (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (P B U : Finset ℕ) (r D K : ℕ)
    (hPB : Disjoint P B) (hK : ∀ p ∈ B, p ≤ K) (hK₁ : 1 ≤ K) :
    (∑ j ∈ range (r+1), ∑ J ∈ B.powersetCard j, errSum e P (U ∪ J) D) ≤
      errSum e (P ∪ B) U (D * K^r) := by
  classical
  let F := B.powerset.filter (fun J => J.card < r+1)
  let Q := P.powerset.filter (fun L => modProd L ≤ D)
  let C := F ×ˢ Q
  let u (a : Finset ℕ × Finset ℕ) := a.1 ∪ a.2
  have hmem {a : Finset ℕ × Finset ℕ} (ha : a ∈ C) :
      a.1 ⊆ B ∧ a.1.card ≤ r ∧ a.2 ⊆ P ∧ modProd a.2 ≤ D := by
    obtain ⟨h1, h2⟩ := mem_product.mp ha
    exact ⟨mem_powerset.mp (mem_filter.mp h1).1, Nat.le_of_lt_succ (mem_filter.mp h1).2,
      mem_powerset.mp (mem_filter.mp h2).1, (mem_filter.mp h2).2⟩
  have hB_eq (a) (ha : a ∈ C) : u a ∩ B = a.1 := by
    have h := hmem ha
    dsimp only [u]
    rw [union_inter_distrib_right, inter_eq_left.mpr h.1,
      disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left h.2.2.1 hPB), union_empty]
  have hP_eq (a) (ha : a ∈ C) : u a ∩ P = a.2 := by
    have h := hmem ha
    dsimp only [u]
    rw [union_inter_distrib_right, inter_eq_left.mpr h.2.2.1,
      disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left h.1 hPB.symm), empty_union]
  have hinj : Set.InjOn u (↑C) := by
    intro a ha b hb hab
    refine Prod.ext ?_ ?_
    · rw [← hB_eq a ha, ← hB_eq b hb, hab]
    · rw [← hP_eq a ha, ← hP_eq b hb, hab]
  have hsub : C.image u ⊆ (P ∪ B).powerset.filter (fun M => modProd M ≤ D * K^r) := by
    intro M hM
    rcases mem_image.mp hM with ⟨⟨J,L⟩, ha, rfl⟩
    obtain ⟨hj, hrj, hl, hdl⟩ := hmem ha
    have hJ : modProd J ≤ K^r := calc
      _ ≤ ∏ _ ∈ J, K := prod_le_prod' fun i hi => hK i (hj hi)
      _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right hK₁ hrj
    have hd : Disjoint J L := disjoint_of_subset_right hl (disjoint_of_subset_left hj hPB.symm)
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · dsimp only [u]; rw [union_comm J L]; exact union_subset_union hl hj
    · dsimp only [u]; rw [modProd, prod_union hd, mul_comm]; exact Nat.mul_le_mul hdl hJ
  calc
    _ = ∑ J ∈ F, errSum e P (U ∪ J) D := by
      simpa only [F, powersetCard_eq_filter, mem_range] using
        sum_fiberwise_eq_sum_filter B.powerset (range (r+1)) card (fun J => errSum e P (U ∪ J) D)
    _ = ∑ a ∈ C, e (modProd (U ∪ u a)) := by
      rw [sum_product]; simp only [errSum, Q, u, union_assoc]
    _ = ∑ M ∈ C.image u, e (modProd (U ∪ M)) := (sum_image (f := fun M ↦ e (modProd (U ∪ M))) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => he _

end LocalBrun6
