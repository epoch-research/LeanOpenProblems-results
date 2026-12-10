import Submission.PascalHeight15
import Submission.PascalMatrix2

/-! ## The Pascal height estimate in the padded matrix coordinates. -/

namespace PascalAdapt1
open Finset Matrix PascalMatrix2 PascalHeight15

/-- The coordinate sum of a nonzero short Pascal lattice point is large. -/
theorem short_height {m a : ℕ} (hm : 0 < m) (ha : a ≤ m+1) (z : Idx m → ℤ)
    (hn : z ≠ 0) (hs : ∀ p, |(mat a hm *ᵥ z) p| ≤ 1) :
    2*(a : ℤ)-m ≤ |∑ p, (mat a hm *ᵥ z) p| := by
  classical
  let zz := valAt a hm z
  have hv (p : Idx m) : zz p.1.val p.2.val = z p := by
    simp [zz, valAt, p.1.isLt, p.2.isLt]
  have hgood (p : Idx m) (hp : p.2.val ≤ p.1.val) :
      (mat a hm *ᵥ z) p = diff zz p.1.val p.2.val := by
    rw [mulVec_mat, if_pos hp, diff, hv]
    ring
  have hbad (p : Idx m) (hp : ¬p.2.val ≤ p.1.val) : z p = 0 := by
    have hh := hs p
    rw [mulVec_mat, if_neg hp, sub_zero, abs_le] at hh
    omega
  have hits (p : Idx m) : (mat a hm *ᵥ z) p =
      if p.2.val ≤ p.1.val then diff zz p.1.val p.2.val else 0 := by
    by_cases hp : p.2.val ≤ p.1.val
    · simpa only [if_pos hp] using hgood p hp
    · simp only [mulVec_mat, if_neg hp, hbad p hp, mul_zero, sub_zero]
  have heq : (∑ p, (mat a hm *ᵥ z) p) = height m zz := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i : Fin m, ∑ j ∈ range (i.val+1), diff zz i.val j := by
        apply sum_congr rfl
        intro i _
        simp_rw [hits]
        rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ i.val then diff zz i.val j else 0), ←sum_filter]
        congr 1
        ext k
        simp only [mem_filter,mem_range]; have := i.isLt; omega
      _ = _ := Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (i+1), diff zz i j) m
  rw [heq]
  apply large ha zz
  · intro j hj
    have hh := hv (root hm)
    change zz 0 0 = z (root hm) at hh
    rw [hh]
    simp only [zz, valAt, lt_self_iff_false, ↓reduceDIte]
    split <;> split <;> omega
  · intro i hi j hj
    let p : Idx m := (⟨i,hi⟩,⟨j,by omega⟩)
    exact (hgood p hj) ▸ hs p
  · obtain ⟨p, hp⟩ : ∃ p, z p ≠ 0 := by
      by_contra! h; exact hn (funext h)
    have hp' : p.2.val ≤ p.1.val := by
      by_contra hh; exact hp (hbad p hh)
    exact ⟨p.1.val, p.1.isLt, p.2.val, hp', (hv p) ▸ hp⟩

end PascalAdapt1
