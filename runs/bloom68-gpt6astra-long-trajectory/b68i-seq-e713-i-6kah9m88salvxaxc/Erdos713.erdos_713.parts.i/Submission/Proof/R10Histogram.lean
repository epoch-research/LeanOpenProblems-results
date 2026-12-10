import Submission.Proof.R10Counts
import Submission.Proof.ScalarCertificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset ActualContext
namespace Density160
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V]

/-- Exact census of the ordered off-diagonal allowance, not independence. -/
theorem sum_pairBonus_off (D : Finset V) (r : V → ℕ) (hr : ∀ y ∈ D, 1 ≤ r y) :
    (∑ y ∈ D, ∑ v ∈ D.erase y, pairBonus (r y) (r v)) =
      countRank D r 2 * (countRank D r 2-1) +
        2*countRank D r 2*(D.card-countRank D r 1-countRank D r 2) +
        2*countRank D r 3*(countRank D r 3-1) := by
  let n₁ := countRank D r 1
  let n₂ := countRank D r 2
  let n₃ := countRank D r 3
  let nh := (D.filter (fun y => 3 ≤ r y)).card
  have hcounts : D.card = n₁+n₂+nh := by
    have hi (y : V) (hy : y ∈ D) : (1 : ℕ) =
        (if r y=1 then 1 else 0) + (if r y=2 then 1 else 0) + (if 3≤r y then 1 else 0) := by
      have hp := hr y hy
      by_cases h1 : r y=1
      · simp [h1]
      by_cases h2 : r y=2
      · simp [h2]
      have h3 : 3≤r y := by omega
      simp [h1,h2,h3]
    have hs := sum_congr rfl hi
    simpa [countRank,n₁,n₂,nh,sum_add_distrib,sum_boole] using hs
  have htwo : (∑ y ∈ D, if 2≤r y then 1 else 0) = n₂+nh := by
    have hi (y : V) : (if 2≤r y then 1 else 0 : ℕ) =
        (if r y=2 then 1 else 0)+(if 3≤r y then 1 else 0) := by
      by_cases h2 : r y=2
      · simp [h2]
      by_cases h3 : 3≤r y
      · have hh : 2≤r y := by omega
        simp [h2,h3,hh]
      have hh : ¬ 2≤r y := by omega
      simp [h2,h3,hh]
    simp_rw [hi, sum_add_distrib]
    simp [n₂,nh,countRank,sum_boole]
  have hall : (∑ y ∈ D, ∑ v ∈ D, pairBonus (r y) (r v)) =
      n₂*(n₂+nh) + nh*n₂ + 2*n₃^2 := by
    simp only [pairBonus, sum_add_distrib]
    simp_rw [← mul_sum, ← sum_mul]
    rw [htwo]
    simp [n₂,n₃,nh,countRank,sum_boole,pow_two,mul_assoc]
  have hdiag : (∑ y ∈ D, pairBonus (r y) (r y)) = n₂+2*n₃ := by
    have hi (k : ℕ) : pairBonus k k = (if k=2 then 1 else 0)+2*(if k=3 then 1 else 0) := by
      by_cases h2 : k=2
      · subst k; decide
      by_cases h3 : k=3
      · subst k; decide
      simp [pairBonus,h2,h3]
    simp_rw [hi,sum_add_distrib,← mul_sum]
    simp [n₂,n₃,countRank,sum_boole]
  have hsplit : (∑ y ∈ D, ∑ v ∈ D.erase y, pairBonus (r y) (r v)) + (n₂+2*n₃) =
      n₂*(n₂+nh) + nh*n₂ + 2*n₃^2 := by
    rw [← hdiag, ← sum_add_distrib]
    calc
      _ = ∑ y ∈ D, ∑ v ∈ D, pairBonus (r y) (r v) := by
        apply sum_congr rfl; intro y hy
        exact sum_erase_add _ _ hy
      _ = _ := hall
  have hpoly (a : ℕ) : a*(a-1)+a = a^2 := by
    cases a with
    | zero => simp
    | succ a => simp only [Nat.add_sub_cancel]; ring
  have he : D.card - n₁ - n₂ = nh := by omega
  change _ = n₂*(n₂-1)+2*n₂*(D.card-n₁-n₂)+2*n₃*(n₃-1)
  rw [he]
  nlinarith [hpoly n₂,hpoly n₃]

/-- Includes all full-support rows at size three, in particular K3,3. -/
theorem small_sigma_envelope (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    {x : V} {D : Finset V} (hD : D ∈ parts J H x) (hc : PatchClean J H (x,D)) :
    sigma J H x D ≤ excess D (fun y => (cell J H y x).card) +
      countRank D (fun y => (cell J H y x).card) 2 * (countRank D (fun y => (cell J H y x).card) 2-1) +
        2*countRank D (fun y => (cell J H y x).card) 2*
          (D.card-countRank D (fun y => (cell J H y x).card) 1-countRank D (fun y => (cell J H y x).card) 2) +
        2*countRank D (fun y => (cell J H y x).card) 3 * (countRank D (fun y => (cell J H y x).card) 3-1) := by
  let r : V → ℕ := fun y => (cell J H y x).card
  have hp (y : V) (hy : y ∈ D) : 1 ≤ r y := by
    have hxy := (J.mem_neighborFinset x y).mp (parts_subset_neighbors hD hy)
    exact card_pos.mpr ⟨x,cell_self hxy.symm⟩
  have hb : sigma J H x D ≤ excess D r + ∑ y ∈ D, ∑ v ∈ D.erase y, pairBonus (r y) (r v) := by
    rw [sigma_pair_sum J H x D (parts_subset_neighbors hD), excess, ← sum_add_distrib]
    apply sum_le_sum
    intro y hy
    rw [← sum_erase_add _ _ hy]
    have hdiag : overlap (cell J H y x) (cell J H y x) - 1 = r y - 1 := by simp [overlap,r]
    rw [hdiag, add_comm]
    apply Nat.add_le_add_left
    apply sum_le_sum
    intro v hv
    have hvm := (mem_erase.mp hv).2
    have hyv : y ≠ v := (mem_erase.mp hv).1.symm
    exact pairClean_overlap_bound (columns_clean J H hcl hD hc hy hvm hyv) (hp y hy) (hp v hvm)
  rw [sum_pairBonus_off D r hp] at hb
  simpa [r,add_assoc] using hb

end
end Density160
