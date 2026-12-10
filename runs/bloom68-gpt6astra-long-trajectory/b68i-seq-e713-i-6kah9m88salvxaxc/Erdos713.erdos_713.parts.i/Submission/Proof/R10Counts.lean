import Submission.Proof.R10Star
import Submission.Proof.ContextMoments

/-! Double counting on ONE common physical row universe, including every
original vertex. Only the distinguished root is removed from row coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset ActualContext
namespace Density160
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V]

def countRank (D : Finset V) (r : V → ℕ) (k : ℕ) : ℕ := (D.filter (fun y => r y = k)).card

def excess (D : Finset V) (r : V → ℕ) : ℕ := ∑ y ∈ D, (r y - 1)

theorem sum_support_weight (J H : SimpleGraph V) (x : V) (D : Finset V)
    (hD : D ⊆ J.neighborFinset x) (w : V → ℕ) :
    (∑ z ∈ (univ : Finset V).erase x, ∑ y ∈ support J H x D z, w y) =
      ∑ y ∈ D, ((cell J H y x).card-1)*w y := by
  simp only [support, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  have hx : x ∈ cell J H y x := cell_self ((J.mem_neighborFinset x y).mp (hD hy)).symm
  rw [← sum_filter]
  have he : ((univ.erase x).filter (fun z => z ∈ cell J H y x)) = (cell J H y x).erase x := by
    ext z; simp [and_comm]
  rw [he, sum_const, nsmul_eq_mul, card_erase_of_mem hx]
  simp

theorem sum_support_card (J H : SimpleGraph V) (x : V) (D : Finset V)
    (hD : D ⊆ J.neighborFinset x) :
    (∑ z ∈ (univ : Finset V).erase x, (support J H x D z).card) =
      excess D (fun y => (cell J H y x).card) := by
  simpa [excess] using sum_support_weight J H x D hD (fun _ => 1)

theorem sigma_pair_sum (J H : SimpleGraph V) (x : V) (D : Finset V)
    (hD : D ⊆ J.neighborFinset x) :
    sigma J H x D = ∑ y ∈ D, ∑ v ∈ D, (overlap (cell J H y x) (cell J H v x) - 1) := by
  have hrow (z : V) : (support J H x D z).card = ∑ y ∈ D,
      if z ∈ cell J H y x then 1 else 0 := by simp [support, sum_boole]
  unfold sigma
  simp_rw [hrow, pow_two, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  have hx : x ∈ cell J H y x ∩ cell J H v x := mem_inter.mpr
    ⟨cell_self ((J.mem_neighborFinset x y).mp (hD hy)).symm,
     cell_self ((J.mem_neighborFinset x v).mp (hD hv)).symm⟩
  have he : (∑ z ∈ univ.erase x, (if z ∈ cell J H y x then 1 else 0) *
      (if z ∈ cell J H v x then 1 else 0)) = ((cell J H y x ∩ cell J H v x).erase x).card := by
    calc
      _ = ∑ z ∈ univ.erase x, if z ∈ cell J H y x ∩ cell J H v x then 1 else 0 := by
        apply sum_congr rfl; intro z hz
        by_cases hy : z ∈ cell J H y x <;> by_cases hv : z ∈ cell J H v x <;> simp [hy,hv]
      _ = _ := by
        rw [sum_boole]
        apply congrArg Finset.card
        ext z; simp [and_assoc,and_left_comm,and_comm]
  rw [he, card_erase_of_mem hx]
  rfl

theorem sigma_cap (J H : SimpleGraph V) {x : V} {D : Finset V}
    (hD : D ∈ parts J H x) (hr : RankBound J H 10) :
    sigma J H x D ≤ 9*D.card^2 := by
  have hrow (z : V) : (support J H x D z).card ≤ D.card := card_le_card (filter_subset _ _)
  have htotal := sum_support_card J H x D (parts_subset_neighbors hD)
  have hinc : excess D (fun y => (cell J H y x).card) ≤ 9*D.card := by
    unfold excess
    calc
      _ ≤ ∑ _y ∈ D, 9 := by
        apply sum_le_sum; intro y hy
        have hxy := (J.mem_neighborFinset x y).mp (parts_subset_neighbors hD hy)
        have h := Mask28.Patch.cell_rank J H 10 hr hxy.symm
        change (cell J H y x).card - 1 ≤ 9
        omega
      _ = _ := by simp [mul_comm]
  calc
    _ ≤ ∑ z ∈ univ.erase x, D.card*(support J H x D z).card := by
      apply sum_le_sum; intro z hz
      simpa [pow_two] using Nat.mul_le_mul_right (support J H x D z).card (hrow z)
    _ = D.card * excess D (fun y => (cell J H y x).card) := by rw [← mul_sum, htotal]
    _ ≤ D.card*(9*D.card) := Nat.mul_le_mul_left _ hinc
    _ = _ := by ring

theorem pairCharge_balance (r : ℕ) : (r-1)*pairCharge r =
    2*((if r=2 then 1 else 0)+(if r=3 then 1 else 0)) := by
  by_cases h2 : r=2
  · subst r; decide
  by_cases h3 : r=3
  · subst r; decide
  simp [pairCharge,h2,h3]

/-- A weaker envelope than the exact component histogram bound, but sufficient
for the SAME sharp phi certificate. Every pair row is funded by rank2/rank3
incidences, not by invented independent reverse ranks. -/
theorem large_sigma_envelope (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    {x : V} {D : Finset V} (hD : D ∈ parts J H x) (hc : PatchClean J H (x,D))
    (hlarge : 4 ≤ D.card) :
    sigma J H x D ≤ excess D (fun y => (cell J H y x).card) +
      2*(countRank D (fun y => (cell J H y x).card) 2 +
        countRank D (fun y => (cell J H y x).card) 3) := by
  have hs := sum_le_sum (s := (univ : Finset V).erase x) (fun z hz =>
    large_row_charge J H hcl hD hc hlarge (mem_erase.mp hz).1)
  rw [sum_add_distrib, sum_support_card J H x D (parts_subset_neighbors hD),
    sum_support_weight J H x D (parts_subset_neighbors hD)] at hs
  simp_rw [pairCharge_balance] at hs
  simp_rw [mul_add] at hs
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  simpa [sigma,countRank, sum_boole, mul_add] using hs

/-- Ordered off-diagonal intersection allowance. All three terms are disjoint. -/
def pairBonus (r t : ℕ) : ℕ :=
  (if r=2 then 1 else 0)*(if 2≤t then 1 else 0) +
  (if 3≤r then 1 else 0)*(if t=2 then 1 else 0) +
  2*((if r=3 then 1 else 0)*(if t=3 then 1 else 0))

theorem pairClean_overlap_bound {A B : Finset V} (h : PairClean A B)
    (hA : 1 ≤ A.card) (hB : 1 ≤ B.card) :
    (A ∩ B).card - 1 ≤ pairBonus A.card B.card := by
  have ha := card_le_card (inter_subset_left : A ∩ B ⊆ A)
  have hb := card_le_card (inter_subset_right : A ∩ B ⊆ B)
  by_cases hI : (A ∩ B).card ≤ 1
  · have hz : (A ∩ B).card-1=0 := by omega
    rw [hz]; exact Nat.zero_le _
  have hA2 : 2 ≤ A.card := by omega
  have hB2 : 2 ≤ B.card := by omega
  by_cases ha2 : A.card=2
  · simp [pairBonus,ha2,hB2]; omega
  by_cases hb2 : B.card=2
  · have hA3 : 3 ≤ A.card := by omega
    simp [pairBonus,hb2,hA3]; omega
  obtain ⟨he,ha3⟩ := pairClean_rigid h (by omega) (by omega) (by omega)
  have hb3 : B.card=3 := by rw [← he]; exact ha3
  simp [pairBonus,ha3,hb3]; omega

end
end Density160
