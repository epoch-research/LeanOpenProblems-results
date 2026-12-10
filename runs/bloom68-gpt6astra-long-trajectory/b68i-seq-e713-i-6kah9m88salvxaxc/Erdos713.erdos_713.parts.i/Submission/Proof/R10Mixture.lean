import Submission.Proof.R10Rows
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset ActualContext
namespace Density160
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V]

/-- Actual ordered and diagonal-inclusive local reciprocal mass. -/
def q (J H : SimpleGraph V) (x : V) : ℝ :=
  ∑ y ∈ J.neighborFinset x, ∑ v ∈ J.neighborFinset x,
    F (overlap (cell J H y x) (cell J H v x))

def score (J H : SimpleGraph V) : ℝ := ∑ x : V, Real.sqrt (3*q J H x)

def Voff (J H : SimpleGraph V) : ℕ :=
  ∑ x : V, ∑ y ∈ J.neighborFinset x, if endpointOrder J H x y=3 then 0 else 1

def edgeScore (J H : SimpleGraph V) (x y : V) : ℝ :=
  1+off (endpointOrder J H x y)+phi (endpointOrder J H x y)-phi (endpointOrder J H y x)

theorem neighbor_sum_parts (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    (x : V) (f : V → ℝ) :
    (∑ y ∈ J.neighborFinset x, f y) = ∑ D ∈ parts J H x, ∑ y ∈ D, f y := by
  rw [← parts_cover (J := J) (H := H) x]
  exact sum_biUnion (parts_pairwise_disjoint hcl x)

theorem q_parts (J H : SimpleGraph V) (hcl : LocallyClustered J H) (x : V) :
    q J H x = ∑ D ∈ parts J H x, ∑ E ∈ parts J H x, crossMass J H x D E := by
  unfold q
  rw [neighbor_sum_parts J H hcl x]
  apply sum_congr rfl
  intro D hD
  simp_rw [neighbor_sum_parts J H hcl x]
  rw [sum_comm]
  rfl

/-- All mixtures of arbitrarily many whole stars, not a finite mixture mesh. -/
theorem root_mixture (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    (hr : RankBound J H 10) (x : V) :
    (∑ D ∈ parts J H x, (D.card : ℝ)*starScore J H x D) ≤ Real.sqrt (3*q J H x) := by
  apply Real.le_sqrt_of_sq_le
  rw [pow_two,sum_mul_sum,q_parts J H hcl x,mul_sum]
  apply sum_le_sum
  intro D hD
  rw [mul_sum]
  apply sum_le_sum
  intro E hE
  exact star_pair_minorant J H hr hD hE

theorem weighted_actual_scalar (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    (hr : RankBound J H 10) {x : V} {D : Finset V}
    (hD : D ∈ parts J H x) (hc : PatchClean J H (x,D)) :
    (∑ y ∈ D, edgeScore J H x y) ≤ (D.card : ℝ)*starScore J H x D := by
  have hp : (0 : ℝ) < D.card := by exact_mod_cast (parts_nonempty hD).card_pos
  have hord (y : V) (hy : y ∈ D) : endpointOrder J H x y = D.card := by
    exact congrArg Finset.card (part_eq_cell hcl hD hy).symm
  calc
    _ = (D.card : ℝ)*(1+off D.card+phi D.card) - ∑ y ∈ D, phi (cell J H y x).card := by
      unfold edgeScore
      simp_rw [sum_sub_distrib]
      congr 1
      calc
        _ = ∑ _y ∈ D, (1+off D.card+phi D.card) := by
          apply sum_congr rfl; intro y hy; rw [hord y hy]
        _ = _ := by simp; ring
    _ = (D.card : ℝ)*(1+off D.card+phi D.card -
        (∑ y ∈ D, phi (cell J H y x).card)/(D.card : ℝ)) := by
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (actual_scalar J H hcl hr hD hc) hp.le

theorem local_score (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    (hr : RankBound J H 10) (hc : Clean J H) (x : V) :
    (∑ y ∈ J.neighborFinset x, edgeScore J H x y) ≤ Real.sqrt (3*q J H x) := by
  rw [neighbor_sum_parts J H hcl x]
  exact (sum_le_sum (fun D hD => weighted_actual_scalar J H hcl hr hD (hc x D hD))).trans
    (root_mixture J H hcl hr x)

/-- The gradient potential cancels on EVERY original physical edge, with both
orientations. No low/high sector or independent root budget is introduced. -/
theorem full_edge_phi_cancellation (J H : SimpleGraph V) :
    (∑ x : V, ∑ y ∈ J.neighborFinset x,
      (phi (endpointOrder J H x y)-phi (endpointOrder J H y x))) = 0 := by
  simp only [sum_sub_distrib]
  exact sub_eq_zero.mpr (sum_neighbors_swap J (fun x y => phi (endpointOrder J H x y)))

theorem sum_off (J H : SimpleGraph V) :
    (∑ x : V, ∑ y ∈ J.neighborFinset x, off (endpointOrder J H x y)) = (Voff J H : ℝ)/20 := by
  unfold Voff
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro x hx
  rw [sum_div]
  apply sum_congr rfl
  intro y hy
  by_cases h : endpointOrder J H x y=3 <;> simp [off,h]

theorem sum_edgeScore (J H : SimpleGraph V) :
    (∑ x : V, ∑ y ∈ J.neighborFinset x, edgeScore J H x y) =
      2*(J.edgeFinset.card : ℝ)+(Voff J H : ℝ)/20 := by
  have hd : (∑ x : V, (J.degree x : ℝ)) = 2*(J.edgeFinset.card : ℝ) := by
    exact_mod_cast J.sum_degrees_eq_twice_card_edges
  have hp := full_edge_phi_cancellation J H
  simp only [sum_sub_distrib] at hp
  simp only [edgeScore, sum_add_distrib, sum_sub_distrib]
  rw [sum_off]
  have hones : (∑ x : V, ∑ _y ∈ J.neighborFinset x, (1 : ℝ)) = 2*(J.edgeFinset.card : ℝ) := by
    simpa using hd
  rw [hones]
  linarith

/-- Sharp all-mixture score with the paid off-three reserve. -/
theorem sharp_score (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    (hr : RankBound J H 10) (hc : Clean J H) :
    2*(J.edgeFinset.card : ℝ)+(Voff J H : ℝ)/20 ≤ score J H := by
  have hs := sum_le_sum (s := (univ : Finset V)) (fun x hx => local_score J H hcl hr hc x)
  rwa [sum_edgeScore] at hs

theorem q_nonneg (J H : SimpleGraph V) (hr : RankBound J H 10) (x : V) : 0 ≤ q J H x := by
  apply sum_nonneg; intro y hy
  apply sum_nonneg; intro v hv
  have hk := overlap_range J H hr ((J.mem_neighborFinset x y).mp hy) ((J.mem_neighborFinset x v).mp hv)
  exact (F_pos (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)).le

theorem q_eq_localNumerator (J H : SimpleGraph V) (hcl : LocallyClustered J H) (x : V) :
    q J H x = localNumerator J H (fun _ _ => 1) tau x := by
  rw [localNumerator_eq_neighbors J H hcl]
  apply sum_congr rfl; intro y hy
  apply sum_congr rfl; intro v hv
  rw [one_mul]
  apply F_integer
  exact card_pos.mpr ⟨x,mem_inter.mpr
    ⟨cell_self ((J.mem_neighborFinset x y).mp hy).symm,cell_self ((J.mem_neighborFinset x v).mp hv).symm⟩⟩

/-- Exact single carrier identity, with actual context multiplicities and all
ordered diagonals, on the unchanged vertex type including isolates. -/
theorem sum_q (J H : SimpleGraph V) (hcl : LocallyClustered J H) :
    (∑ x : V, q J H x) = (Q J H : ℝ)-(P3 J H : ℝ)/10000 := by
  simp_rw [q_eq_localNumerator J H hcl]
  rw [sum_localNumerator,Qw_one,Pw_one]
  unfold tau
  ring

end
end Density160
