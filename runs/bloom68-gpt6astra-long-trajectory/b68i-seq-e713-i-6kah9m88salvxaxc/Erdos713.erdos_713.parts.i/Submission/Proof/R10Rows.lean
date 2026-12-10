import Submission.Proof.R10Scalar
import Submission.Proof.R10Jensen
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset ActualContext
namespace Density160
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V]

/-- Normalized support vectors have the SAME physical coordinate type V.
Only the shared root is excluded when summing their scalar products. -/
def rowVector (J H : SimpleGraph V) (x : V) (D : Finset V) (z : V) : ℝ :=
  (support J H x D z).card / (D.card : ℝ)

def rowNormSq (J H : SimpleGraph V) (x : V) (D : Finset V) : ℝ :=
  (sigma J H x D : ℝ)/(D.card : ℝ)^2

def crossMass (J H : SimpleGraph V) (x : V) (D E : Finset V) : ℝ :=
  ∑ y ∈ D, ∑ v ∈ E, F (overlap (cell J H y x) (cell J H v x))

theorem row_squares (J H : SimpleGraph V) (x : V) (D : Finset V) :
    (∑ z ∈ (univ : Finset V).erase x, (rowVector J H x D z)^2) = rowNormSq J H x D := by
  simp only [rowVector,div_pow,← sum_div,rowNormSq,sigma,Nat.cast_sum,Nat.cast_pow]

theorem support_root (J H : SimpleGraph V) (x : V) (D : Finset V)
    (hD : D ⊆ J.neighborFinset x) : support J H x D x = D := by
  apply filter_eq_self.mpr
  intro y hy
  exact cell_self ((J.mem_neighborFinset x y).mp (hD hy)).symm

/-- Full physical intersection identity. Root, self-draws, and shared exterior
vertices are all present; there is no product-of-independent-contexts premise. -/
theorem cross_overlap (J H : SimpleGraph V) (x : V) (D E : Finset V)
    (hD : D ⊆ J.neighborFinset x) (hE : E ⊆ J.neighborFinset x) :
    (∑ y ∈ D, ∑ v ∈ E, overlap (cell J H y x) (cell J H v x)) =
      D.card*E.card + ∑ z ∈ (univ : Finset V).erase x,
        (support J H x D z).card*(support J H x E z).card := by
  have hrow (A : Finset V) (z : V) : (support J H x A z).card =
      ∑ y ∈ A, if z ∈ cell J H y x then 1 else 0 := by simp [support,sum_boole]
  have hall : (∑ z : V, (support J H x D z).card*(support J H x E z).card) =
      ∑ y ∈ D, ∑ v ∈ E, overlap (cell J H y x) (cell J H v x) := by
    simp_rw [hrow,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    rw [sum_comm]
    apply sum_congr rfl
    intro v hv
    calc
      _ = ∑ z : V, if z ∈ cell J H y x ∩ cell J H v x then 1 else 0 := by
        apply sum_congr rfl; intro z hz
        by_cases hy : z ∈ cell J H y x <;> by_cases hv : z ∈ cell J H v x <;> simp [hy,hv]
      _ = _ := by
        rw [sum_boole]
        apply congrArg Finset.card
        ext z
        simp only [mem_filter,mem_univ,true_and]
  rw [← hall,← sum_erase_add _ _ (mem_univ x),support_root J H x D hD,support_root J H x E hE]
  omega

theorem mean_overlap (J H : SimpleGraph V) (x : V) (D E : Finset V)
    (hD : D ⊆ J.neighborFinset x) (hE : E ⊆ J.neighborFinset x)
    (hDp : D.Nonempty) (hEp : E.Nonempty) :
    (∑ y ∈ D, ∑ v ∈ E, (overlap (cell J H y x) (cell J H v x) : ℝ)) /
        ((D.card : ℝ)*E.card) =
      1+∑ z ∈ (univ : Finset V).erase x, rowVector J H x D z*rowVector J H x E z := by
  have hd : (D.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hDp.card_pos)
  have he : (E.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hEp.card_pos)
  have hid : (∑ y ∈ D, ∑ v ∈ E, (overlap (cell J H y x) (cell J H v x) : ℝ)) =
      (D.card : ℝ)*E.card + ∑ z ∈ (univ : Finset V).erase x,
        ((support J H x D z).card : ℝ)*(support J H x E z).card := by
    exact_mod_cast cross_overlap J H x D E hD hE
  rw [hid]
  simp_rw [rowVector,← mul_div_mul_comm,← sum_div]
  field_simp

/-- Cauchy on the common physical row space, not on independent labels. -/
theorem row_cauchy (J H : SimpleGraph V) (x : V) (D E : Finset V) :
    (∑ z ∈ (univ : Finset V).erase x, rowVector J H x D z*rowVector J H x E z) ≤
      Real.sqrt (rowNormSq J H x D)*Real.sqrt (rowNormSq J H x E) := by
  have hh := sum_mul_sq_le_sq_mul_sq ((univ : Finset V).erase x)
    (rowVector J H x D) (rowVector J H x E)
  rw [row_squares,row_squares] at hh
  have hs := Real.le_sqrt_of_sq_le hh
  rwa [Real.sqrt_mul (by unfold rowNormSq; positivity)] at hs

theorem row_norm_range (J H : SimpleGraph V) (hr : RankBound J H 10)
    {x : V} {D : Finset V} (hD : D ∈ parts J H x) :
    0 ≤ rowNormSq J H x D ∧ rowNormSq J H x D ≤ 9 := by
  have hp : (0 : ℝ) < D.card := by exact_mod_cast (parts_nonempty hD).card_pos
  refine ⟨by unfold rowNormSq; positivity,?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
  exact_mod_cast sigma_cap J H hD hr

theorem overlap_range (J H : SimpleGraph V) (hr : RankBound J H 10)
    {x y v : V} (hy : J.Adj x y) (hv : J.Adj x v) :
    1 ≤ overlap (cell J H y x) (cell J H v x) ∧
      overlap (cell J H y x) (cell J H v x) ≤ 10 := by
  refine ⟨card_pos.mpr ⟨x,mem_inter.mpr ⟨cell_self hy.symm,cell_self hv.symm⟩⟩,?_⟩
  exact (card_le_card inter_subset_left).trans (Mask28.Patch.cell_rank J H 10 hr hy.symm)

/-- Universal two-star product minorant, including D=E, on actual shared rows. -/
theorem star_pair_minorant (J H : SimpleGraph V) (hr : RankBound J H 10)
    {x : V} {D E : Finset V} (hD : D ∈ parts J H x) (hE : E ∈ parts J H x) :
    ((D.card : ℝ)*starScore J H x D)*((E.card : ℝ)*starScore J H x E) ≤
      3*crossMass J H x D E := by
  let den : ℝ := (D.card : ℝ)*E.card
  have hd : (0 : ℝ) < D.card := by exact_mod_cast (parts_nonempty hD).card_pos
  have he : (0 : ℝ) < E.card := by exact_mod_cast (parts_nonempty hE).card_pos
  have hden : 0 < den := mul_pos hd he
  let k : V × V → ℕ := fun p => overlap (cell J H p.1 x) (cell J H p.2 x)
  have hj := integer_jensen (D ×ˢ E) (fun _ => 1/den) k
    (fun _ _ => by positivity)
    (by simp only [sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]; dsimp [den]; field_simp)
    (by intro p hp; obtain ⟨hy,hv⟩ := mem_product.mp hp
        exact overlap_range J H hr
          ((J.mem_neighborFinset x p.1).mp (parts_subset_neighbors hD hy))
          ((J.mem_neighborFinset x p.2).mp (parts_subset_neighbors hE hv)))
  have hj' : F ((∑ y ∈ D, ∑ v ∈ E, (overlap (cell J H y x) (cell J H v x) : ℝ))/den) ≤
      crossMass J H x D E/den := by
    simpa only [sum_product, k, one_div_mul_eq_div, ← sum_div, crossMass] using hj
  have hm := mean_overlap J H x D E (parts_subset_neighbors hD) (parts_subset_neighbors hE)
    (parts_nonempty hD) (parts_nonempty hE)
  change (∑ y ∈ D, ∑ v ∈ E, (overlap (cell J H y x) (cell J H v x) : ℝ))/den = _ at hm
  rw [hm] at hj'
  obtain ⟨hD0,hD9⟩ := row_norm_range J H hr hD
  obtain ⟨hE0,hE9⟩ := row_norm_range J H hr hE
  have hgeom := F_geometric hD0 hE0 hD9 hE9
  have hmono := F_antitone (t := 1+Real.sqrt (rowNormSq J H x D)*Real.sqrt (rowNormSq J H x E)) (s := 1+∑ z ∈ (univ : Finset V).erase x,
    rowVector J H x D z*rowVector J H x E z) (by unfold rowVector; positivity)
    (by linarith [row_cauchy J H x D E])
  have hp : starScore J H x D*starScore J H x E ≤ 3*(crossMass J H x D E/den) := by
    change Real.sqrt (3*F (1+rowNormSq J H x D))*Real.sqrt (3*F (1+rowNormSq J H x E)) ≤ _
    linarith
  have hmul := mul_le_mul_of_nonneg_right hp hden.le
  have heq : 3*(crossMass J H x D E/den)*den = 3*crossMass J H x D E := by field_simp
  rw [heq] at hmul
  calc
    _ = starScore J H x D*starScore J H x E*den := by dsimp [den]; ring
    _ ≤ _ := hmul

end
end Density160
