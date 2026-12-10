import Submission.Defs

/-! # Nonnegative kernel energies and the bound for a cluster of layers -/

namespace Erdos126.Smooth

private theorem sum_over_pairs {ι : Type*} {I : Finset ι} {B : Finset ℕ}
    {f : ι → ℕ → ℕ → ℝ} :
    (∑ i ∈ I, ∑ x ∈ B, ∑ y ∈ B, f i x y) = ∑ x ∈ B, ∑ y ∈ B, ∑ i ∈ I, f i x y := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Twice the kernel is the Gram kernel of the signed label indicators: at a point `x`
use the indicator of its label minus the indicator of its opposite label. Thus the
sum over all pairs is half a sum of squares, including when some labels are fixed. -/
private theorem layer_nonneg (B : Finset ℕ) (q i : ℕ) :
    0 ≤ ∑ x ∈ B, ∑ y ∈ B, ker q i x y := by
  classical
  let a := lab q i
  let S := B.image a ∪ B.image (fun x => opp (a x))
  let d (u t : ℕ × ZMod (q ^ i)) : ℝ := if u = t then 1 else 0
  let v (x : ℕ) (t : ℕ × ZMod (q ^ i)) := d (a x) t - d (opp (a x)) t
  have ha (y : ℕ) (hy : y ∈ B) : a y ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem a hy)
  have ho (y : ℕ) (hy : y ∈ B) : opp (a y) ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x => opp (a x)) hy)
  have dot (u z : ℕ × ZMod (q ^ i)) (hz : z ∈ S) :
      ∑ t ∈ S, d u t * d z t = d u z := by
    simp [d, mul_ite, hz]
  have inv : Function.Involutive (@opp (q ^ i)) := by
    intro z
    simp [opp]
  have gram (x y : ℕ) (hy : y ∈ B) :
      ∑ t ∈ S, v x t * v y t = 2 * ker q i x y := by
    simp only [v, sub_mul, mul_sub, Finset.sum_sub_distrib, dot _ _ (ha y hy), dot _ _ (ho y hy)]
    simp only [d, inv.injective.eq_iff, inv.eq_iff, a, ker]
    ring
  have h : 0 ≤ 2 * (∑ x ∈ B, ∑ y ∈ B, ker q i x y) := calc
    0 ≤ ∑ t ∈ S, (∑ x ∈ B, v x t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = ∑ t ∈ S, ∑ x ∈ B, ∑ y ∈ B, v x t * v y t := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ x ∈ B, ∑ y ∈ B, ∑ t ∈ S, v x t * v y t := sum_over_pairs
    _ = _ := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y hy => gram x y hy
  linarith only [h]

/-- If all pairs agree with kernel value `1` on a cluster of layers at `p`, their
contribution is bounded by the diagonal budget for all of `P`. -/
theorem cluster_bound {B P : Finset ℕ} {L : ℕ → ℕ} {w : ℕ → ℝ} {M : ℝ} {p j : ℕ}
    (hB : B.Nonempty) (hw : ∀ q ∈ P, 0 ≤ w q)
    (hL : ∀ q ∈ P, (L q : ℝ) * w q ≤ M)
    (hoff : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      (∑ q ∈ P, (∑ i ∈ Finset.Icc 1 (L q), ker q i x y) * w q) ≤ 0)
    (hp : p ∈ P) (hj : j ≤ L p)
    (hcluster : ∀ i ∈ Finset.Icc (eps p + 1) j, ∀ x ∈ B, ∀ y ∈ B, ker p i x y = 1) :
    (B.card : ℝ) * ((j - eps p : ℕ) : ℝ) * w p ≤ (P.card : ℝ) * M := by
  let E (q i : ℕ) := ∑ x ∈ B, ∑ y ∈ B, ker q i x y
  let K (x y : ℕ) := ∑ q ∈ P, (∑ i ∈ Finset.Icc 1 (L q), ker q i x y) * w q
  let C := Finset.Icc (eps p + 1) j
  have hC : C ⊆ Finset.Icc 1 (L p) := by
    intro i hi
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, hhi.trans hj⟩
  have hcardC : C.card = j - eps p := by simp [C]
  have hEC (i : ℕ) (hi : i ∈ C) : E p i = (B.card : ℝ) ^ 2 := calc
    _ = ∑ x ∈ B, ∑ y ∈ B, (1 : ℝ) :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hcluster i hi x hx y hy
    _ = _ := by simp [nsmul_eq_mul, sq]
  have hdiag (x : ℕ) : K x x ≤ (P.card : ℝ) * M := calc
    _ ≤ ∑ q ∈ P, (L q : ℝ) * w q := by
      refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right ?_ (hw q hq)
      calc
        _ ≤ ∑ i ∈ Finset.Icc 1 (L q), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          unfold ker
          split_ifs <;> norm_num
        _ = _ := by simp
    _ ≤ _ := by simpa only [nsmul_eq_mul] using P.sum_le_card_nsmul _ M hL
  have hrow (x : ℕ) (hx : x ∈ B) : ∑ y ∈ B, K x y ≤ (P.card : ℝ) * M := calc
    _ ≤ ∑ y ∈ B, if x = y then (P.card : ℝ) * M else 0 := by
      refine Finset.sum_le_sum fun y hy => ?_
      split_ifs with heq
      · subst y
        exact hdiag x
      · exact hoff x hx y hy heq
    _ = _ := by simp [hx]
  -- Count the cluster in the layer expansion, then evaluate the same total by rows.
  have hcard : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  apply le_of_mul_le_mul_left (a := (B.card : ℝ)) _ hcard
  calc
    _ = (∑ i ∈ C, E p i) * w p := by
      rw [Finset.sum_congr rfl hEC, Finset.sum_const, nsmul_eq_mul, hcardC]
      ring
    _ ≤ (∑ i ∈ Finset.Icc 1 (L p), E p i) * w p :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hC
        fun i _ _ => layer_nonneg B p i) (hw p hp)
    _ ≤ ∑ q ∈ P, (∑ i ∈ Finset.Icc 1 (L q), E q i) * w q :=
      Finset.single_le_sum (f := fun q => (∑ i ∈ Finset.Icc 1 (L q), E q i) * w q)
        (fun q hq => mul_nonneg (Finset.sum_nonneg fun i _ => layer_nonneg B q i) (hw q hq)) hp
    _ = ∑ x ∈ B, ∑ y ∈ B, K x y := by
      simp only [E, K, Finset.sum_mul]
      calc
        _ = ∑ q ∈ P, ∑ x ∈ B, ∑ y ∈ B, ∑ i ∈ Finset.Icc 1 (L q), ker q i x y * w q :=
          Finset.sum_congr rfl fun q _ => sum_over_pairs
        _ = _ := sum_over_pairs
    _ ≤ _ := by simpa only [nsmul_eq_mul] using B.sum_le_card_nsmul _ _ hrow

end Erdos126.Smooth
