import Submission.LatticeDefs

/-! # Stability of slab-free lattices under bounded changes of the radices -/

namespace HaarCube

open Matrix

/-- The sum of the absolute matrix entries bounds every absolute row sum. -/
private theorem exists_coord_bound {n : ℕ} (F : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) :
    ∃ D : ℤ, 0 ≤ D ∧ ∀ (v : Fin n → ℤ) {B : ℤ}, 0 ≤ B → (∀ j, |v j| ≤ B) →
      ∀ i, |F v i| ≤ D * B := by
  let A := LinearMap.toMatrix' F
  let row (i : Fin n) : ℤ := ∑ j, |A i j|
  have hrow (i) : 0 ≤ row i := Finset.sum_nonneg fun j _ => abs_nonneg (A i j)
  refine ⟨∑ i, row i, Finset.sum_nonneg fun i _ => hrow i, ?_⟩
  intro v B hB hv i
  calc
    |F v i| = |∑ j, A i j * v j| := by
      rw [← mulVec_apply_eq_sum, LinearMap.toMatrix'_mulVec]
    _ ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * B := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = row i * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ j, row j) * B := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hrow j) (Finset.mem_univ i)) hB

private theorem abs_sum_le_card_mul {n : ℕ} {v : Fin n → ℤ} {B : ℤ}
    (h : ∀ i, |v i| ≤ B) : |∑ i, v i| ≤ (n : ℤ) * B := calc
  _ ≤ ∑ i, |v i| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ _ : Fin n, B := Finset.sum_le_sum fun i _ => h i
  _ = _ := by simp

/-- Used both for a coordinate and for the sum of all coordinates. -/
private theorem ternary_of_approx {q x e w : ℤ} (hq : 0 < q) (hw : w = q * x + e)
    (h : |w| + |e| < 2 * q) : |x| ≤ 1 := by
  have hmul : q * |x| < q * 2 := calc
    q * |x| = |q * x| := by rw [abs_mul, abs_of_pos hq]
    _ = |w - e| := by rw [hw, add_sub_cancel_right]
    _ ≤ |w| + |e| := abs_sub _ _
    _ < 2 * q := h
    _ = q * 2 := mul_comm _ _
  have := lt_of_mul_lt_mul_left hmul hq.le
  omega

/-- Bounded offsets in the dilated radices cost only a fixed additive margin
in the slab width, independent of the dilation `q`. -/
theorem slab_stability {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hf : SlabFree M)
    (U : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) (r c : Fin n → ℕ) (hr : ∀ i, 0 < r i)
    (hspan : ∀ z : Fin n → ℤ, ∃ v : Fin n → ℤ, M *ᵥ v = U (fun i => (r i : ℤ) * z i)) :
    ∃ L : ℕ, ∀ q T : ℕ, 0 < q → T + L ≤ 2 * q → ∀ (w k : Fin n → ℤ) (a : ℤ),
      (∀ i, |w i| < (T : ℤ)) → |a| < (T : ℤ) →
      (∀ i, (U.symm w) i = ((q * r i + c i : ℕ) : ℤ) * k i) →
      a + (∑ i, w i) + (∑ i, k i) = 0 → w = 0 ∧ a = 0 := by
  obtain ⟨D, hD, hV⟩ := exists_coord_bound U.symm.toLinearMap
  obtain ⟨A, hA, hU⟩ := exists_coord_bound U.toLinearMap
  let K := 2 * D
  let C : ℤ := ∑ i, (c i : ℤ)
  let E := A * (C * K)
  have hK : 0 ≤ K := mul_nonneg (by decide : (0 : ℤ) ≤ 2) hD
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Int.natCast_nonneg (c i)
  have hE : 0 ≤ E := mul_nonneg hA (mul_nonneg hC hK)
  let L := E + (n : ℤ) * K + (n : ℤ) * E + 1
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨L.toNat, ?_⟩
  intro q T hq hcut w k a hw ha hdiv hsum
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  have hcut' : (T : ℤ) + L ≤ 2 * (q : ℤ) := by
    rw [← Int.toNat_of_nonneg hL]
    exact_mod_cast hcut
  have hT : (T : ℤ) ≤ 2 * (q : ℤ) := by linarith only [hcut', hL]
  -- The inverse map bounds `(q * r i + c i) * k i`, and each radix is at least `q`.
  have hk (i : Fin n) : |k i| ≤ K := by
    have hm : (q : ℤ) ≤ ((q * r i + c i : ℕ) : ℤ) := by
      exact_mod_cast (Nat.le_mul_of_pos_right q (hr i)).trans (Nat.le_add_right _ _)
    have hVw := hV w (Int.natCast_nonneg T) (fun j => (hw j).le) i
    change |(U.symm w) i| ≤ D * (T : ℤ) at hVw
    rw [hdiv i, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at hVw
    refine le_of_mul_le_mul_left ?_ hq'
    calc
      (q : ℤ) * |k i| ≤ ((q * r i + c i : ℕ) : ℤ) * |k i| :=
        mul_le_mul_of_nonneg_right hm (abs_nonneg _)
      _ ≤ D * (T : ℤ) := hVw
      _ ≤ D * (2 * (q : ℤ)) := mul_le_mul_of_nonneg_left hT hD
      _ = (q : ℤ) * K := by dsimp only [K]; ring
  let f (i : Fin n) : ℤ := (r i : ℤ) * k i
  let g (i : Fin n) : ℤ := (c i : ℤ) * k i
  let x := U f
  let e := U g
  have hwxe : w = (q : ℤ) • x + e := by
    have hpre : U.symm w = (q : ℤ) • f + g := by
      funext i
      rw [hdiv i]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f, g, Nat.cast_add, Nat.cast_mul]
      ring
    simpa only [map_add, U.map_smul, x, e] using U.symm_apply_eq.mp hpre
  have hcoord (i) : w i = (q : ℤ) * x i + e i := congrFun hwxe i
  have he (i) : |e i| ≤ E := by
    refine hU g (mul_nonneg hC hK) (fun j => ?_) i
    have hcj : (c j : ℤ) ≤ C :=
      Finset.single_le_sum (fun t _ => Int.natCast_nonneg (c t)) (Finset.mem_univ j)
    simp only [g, abs_mul, abs_of_nonneg (Int.natCast_nonneg (c j))]
    exact mul_le_mul hcj (hk j) (abs_nonneg _) hC
  -- Subtract the error before testing the lattice point `x` against the slab.
  dsimp only [L] at hcut'
  have hx (i) : |x i| ≤ 1 := by
    refine ternary_of_approx hq' (hcoord i) ?_
    linarith only [hw i, he i, hcut', mul_nonneg (Int.natCast_nonneg n) hK,
      mul_nonneg (Int.natCast_nonneg n) hE]
  have hsw : |∑ i, w i| ≤ |a| + |∑ i, k i| := by
    have h : (∑ i, w i) = -(a + ∑ i, k i) := by linarith only [hsum]
    rw [h, abs_neg]
    exact abs_add_le _ _
  have hsumcoord : (∑ i, w i) = (q : ℤ) * (∑ i, x i) + ∑ i, e i := by
    simp_rw [hcoord]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hxs : |∑ i, x i| ≤ 1 := by
    refine ternary_of_approx hq' hsumcoord ?_
    linarith only [hsw, ha, abs_sum_le_card_mul hk, abs_sum_le_card_mul he, hcut', hE]
  obtain ⟨v, hv⟩ := hspan k
  change M *ᵥ v = x at hv
  have hx0 : x = 0 := by
    rw [← hv] at hx hxs ⊢
    exact hf v hx hxs
  have hf0 : f = 0 := U.map_eq_zero_iff.mp hx0
  have hk0 : k = 0 := by
    funext i
    have hi : (r i : ℤ) * k i = 0 := congrFun hf0 i
    exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast (hr i).ne')
  have hw0 : w = 0 := by
    apply U.symm.map_eq_zero_iff.mp
    funext i
    simpa only [hk0, Pi.zero_apply, mul_zero] using hdiv i
  exact ⟨hw0, by simpa [hw0, hk0] using hsum⟩

end HaarCube
