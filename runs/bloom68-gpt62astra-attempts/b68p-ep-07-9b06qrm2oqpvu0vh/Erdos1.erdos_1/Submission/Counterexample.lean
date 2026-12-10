import Submission.Haar
import Submission.Triang
import Submission.Carry
import Submission.Bits

/-!
# Combining stopped Haar blocks

On adjoining a block, use a stopping barrier *larger than the entire previous
number of coordinates plus one*. No ternary vectors of the new block can then
cancel the old coordinate sum to within one, except when the new vector vanishes.
Thus the determinantal savings multiply while a single sum coordinate suffices.
-/

namespace E1

open Matrix

/-- The integer lattice in the graph of minus the coordinate sum contains no
nonzero vector with every coordinate in `{-1,0,1}`. -/
private def Safe {ι : Type} [Fintype ι] (B : Matrix ι ι ℤ) : Prop :=
  ∀ z : ι → ℤ, (∀ i, |(B *ᵥ z) i| ≤ 1) → |∑ i, (B *ᵥ z) i| ≤ 1 → z = 0

private theorem join_safe {ι κ : Type} [Fintype ι] [Fintype κ] (B : Matrix ι ι ℤ)
    (D : Matrix κ κ ℤ) (hB : Safe B)
    (hD : ∀ z : κ → ℤ, (∀ i, |(D *ᵥ z) i| ≤ 1) → z ≠ 0 →
      |∑ i, (D *ᵥ z) i| = ((Fintype.card ι + 2 : ℕ) : ℤ)) :
    Safe (fromBlocks B 0 0 D) := by
  intro z hz hs
  let x : ι → ℤ := z ∘ Sum.inl
  let y : κ → ℤ := z ∘ Sum.inr
  have he : fromBlocks B 0 0 D *ᵥ z = Sum.elim (B *ᵥ x) (D *ᵥ y) := by
    simp [fromBlocks_mulVec, x, y]
  rw [he] at hz hs
  rw [Fintype.sum_sum_type] at hs
  simp only [Sum.elim_inl, Sum.elim_inr] at hs
  have hx (i : ι) : |(B *ᵥ x) i| ≤ 1 := hz (.inl i)
  have hy (i : κ) : |(D *ᵥ y) i| ≤ 1 := hz (.inr i)
  have bound : |∑ i, (B *ᵥ x) i| ≤ (Fintype.card ι : ℤ) := calc
    _ ≤ ∑ i, |(B *ᵥ x) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, (1:ℤ) := Finset.sum_le_sum fun i _ => hx i
    _ = _ := by simp
  have ey : y = 0 := by
    by_contra hn
    have e := hD y hy hn
    have hb := abs_sub ((∑ i, (B *ᵥ x) i) + ∑ i, (D *ᵥ y) i) (∑ i, (B *ᵥ x) i)
    rw [add_sub_cancel_left] at hb
    omega
  simp only [ey, Matrix.mulVec_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero] at hs
  have ex := hB x hx hs
  funext i
  cases i with
  | inl i => exact congrFun ex i
  | inr i => exact congrFun ey i

private theorem blocks (k : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (B : Matrix ι ι ℤ),
      (B.det.natAbs : ℝ) ≤ (3/4:ℝ)^k * 2^(Fintype.card ι) ∧ B.det ≠ 0 ∧ Safe B := by
  induction k with
  | zero =>
    refine ⟨Fin 0, inferInstance, inferInstance, 1, by simp, by simp, ?_⟩
    intro z _ _; exact Subsingleton.elim _ _
  | succ k ih =>
    obtain ⟨ι, _, _, B, bcap, bn, bs⟩ := ih
    obtain ⟨κ, _, _, D, dcap, dn, ds⟩ := haarBlock (Fintype.card ι + 2) (by omega)
    refine ⟨ι ⊕ κ, inferInstance, inferInstance, fromBlocks B 0 0 D, ?_, ?_, join_safe B D bs ds⟩
    · rw [det_fromBlocks_zero₂₁, Int.natAbs_mul, Nat.cast_mul, Fintype.card_sum, pow_add,
          pow_succ (3/4:ℝ)]
      calc
        _ ≤ ((3/4:ℝ)^k * 2^(Fintype.card ι)) * ((3/4:ℝ) * 2^(Fintype.card κ)) :=
          mul_le_mul bcap dcap (by positivity) (by positivity)
        _ = _ := by ring
    · rw [det_fromBlocks_zero₂₁]; exact mul_ne_zero bn dn

private theorem safe_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (B : Matrix ι ι ℤ) (s : Safe B) : Safe (reindex e e B) := by
  intro z hz hs
  rw [reindex_apply, submatrix_mulVec_equiv] at hz hs
  have hx : z ∘ e = 0 := s (z ∘ e)
    (fun i => by simpa [Function.comp_apply] using hz (e i))
    (by simpa only [Function.comp_apply, Equiv.symm_symm, e.symm.sum_comp] using hs)
  funext i
  simpa [Function.comp_apply] using congrFun hx (e.symm i)

/-- Counterexamples with arbitrarily small maximum divided by the number of subsets. -/
theorem counterexample {C : ℝ} (hC : 0 < C) :
    ∃ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S,_⟩ : A.powerset) => S.sum id).Injective ∧ N ≠ 0 ∧ (N:ℝ) ≤ C * 2^A.card := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hC (by norm_num : (3/4:ℝ) < 1)
  obtain ⟨ι, _, _, B, bcap, bn, bs⟩ := blocks k
  let d := Fintype.card ι
  let e := Fintype.equivFin ι
  let R : Matrix (Fin d) (Fin d) ℤ := reindex e e B
  have rd : R.det = B.det := det_reindex_self e B
  have rs : Safe R := safe_reindex e B bs
  obtain ⟨H, hu, hd, _, hi, hn⟩ := triang R (rd ▸ bn)
  have hs : Safe H := by
    intro z hz hh
    obtain ⟨w, hw⟩ := hi z
    rw [hw] at hz hh
    have ew := rs w hz hh
    apply mulVec_injective_of_det_ne_zero hn
    simp only [hw, ew, mulVec_zero]
  have hc : (H.det.natAbs : ℝ) / 2^d < C := by
    rw [hd, rd, div_lt_iff₀ (by positivity)]
    exact bcap.trans_lt (mul_lt_mul_of_pos_right hk (by positivity))
  obtain ⟨m, hm, a, ha, hsafe⟩ := scalarCarry H hu hn hs C hc
  exact binaryRow hm a ha hsafe

end E1
