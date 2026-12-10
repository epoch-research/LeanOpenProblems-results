import FormalConjecturesUtil

/-! Integral row triangularization, in the rectangular shape needed for primitive approximants. -/

namespace CyclicPack
open Matrix

private def ctr {r : ℕ} {i j : Fin r} (h : i ≠ j) (c : ℤ) :
    (Matrix (Fin r) (Fin r) ℤ)ˣ :=
  ⟨Matrix.transvection i j c, Matrix.transvection i j (-c),
    by rw [Matrix.transvection_mul_transvection_same i j h]; simp,
    by rw [Matrix.transvection_mul_transvection_same i j h]; simp⟩

private def cleared {r d : ℕ} (M : Matrix (Fin r) (Fin d) ℤ) (k : ℕ) : Prop :=
  ∀ i j, j.val < k → j.val < i.val → M i j = 0

private theorem cleared_swap {r d k : ℕ} {i j : Fin r} (hi : k ≤ i.val) (hj : k ≤ j.val)
    {M : Matrix (Fin r) (Fin d) ℤ} (hM : cleared M k) : cleared (Matrix.swap ℤ i j * M) k := by
  intro a b hb hba
  by_cases ha : a = i
  · subst a; simpa using hM j b hb (hb.trans_le hj)
  by_cases ha' : a = j
  · subst a; simpa using hM i b hb (hb.trans_le hi)
  rw [Matrix.swap_mul_of_ne ha ha']; exact hM a b hb hba

private theorem cleared_add {r d k : ℕ} {i j : Fin r} (hj : k ≤ j.val) (c : ℤ)
    {M : Matrix (Fin r) (Fin d) ℤ} (hM : cleared M k) :
    cleared (Matrix.transvection i j c * M) k := by
  intro a b hb hba
  by_cases ha : a = i
  · subst a; simp [hM _ b hb hba, hM j b hb (hb.trans_le hj)]
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ ha]; exact hM a b hb hba

private theorem step_cleared {r d k : ℕ} (A : Matrix (Fin r) (Fin d) ℤ)
    (ind : ∃ U : (Matrix (Fin r) (Fin r) ℤ)ˣ, cleared (U.val * A) k) :
    ∃ U : (Matrix (Fin r) (Fin r) ℤ)ˣ, cleared (U.val * A) (k+1) := by
  classical
  by_cases hkr : k < r
  · by_cases hkd : k < d
    · let i₀ : Fin r := ⟨k, hkr⟩
      let j₀ : Fin d := ⟨k, hkd⟩
      let P (b : ℕ) := ∃ U : (Matrix (Fin r) (Fin r) ℤ)ˣ, cleared (U.val * A) k ∧
        (U.val * A) i₀ j₀ ≠ 0 ∧ ((U.val * A) i₀ j₀).natAbs = b
      by_cases H : ∃ n, P n
      · let k₀ := Nat.find H
        let support (T : Matrix (Fin r) (Fin d) ℤ) :=
          Finset.univ.filter fun i : Fin r => k < i.val ∧ T i j₀ ≠ 0
        let Q (b : ℕ) := ∃ U : (Matrix (Fin r) (Fin r) ℤ)ˣ,
          cleared (U.val * A) k ∧ (U.val * A) i₀ j₀ ≠ 0 ∧ ((U.val * A) i₀ j₀).natAbs = k₀ ∧
          (support (U.val * A)).card = b
        have HQ : ∃ b, Q b := by
          obtain ⟨U, hU, hp, hv⟩ := Nat.find_spec H
          exact ⟨_, U, hU, hp, hv, rfl⟩
        obtain ⟨U, hU, hp, hu, hu'⟩ := Nat.find_spec HQ
        refine ⟨U, ?_⟩
        intro i j hj hji
        rcases Nat.lt_or_ge j.val k with hj' | hj'
        · exact hU i j hj' hji
        have hj₀ : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
        subst j
        have hki : k < i.val := hji
        have hne : i ≠ i₀ := by rintro rfl; exact (lt_irrefl k) hki
        by_contra hi
        let M := U.val * A
        let p := M i₀ j₀
        let a := M i j₀
        let c := -(a / p)
        let W := ctr hne c * U
        have hW : W.val * A = Matrix.transvection i i₀ c * M := by
          change (Matrix.transvection i i₀ c * U.val) * A = _
          exact Matrix.mul_assoc _ _ _
        have hWclr : cleared (W.val * A) k := hW ▸ cleared_add (by rfl : k ≤ i₀.val) c hU
        have hWp : (W.val * A) i₀ j₀ = p := by
          rw [hW, Matrix.transvection_mul_apply_of_ne _ _ _ _ hne.symm]
        have hWa : (W.val * A) i j₀ = a % p := by
          rw [hW, Matrix.transvection_mul_apply_same]
          dsimp only [c]; change a + -(a / p) * p = a % p
          linarith [Int.emod_add_ediv_mul a p]
        have hz : a % p = 0 := by
          by_contra hh
          let V := Matrix.GeneralLinearGroup.swap ℤ i₀ i * W
          have hV : V.val * A = Matrix.swap ℤ i₀ i * (W.val * A) := by
            change (Matrix.swap ℤ i₀ i * W.val) * A = _
            exact Matrix.mul_assoc _ _ _
          have hVclr : cleared (V.val * A) k := hV ▸ cleared_swap (by rfl) hki.le hWclr
          have hVval : (V.val * A) i₀ j₀ = a % p := by simp only [hV, Matrix.swap_mul_apply_left, hWa]
          have hP : P (a % p).natAbs := ⟨V, hVclr, hVval ▸ hh, by rw [hVval]⟩
          have hsmall : k₀ ≤ (a % p).natAbs := Nat.find_min' (p := P) H hP
          have h₁ := Int.emod_lt (b := p) a hp
          have h₂ := Int.natAbs_of_nonneg (Int.emod_nonneg a (show p ≠ 0 from hp))
          have h₃ : (a % p).natAbs < p.natAbs := by exact_mod_cast (h₂.trans_lt h₁)
          exact (Nat.not_lt_of_ge hsmall) (hu ▸ h₃)
        have hss : support (W.val * A) ⊂ support M := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨?_, ?_⟩
          · intro l hl
            simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
            have hli : l ≠ i := by rintro rfl; exact hl.2 (hWa.trans hz)
            exact ⟨hl.1, fun he => hl.2 (by rw [hW, Matrix.transvection_mul_apply_of_ne _ _ _ _ hli, he])⟩
          · intro he
            have hleft : i ∈ support M := by simpa [support] using And.intro hki hi
            have hr := he.symm ▸ hleft
            have : i ∉ support (W.val * A) := by simp [support, hWa, hz]
            exact this hr
        have hQ : Q (support (W.val * A)).card := ⟨W, hWclr, hWp ▸ hp, hWp ▸ hu, rfl⟩
        have hf := Nat.find_min' HQ hQ
        have hlt := Finset.card_lt_card hss
        change (support M).card = Nat.find HQ at hu'
        omega
      · obtain ⟨U, hU⟩ := ind
        refine ⟨U, ?_⟩
        intro i j hj hji
        rcases Nat.lt_or_ge j.val k with hj' | hj'
        · exact hU i j hj' hji
        have hj₀ : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
        subst j
        by_contra hi
        let V := Matrix.GeneralLinearGroup.swap ℤ i₀ i * U
        have hV : V.val * A = Matrix.swap ℤ i₀ i * (U.val * A) := by
          change (Matrix.swap ℤ i₀ i * U.val) * A = _
          exact Matrix.mul_assoc _ _ _
        have hVc : cleared (V.val * A) k := hV ▸ cleared_swap (by rfl) (by exact Nat.le_of_lt hji) hU
        have hp : (V.val * A) i₀ j₀ ≠ 0 := by simpa only [hV, Matrix.swap_mul_apply_left] using hi
        exact H ⟨_, V, hVc, hp, rfl⟩
    · obtain ⟨U, hU⟩ := ind
      exact ⟨U, fun i j _ h => hU i j (by omega) h⟩
  · obtain ⟨U, hU⟩ := ind
    exact ⟨U, fun i j _ h => hU i j (by omega) h⟩

/-- Integer row operations put a rectangular integral matrix in upper trapezoidal form. -/
theorem triangularize {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℤ) :
    ∃ U V : Matrix (Fin r) (Fin r) ℤ, U * V = 1 ∧ V * U = 1 ∧
      ∀ i j, j.val < i.val → (U * A) i j = 0 := by
  have h (k : ℕ) : ∃ U : (Matrix (Fin r) (Fin r) ℤ)ˣ, cleared (U.val * A) k := by
    induction k with
    | zero => exact ⟨1, fun i j hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ m ih => exact step_cleared A ih
  obtain ⟨U, hU⟩ := h d
  exact ⟨U.val, U.inv, U.val_inv, U.inv_val, fun i j => hU i j j.isLt⟩

end CyclicPack
