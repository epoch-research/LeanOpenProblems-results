import Submission.PortalDet

/-! Integer portal matrices with arbitrarily small excess normalized determinant. -/

namespace E1

open Matrix
open scoped BigOperators

namespace Portal

/-- First choose the odd arity so the feedback alone fits in the slack.
Only after fixing this arity do we choose the tolerance for the child. -/
private theorem arity_slack (h ε : ℝ) (hh : 1 < h) (hε : 0 < ε) :
    ∃ (a : ℕ) (η : ℝ), 0 < a ∧ 0 < η ∧
      (1 + η) ^ (a+a+1) * (1 + h⁻¹ ^ (a+a+1)) < 1 + ε := by
  have hinv := inv_lt_one_of_one_lt₀ hh
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hinv
  let a := k + 1
  let d := a+a+1
  have hk' : k ≤ d := by dsimp [d, a]; omega
  have small : h⁻¹ ^ d < ε :=
    (pow_le_pow_of_le_one (inv_nonneg.mpr (by linarith)) hinv.le hk').trans_lt hk
  have cont : ContinuousAt (fun x : ℝ => (1+x)^d * (1+h⁻¹^d)) 0 := by fun_prop
  have atZero : (1+(0:ℝ))^d * (1+h⁻¹^d) < 1+ε := by simpa using small
  obtain ⟨η, hη, hfit⟩ := (cont.tendsto.eventually_lt_const atZero).exists_gt
  exact ⟨a, η, Nat.succ_pos _, hη, hfit⟩

private noncomputable def normalizedDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℤ) : ℝ := (C.det : ℝ) / 2 ^ Fintype.card ι

private def Available (r : ℕ) (ε : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (C : Matrix ι ι ℤ) (p : ι),
    (∀ j, ∑ i, C i j = (r:ℤ)+2) ∧ Certified C p ∧ 0 < C.det ∧ normalizedDet C < 1+ε

private theorem build (r : ℕ) : ∀ ε : ℝ, 0 < ε → Available r ε := by
  induction r with
  | zero =>
    intro ε hε
    let C : Matrix Unit Unit ℤ := of fun _ _ => 2
    refine ⟨Unit, inferInstance, inferInstance, C, (), ?_, ?_, ?_, ?_⟩
    · simp [C]
    · constructor
      · intro z hz
        have h := OnePort.leaf.cube (z ()) (by intro j; simpa [C, mulVec, dotProduct] using hz ())
        funext i; cases i; exact h
      · intro z e _ _ _
        simp [C, mulVec, dotProduct]; ring_nf; rfl
    · norm_num [C]
    · simpa [normalizedDet, C] using hε
  | succ r ih =>
    intro ε hε
    let h : ℤ := (r : ℤ) + 2
    have hh : (1:ℝ) < h := by dsimp [h]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
    have h0 : (0:ℝ) < h := by linarith
    obtain ⟨a, η, ha, hη, hfit⟩ := arity_slack h ε hh hε
    let d := a+a+1
    have hd : 2 ≤ d := by dsimp [d]; omega
    have he : Even (d-1) := ⟨a, rfl⟩
    obtain ⟨ι, fi, di, C, p, hc, hcert, hpos, hb⟩ := ih η hη
    let C' := parent C p (finRotate d)
    let o : Fin d := ⟨0, by omega⟩
    have hu := det_parent hd he C p h (by exact_mod_cast h0.ne') hc
    have cp : (0:ℝ) < C.det := by exact_mod_cast hpos
    have cp' : (0:ℝ) < C'.det := by dsimp only [C']; rw [hu]; positivity
    refine ⟨Fin d × ι, inferInstance, inferInstance, C', (o,p), ?_, ?_, by exact_mod_cast cp', ?_⟩
    · intro j
      calc ∑ i, C' i j = h+1 := parent_col C p (finRotate d) h hc j
           _ = _ := by dsimp [h]; ring
    · exact parent_certified C p (finRotate d) o a (cycle_period hd) hcert
    · have upd : normalizedDet C' = normalizedDet C ^ d * (1 + (h:ℝ)⁻¹ ^ d) := by
        simp only [normalizedDet, C', hu, Fintype.card_prod, Fintype.card_fin, div_pow]
        rw [Nat.mul_comm d _, pow_mul]; ring
      rw [upd]
      calc _ ≤ (1+η)^d * (1 + (h:ℝ)⁻¹ ^ d) := by
             apply mul_le_mul_of_nonneg_right _ (by positivity)
             exact pow_le_pow_left₀ (by unfold normalizedDet; positivity) hb.le d
           _ < 1+ε := hfit

end Portal

open Portal in
/-- At every depth there is an integer matrix passing the full cube test,
with column sum `r+2` and normalized determinant strictly below `1+ε`. -/
theorem portal_exists (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (C : Matrix (Fin (m+1)) (Fin (m+1)) ℤ),
      (∀ j, ∑ i, C i j = (r:ℤ)+2) ∧
      (∀ z, (∀ i, |(C *ᵥ z) i| ≤ 1) → z = 0) ∧
      0 < C.det ∧ (C.det:ℝ) < (1+ε) * 2^(m+1) := by
  obtain ⟨ι, fi, di, C, p, hc, hcert, hpos, hb⟩ := build r ε hε
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨p⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
  let e := Fintype.equivFinOfCardEq hm
  refine ⟨m, C.reindex e e, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (e.symm.sum_comp (fun i => C i (e.symm j))).trans (hc _)
  · intro z hz
    have ho : z ∘ e = 0 := hcert.cube _ (fun i => by
      simpa [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv] using hz (e i))
    funext j
    simpa using congrFun ho (e.symm j)
  · rwa [det_reindex_self]
  · rw [det_reindex_self]
    apply (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^(m+1))).mp
    simpa only [normalizedDet, hm] using hb

end E1
