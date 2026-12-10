import Submission.CodeDefs

/-! # Injectivity of the checksum on each cardinality fiber -/

namespace Erdos1Switch

section Orbit

variable {ι : Type} [Fintype ι]

private noncomputable def vertex (c : Code ι) (S : Finset ι) : ℕ → Finset ι
  | 0 => S
  | j + 1 => (c.move (vertex c S j)).choose

/-- The count `e` records wrapped moves. If it is zero, every step gained one element. -/
private theorem vertex_balance (c : Code ι) (S : Finset ι) (j : ℕ) :
    ∃ e : ℕ, value c.w (vertex c S j) + 2 ^ Fintype.card ι * e = value c.w S + j * c.q ∧
      (e = 0 → (vertex c S j).card = S.card + j) := by
  induction j with
  | zero => exact ⟨0, by simp [vertex], by simp [vertex]⟩
  | succ j ih =>
    obtain ⟨e, hbal, hcard⟩ := ih
    rcases (c.move (vertex c S j)).choose_spec with ⟨hs, hgain⟩ | hwrap
    · refine ⟨e, ?_, ?_⟩
      · simp only [vertex, hs, Nat.succ_mul]
        omega
      · intro he
        exact hgain.trans (congrArg (· + 1) (hcard he))
    · refine ⟨e + 1, ?_, by simp⟩
      simp only [vertex, Nat.mul_succ, Nat.succ_mul]
      omega

/-- The first cube-size many vertices have distinct checksums modulo the cube size,
and hence exhaust the cube. -/
private theorem vertex_surjective (c : Code ι) (S : Finset ι) :
    Function.Surjective (fun j : Fin (2 ^ Fintype.card ι) => vertex c S j) := by
  let B := 2 ^ Fintype.card ι
  let f : Fin B → Finset ι := fun j => vertex c S j
  have hcop : Nat.Coprime B c.q := c.odd.coprime_two_left.pow_left _
  have hmod (j : ℕ) : value c.w (vertex c S j) ≡ value c.w S + j * c.q [MOD B] := by
    obtain ⟨e, hbal, _⟩ := vertex_balance c S j
    change value c.w (vertex c S j) + B * e = _ at hbal
    rw [← hbal]
    simp
  have hinj : Function.Injective f := by
    intro i j hij
    refine Fin.ext (Nat.ModEq.eq_of_lt_of_lt ?_ i.isLt j.isLt)
    apply Nat.ModEq.cancel_right_of_coprime hcop
    apply Nat.ModEq.add_left_cancel' (value c.w S)
    calc
      _ ≡ value c.w (f i) [MOD B] := (hmod i).symm
      _ = value c.w (f j) := congrArg (value c.w) hij
      _ ≡ _ [MOD B] := hmod j
  exact ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp [B]⟩).2

end Orbit

/-- Within a fixed cardinality, the checksum modulo `c.q` determines the finset. -/
theorem code_inj {ι : Type} [Fintype ι] (c : Code ι) (S T : Finset ι)
    (hc : S.card = T.card) (hm : Nat.ModEq c.q (value c.w S) (value c.w T)) : S = T := by
  wlog hle : value c.w S ≤ value c.w T generalizing S T
  · exact (this T S hc.symm hm.symm (le_of_not_ge hle)).symm
  let B := 2 ^ Fintype.card ι
  obtain ⟨j, hj⟩ := vertex_surjective c S T
  change vertex c S j.val = T at hj
  obtain ⟨e, hbal, hcard⟩ := vertex_balance c S j.val
  rw [hj] at hbal hcard
  change value c.w T + B * e = value c.w S + j.val * c.q at hbal
  -- Modulo q, the equal endpoint checksums cancel, leaving only the wrap term.
  have hmod : value c.w T + B * e ≡ value c.w S + 0 [MOD c.q] := by
    rw [hbal]
    simp
  have hcop : Nat.Coprime c.q B := c.odd.coprime_two_right.pow_right _
  have hdvd : c.q ∣ e := hcop.dvd_of_dvd_mul_left
    (Nat.modEq_zero_iff_dvd.mp (hm.symm.add_left_cancel hmod))
  have hlt : e < c.q := by
    apply Nat.lt_of_mul_lt_mul_left (a := B)
    calc
      B * e ≤ j.val * c.q := by omega
      _ < B * c.q := Nat.mul_lt_mul_of_pos_right j.isLt c.odd.pos
  have hgain := hcard (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
  have hj0 : j.val = 0 := by omega
  simpa only [hj0, vertex] using hj

end Erdos1Switch
