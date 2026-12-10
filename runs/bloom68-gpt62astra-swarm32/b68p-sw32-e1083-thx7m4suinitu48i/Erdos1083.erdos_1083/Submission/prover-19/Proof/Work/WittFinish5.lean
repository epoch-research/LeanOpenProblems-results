import Submission.Proof.Work.WittSingularRoot5
import Submission.Proof.Work3.FoldedForest
import Submission.Proof.Work.JointCalls19

/-! # Root accounting for bare Witt inputs

A nonsingular parent is covered directly. On a singular parent, pay for the removed
original pairs and use the four unconditional matrix roots on the residual. Neither
passing to the residual nor summing an overlapping cover is a recursive call.
-/
noncomputable section
namespace Erdos1083.WittFinish5
open PolarClaims5 PolarForest32 FoldedForest
open WittFrame5 (Covered MatrixMask)
open WittSingularHigh5 (BareInput residual)
open Module (finrank)
open scoped BigOperators

abbrev Fam (a b : ℕ) : Family a b := termFamily RealCanon .witt a b 0 0

/-- Both the degree and the number of nonsingular roots precede the input. -/
abbrev NonsingularRoots (a b : ℕ) : Prop :=
  ∃ D N : ℕ, ∀ i : BareInput a b, finrank ℝ i.A.Q.radical = 0 → Covered (F := Fam a b) i D N

open Classical in
/-- Only the original flags removed by the singular precharge, not the residual. -/
abbrev RemovedPrice (a b : ℕ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i : BareInput a b, 0 < finrank ℝ i.A.Q.radical →
    (((Fam a b).flags i \ (Fam a b).flags (residual i)).card : ℝ) ≤ C * price a b i.R ε

variable {a b : ℕ} {ε : ℝ}

/-- Sum bounds on the original pair masks, allowing overlaps or an empty cover. -/
private theorem covered_cost {F : Family a b} {i : F.ι} {d n : ℕ} {C δ η K P : ℝ}
    (root : Covered (F := F) i d n)
    (pay : ∀ E ⊆ F.flags i, MatrixMask F d i E → (E.card : ℝ) ≤ (C + δ*K)*P)
    (budget : (n : ℝ)*δ ≤ η) (hK : 0 ≤ K) (hP : 0 ≤ P) :
    ((F.flags i).card : ℝ) ≤ (n*C + η*K)*P := by
  classical
  obtain ⟨E, he, cover⟩ := root
  have hc : (F.flags i).card ≤ ∑ k, (E k).card :=
    (Finset.card_le_card cover).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ k, ((E k).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _k : Fin n, (C + δ*K)*P :=
      Finset.sum_le_sum fun k _ ↦ pay (E k) (he k).1 (he k).2
    _ = n * ((C + δ*K)*P) := by simp [nsmul_eq_mul]
    _ = (n*C + (n*δ)*K)*P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right budget hK)) hP

/-- Affordability of the *full original flags*, from exactly the nonsingular cover,
singular removed-flag price and matrix-mask affordability. No monotonicity of the
matrix format and no same-radius induction hypothesis are needed. -/
theorem full_affordable (ha : 2 ≤ a) (hab : a ≤ b) (nonsingular : NonsingularRoots a b)
    (removed : RemovedPrice a b ε) (paid : Affordable (Fam a b) ε (MatrixMask (Fam a b))) :
    Affordable (Fam a b) ε (full (Fam a b)) := by
  classical
  obtain ⟨D, N, roots⟩ := nonsingular
  obtain ⟨A, _, precharge⟩ := removed
  intro _ η hη
  let δ := η / ((N : ℝ) + 5)
  have hden : 0 < (N : ℝ) + 5 := by positivity
  have hδ : 0 < δ := div_pos hη hden
  have spend (t : ℝ) (ht : t ≤ (N : ℝ) + 5) : t*δ ≤ η := calc
    _ ≤ ((N : ℝ) + 5)*δ := mul_le_mul_of_nonneg_right ht hδ.le
    _ = δ*((N : ℝ) + 5) := mul_comm _ _
    _ = η := div_mul_cancel₀ η hden.ne'
  obtain ⟨C, R, hC, pay⟩ := paid D δ hδ
  obtain ⟨S, r, _, payRes⟩ := paid 8 δ hδ
  let T := max ((N : ℝ)*C) (A + 4*S)
  have hT : (N : ℝ)*C ≤ T := le_max_left ..
  have hS : A + 4*S ≤ T := le_max_right ..
  refine ⟨T, max R r, (mul_nonneg (Nat.cast_nonneg N) hC).trans hT, ?_⟩
  intro i hi E _ hE K hK ih
  change E = (Fam a b).flags i at hE
  subst E
  have hP : 0 ≤ price a b i.R ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hr : finrank ℝ i.A.Q.radical = 0
  · have large : R ≤ i.R := (le_max_left R r).trans hi
    have hc := covered_cost (roots i hr)
      (fun E he hm ↦ pay i large E he hm K hK ih)
      (spend N (le_add_of_nonneg_right (by norm_num))) hK hP
    exact hc.trans (mul_le_mul_of_nonneg_right (add_le_add hT le_rfl) hP)
  · have pos := Nat.pos_of_ne_zero hr
    have root := WittFrame5.singular_residual ha hab i pos
    -- These are definitional: the residual changes only X, Y and their good-input proofs.
    have large : r ≤ (residual i).R := (le_max_right R r).trans hi
    have smaller : Smaller (Fam a b) ε (residual i) K := ih
    have hc := covered_cost root
      (fun E he hm ↦ payRes (residual i) large E he hm K hK smaller)
      (spend 4 (by linarith only [Nat.cast_nonneg (α := ℝ) N])) hK hP
    have sub : (Fam a b).flags (residual i) ⊆ (Fam a b).flags i :=
      fun _ he ↦ ((WittSingularHigh5.residual_flags i).mp he).1
    calc
      _ = (((Fam a b).flags i \ (Fam a b).flags (residual i)).card : ℝ) +
            (((Fam a b).flags (residual i)).card : ℝ) := by
              exact_mod_cast (Finset.card_sdiff_add_card_eq_card sub).symm
      _ ≤ A * price a b i.R ε + (4*S + η*K) * price a b i.R ε := add_le_add (precharge i pos) hc
      _ = (A + 4*S + η*K) * price a b i.R ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add hS le_rfl) hP

/-- Close the strict-radius recurrence just once, after recovering the original flags. -/
theorem term_of_roots (ha : 2 ≤ a) (hab : a ≤ b) (nonsingular : NonsingularRoots a b)
    (removed : RemovedPrice a b ε) (paid : Affordable (Fam a b) ε (MatrixMask (Fam a b))) :
    TermClaim RealCanon .witt a b 0 0 ε :=
  term_of_affordable (full_affordable ha hab nonsingular removed paid)

/-- The actual joint-induction callback. The singular precharge may use only bare
claims at strictly lower blue budget (at the same loss); the matrix engine gets the
strict-leaf bill from the master. -/
theorem bareStep
    (nonsingular : ∀ {a b : ℕ}, 2 ≤ a → a ≤ b → NonsingularRoots a b)
    (removed : ∀ {a b : ℕ} {ε : ℝ}, 2 ≤ a → a ≤ b → 0 < ε →
      (∀ b' : ℕ, a ≤ b' → b' < b → TermClaim RealCanon .witt a b' 0 0 ε) → RemovedPrice a b ε)
    (paid : ∀ {a b : ℕ} {ε : ℝ}, 2 ≤ a → a ≤ b → 0 < ε →
      DirtyBill (Fam a b) ε → Affordable (Fam a b) ε (MatrixMask (Fam a b))) :
    PolarJoint19.BareStep .witt := by
  intro a b hab ha calls ε hε bill
  exact term_of_roots ha hab (nonsingular ha hab)
    (removed ha hab hε (fun b' hab' hb' ↦ calls.lowerBlue b' hb' hab' (by omega) ε hε))
    (paid ha hab hε bill)

end Erdos1083.WittFinish5
