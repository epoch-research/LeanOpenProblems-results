import Submission.Proof.BrunBracket

/-! # Bonferroni comparison of two row measures

Apply the unit `block_bracket` on singleton intervals, then sum against the
weight. Only positivity on the interval being summed is needed. The comparison
itself uses just the two brackets, not a coupling of their points or hits.
-/

namespace Erdos970.Research.Brun.Edge
open Finset
noncomputable section

/-- Mass on the multiples of `d` in `[a,a+m)` surviving the primes of `s`. -/
def livMass (w : ℤ → ℝ) (s : Finset ℕ) (d : ℕ) (a : ℤ) (m : ℕ) : ℝ :=
  ∑ x ∈ liv s d a m, w x

@[simp] theorem livMass_one (s : Finset ℕ) (d : ℕ) (a : ℤ) (m : ℕ) :
    livMass (fun _ => 1) s d a m = (liv s d a m).card := by simp [livMass]

/-- Signed inclusion-exclusion through degree `k`, for arbitrary row data. -/
def signedCut (s : Finset ℕ) (k : ℕ) (F : Finset ℕ → ℝ) : ℝ :=
  ∑ A ∈ cut s k, (-1 : ℝ) ^ A.card * F A

theorem mem_degreeCut {s A : Finset ℕ} {k : ℕ} : A ∈ cut s k ↔ A ⊆ s ∧ A.card ≤ k := by
  simp [cut]

private theorem mass_eq_singletons (w : ℤ → ℝ) (s : Finset ℕ) (d : ℕ) (a : ℤ) (m : ℕ) :
    livMass w s d a m = ∑ x ∈ Ico a (a+m), w x * ((liv s d x 1).card : ℝ) := by
  rw [livMass, liv, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have hI : Ico x (x+1) = {x} := by ext z; simp only [mem_Ico, mem_singleton]; omega
  simp only [liv, Nat.cast_one, hI, filter_singleton]
  split_ifs <;> simp

private theorem signedCut_mass (w : ℤ → ℝ) (s P : Finset ℕ) (k d : ℕ) (a : ℤ) (m : ℕ) :
    signedCut P k (fun A => livMass w s (d * denom A) a m) =
      ∑ x ∈ Ico a (a+m), w x * altCount s P k d x 1 := by
  simp only [signedCut, mass_eq_singletons, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp only [altCount, mul_sum, mul_left_comm]

/-- Odd/even bounds for a nonnegative weighted `liv`, with optional presieve `s`. -/
theorem weighted_block_bracket {s P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hdis : Disjoint s P)
    {d : ℕ} (hd : 0 < d) (hc : ∀ p ∈ P, d.Coprime p) (t : ℕ) (a : ℤ) (m : ℕ)
    (w : ℤ → ℝ) (hw : ∀ x ∈ Ico a (a+m), 0 ≤ w x) :
    signedCut P (2*t+1) (fun A => livMass w s (d * denom A) a m) ≤ livMass w (s ∪ P) d a m ∧
      livMass w (s ∪ P) d a m ≤ signedCut P (2*t) (fun A => livMass w s (d * denom A) a m) := by
  rw [signedCut_mass, signedCut_mass, mass_eq_singletons]
  have h x := block_bracket hP hdis d t hd hc x 1
  exact ⟨sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x).1 (hw x hx),
    sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x).2 (hw x hx)⟩

/-- The common main terms in adjacent brackets cancel except at the last level. -/
theorem signedCut_gap (s : Finset ℕ) (t : ℕ) (M : Finset ℕ → ℝ) :
    signedCut s (2*t) M - signedCut s (2*t+1) M = ∑ A ∈ s.powersetCard (2*t+1), M A := by
  have hun : cut s (2*t+1) = cut s (2*t) ∪ s.powersetCard (2*t+1) := by
    ext A
    by_cases h : A ⊆ s <;> simp [mem_degreeCut, mem_powersetCard, h]
    omega
  have hd : Disjoint (cut s (2*t)) (s.powersetCard (2*t+1)) := by
    refine disjoint_left.mpr fun A hA hB => ?_
    have := (mem_degreeCut.mp hA).2
    have := (mem_powersetCard.mp hB).2
    omega
  have htop : (∑ A ∈ s.powersetCard (2*t+1), (-1 : ℝ) ^ A.card * M A) =
      -(∑ A ∈ s.powersetCard (2*t+1), M A) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun A hA => ?_
    rw [(mem_powersetCard.mp hA).2, pow_succ, (even_two_mul t).neg_one_pow]
    ring
  simp only [signedCut, hun, sum_union hd, htop]
  ring

private theorem signedCut_error {s : Finset ℕ} {k n : ℕ} (hk : k ≤ n) {F M e : Finset ℕ → ℝ}
    (hF : ∀ A ∈ cut s n, |F A - M A| ≤ e A) :
    |signedCut s k F - signedCut s k M| ≤ ∑ A ∈ cut s n, e A := by
  have hsub : cut s k ⊆ cut s n := fun _ h => mem_degreeCut.mpr
    ⟨(mem_degreeCut.mp h).1, (mem_degreeCut.mp h).2.trans hk⟩
  calc
    _ = |∑ A ∈ cut s k, (-1 : ℝ) ^ A.card * (F A - M A)| := by
      simp only [signedCut, mul_sub, sum_sub_distrib]
    _ ≤ ∑ A ∈ cut s k, |F A - M A| := by
      simpa only [abs_mul, abs_neg_one_pow, one_mul] using
        abs_sum_le_sum_abs (fun A : Finset ℕ => (-1 : ℝ) ^ A.card * (F A - M A)) (cut s k)
    _ ≤ ∑ A ∈ cut s k, e A := sum_le_sum fun A h => hF A (hsub h)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun A hA _ => (abs_nonneg _).trans (hF A hA)

/-- Compare counts with possibly different supports, given positive-measure brackets
and a common (not necessarily multiplicative) model `M` for the retained rows.
Each side pays its row errors once. The main-term gap is exactly one level. -/
theorem compare_brackets {s : Finset ℕ} {t : ℕ} {F G M e f : Finset ℕ → ℝ} {X Y : ℝ}
    (hX : signedCut s (2*t+1) F ≤ X ∧ X ≤ signedCut s (2*t) F)
    (hY : signedCut s (2*t+1) G ≤ Y ∧ Y ≤ signedCut s (2*t) G)
    (hF : ∀ A ∈ cut s (2*t+1), |F A - M A| ≤ e A)
    (hG : ∀ A ∈ cut s (2*t+1), |G A - M A| ≤ f A) :
    |X - Y| ≤ (∑ A ∈ s.powersetCard (2*t+1), M A) +
      (∑ A ∈ cut s (2*t+1), e A) + ∑ A ∈ cut s (2*t+1), f A := by
  have hFe := (abs_le.mp (signedCut_error (Nat.le_succ _) hF)).2
  have hFo := (abs_le.mp (signedCut_error le_rfl hF)).1
  have hGe := (abs_le.mp (signedCut_error (Nat.le_succ _) hG)).2
  have hGo := (abs_le.mp (signedCut_error le_rfl hG)).1
  have hgap := signedCut_gap s t M
  exact abs_le.mpr ⟨by linarith only [hgap, hFo, hGe, hX.1, hY.2],
    by linarith only [hgap, hFe, hGo, hX.2, hY.1]⟩

end
end Erdos970.Research.Brun.Edge
