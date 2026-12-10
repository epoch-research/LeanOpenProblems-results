import Submission.CapCleanJ
import Submission.CapQuot

/-!
# Consuming the normalized cleanup bounds

An importing client for the existing class extractor and quotient theorem.
No further combinatorial or asymptotic hypotheses are needed for their use.
The last statement is the raw finite input to `Endgame.cappedBases_of_finite`.
-/
noncomputable section
namespace E713.CapCleanClient

open scoped Classical in
/-- A correctly scaled choice of analytical error for `extract_classes`. -/
theorem classes_of_clean {n K : ℕ} {H G : SimpleGraph (Fin n)} {A ε t : ℝ}
    (c : CapClean.CleanAt H G K A 1 t) (hA : 0 ≤ A) (hε : 0 < ε)
    (ht : t ≤ CapClasses.defectBudget A ε/2) : Nonempty (CapClasses.Certificate G K ε) := by
  have hk := c.threshold_lo
  apply CapClasses.extract_classes G (by omega) c.locked (by simpa only [one_mul,Fintype.card_fin] using c.threshold_hi)
    hA hε (by simpa only [Fintype.card_fin] using c.degree_le)
  rw [Fintype.card_fin]
  linarith only [c.variance_le,c.nongeneric_le,mul_le_mul_of_nonneg_right ht (sq_nonneg (n:ℝ))]

open scoped Classical in
/-- Follows from cleanup and the published class/quotient APIs. Holds at every
fixed host cap, with arbitrary initial adjacency decision procedure. -/
theorem capped_bases (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], J.Free H →
      (∀ v, (H.degree v : ℝ) ≤ A*Real.sqrt n) → (Real.sqrt 8-δ)*CapClip.rate n ≤ 2*(H.edgeFinset.card : ℝ) →
        ∃ (m : ℕ) (F : SimpleGraph (Fin m)), (1-ε)*(n : ℝ) ≤ 8*(m : ℝ) ∧ 8*m ≤ n ∧
          SqFree F ∧ J.Free (eightClone F) ∧ (1-ε)*CapClip.rate m ≤ 2*(F.edgeFinset.card : ℝ) := by
  let t := min ε (CapClasses.defectBudget A ε/2)
  have ht : 0 < t := lt_min hε (half_pos (CapClasses.defectBudget_pos hA.le hε))
  obtain ⟨δ,hδ,N,hN⟩ := CapCleanJ.capped_near A 1 t hA (by norm_num) ht
  refine ⟨δ,hδ,N,fun n hn H dec hJ hdeg hnear => ?_⟩
  have hi := Subsingleton.elim dec (fun x y => Classical.propDecidable (H.Adj x y))
  subst dec
  obtain ⟨G,K,c⟩ := hN n hn H hJ hdeg hnear
  obtain ⟨Q⟩ := classes_of_clean c hA.le hε (min_le_right ..)
  have hG : J.Free G := fun hj => hJ (hj.trans_le c.le_host)
  have hnear' : (Real.sqrt 8-t)*(Fintype.card (Fin n) : ℝ)*Real.sqrt (Fintype.card (Fin n)) ≤
      2*(G.edgeFinset.card : ℝ) := by simpa only [Fintype.card_fin,CapClip.rate,mul_assoc] using c.near
  obtain ⟨m,F,ho,hnm,hs,hf,he⟩ := CapQuot.exists_free_dense_base G Q c.locked hG hnear'
  have hr : 2 ≤ Real.sqrt (8 : ℝ) := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have htε : t ≤ ε := min_le_left ..
  have hg : 1-ε ≤ 1-(t+ε)/Real.sqrt 8 := by
    have hw : t+ε ≤ ε*Real.sqrt 8 := by linarith only [htε,mul_le_mul_of_nonneg_left hr hε.le]
    linarith only [(div_le_iff₀ (by positivity : 0 < Real.sqrt (8:ℝ))).mpr hw]
  exact ⟨m,F,by simpa only [Fintype.card_fin] using ho,by simpa only [Fintype.card_fin] using hnm,hs,hf,
    (mul_le_mul_of_nonneg_right hg (CapClip.rate_nonneg m)).trans (by simpa only [CapClip.rate,mul_assoc] using he)⟩

open scoped Classical in
/-- Literal finite quantifiers and normalizations of the outer assembly. -/
theorem capped_base_finite : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ H : SimpleGraph (Fin n), J.Free H → (∀ v, (H.degree v : ℝ) ≤ 2*Real.sqrt (8*(n : ℝ))) →
      (Real.sqrt 8-δ)*CapClip.rate n ≤ 2*(H.edgeFinset.card : ℝ) →
        ∃ (m : ℕ) (F : SimpleGraph (Fin m)), (1-ε)*(n : ℝ) ≤ 8*(m : ℝ) ∧ 8*m ≤ n ∧
          SqFree F ∧ J.Free (eightClone F) ∧ (1-ε)*CapClip.rate m ≤ 2*(F.edgeFinset.card : ℝ) := by
  intro ε hε _
  obtain ⟨δ,hδ,N,hN⟩ := capped_bases (2*Real.sqrt 8) ε (by positivity) hε
  exact ⟨δ,hδ,N,fun n hn H hJ hdeg => hN n hn H hJ (by
    simpa only [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8),mul_assoc] using hdeg)⟩

end E713.CapCleanClient
