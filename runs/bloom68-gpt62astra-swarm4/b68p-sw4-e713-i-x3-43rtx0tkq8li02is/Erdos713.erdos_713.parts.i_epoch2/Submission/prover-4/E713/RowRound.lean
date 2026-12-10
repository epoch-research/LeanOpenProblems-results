import Submission.E713.RowNormalize
import Submission.E713.RowGood

/-! Robust Latin order rounding for saturated permutation rows. -/
open Finset
open scoped BigOperators Classical
namespace E713.Latin
noncomputable section
open RowRounding

/-- Quantitative form of order rounding. Both the window and the admissible defect
can shrink: for example, take `δ = η³ / 76` for positive `η < 1/1000`. -/
theorem roundRowsQuant {R X : Type*} [Fintype R] [Fintype X] [Nonempty R] [Nonempty X]
    (σ : R → Equiv.Perm X) {δ η : ℝ} (hδ : 0 ≤ δ) (hdη : δ ≤ η) (he : 0 < η)
    (het : η < 1/1000) (hsmall : 76*δ ≤ η^3)
    (hl : (1-δ)*(Fintype.card X : ℝ) ≤ Fintype.card R)
    (hu : (Fintype.card R : ℝ) ≤ (1+δ)*(Fintype.card X : ℝ))
    (hcov : (1-δ)*(Fintype.card X : ℝ)^2 ≤ ∑ x : X, (imageCard σ x : ℝ))
    (hsep : ∀ r s, r ≠ s → 1-δ ≤ dh (σ r) (σ s)) (hint : interDef σ ≤ δ) :
    ∃ k : ℕ, (1-10*η)*(1-δ)*(Fintype.card X : ℝ) ≤ (2:ℝ)^k ∧
      (2:ℝ)^k ≤ (1+10*η)*(1+δ)*(Fintype.card X : ℝ) := by
  have hs : sz X ≤ 2*sz R := by
    have h := mul_le_mul_of_nonneg_right (by linarith only [hdη, het] : 1/2 ≤ 1-δ) (sz_pos X).le
    linarith only [h, hl]
  have ht : sz R ≤ 2*sz X := hu.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hdη,het] : 1+δ ≤ 2) (sz_pos X).le)
  obtain ⟨q, hsq, hcomm⟩ := normalized σ hint
  let p := normalizeRows σ q
  have hcov' : (1-δ)*sz X^2 ≤ ∑ x, (imageCard p x : ℝ) := by
    simpa only [p, normalize_image] using hcov
  obtain ⟨hmiss,hex⟩ := coverage p hδ hs hu hcov'
  have hcl := closure p hs ht
  have hmean : av (fun r => dh ((p r)^2) 1) + av (fun r => av (cost p r)) ≤ η^3 := by
    change commMean p ≤ 3*δ at hcomm
    change av (fun r => dh ((p r)^2) 1) ≤ δ at hsq
    linarith only [hsmall, hcl, hmiss, hex, hcomm, hsq]
  have hsep' (r s : R) (hn : r ≠ s) : 1-η ≤ dh (p r) (p s) := by
    rw [normalize_dh]; exact (sub_le_sub_left hdη _).trans (hsep r s hn)
  obtain ⟨k,hk,hk'⟩ := round_of_cost p q (normalize_self σ q) η he het hsep' hmean
  refine ⟨k, ?_, ?_⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl (by linarith only [het])).trans hk
  · rw [mul_assoc]
    exact hk'.trans (mul_le_mul_of_nonneg_left hu (by linarith only [he]))

/-- Sufficiently saturated, separated permutation rows with sufficiently small
intercalate defect have degree in the fixed binary window. -/
theorem roundRows : ∃ δ : ℝ, 0 < δ ∧
    ∀ (R X : Type*) [Fintype R] [Fintype X] [Nonempty R] [Nonempty X] (σ : R → Equiv.Perm X),
    (1-δ)*(Fintype.card X : ℝ) ≤ Fintype.card R →
    (Fintype.card R : ℝ) ≤ (1+δ)*(Fintype.card X : ℝ) →
    (1-δ)*(Fintype.card X : ℝ)^2 ≤ ∑ x : X, (imageCard σ x : ℝ) →
    (∀ r s, r ≠ s → 1-δ ≤ dh (σ r) (σ s)) → interDef σ ≤ δ → BinWindow (Fintype.card X) := by
  let δ : ℝ := 1/10^18
  let η : ℝ := 1/10000
  refine ⟨δ, by norm_num [δ], ?_⟩
  intro R X _ _ _ _ σ hl hu hcov hsep hint
  obtain ⟨k,hlo,hhi⟩ := roundRowsQuant σ (δ := δ) (η := η) (by norm_num [δ])
    (by norm_num [δ,η]) (by norm_num [η]) (by norm_num [η]) (by norm_num [η,δ]) hl hu hcov hsep hint
  refine ⟨k, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (by norm_num [δ,η] : (9:ℝ)/10 ≤ (1-10*η)*(1-δ))
      (sz_pos X).le).trans hlo
  · exact hhi.trans (mul_le_mul_of_nonneg_right (by norm_num [δ,η] : (1+10*η)*(1+δ) ≤ (11:ℝ)/10)
      (sz_pos X).le)

end
end E713.Latin
