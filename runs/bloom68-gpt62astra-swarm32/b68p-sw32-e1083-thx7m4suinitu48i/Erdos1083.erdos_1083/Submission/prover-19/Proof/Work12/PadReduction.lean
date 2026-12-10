import Submission.Proof.Work12.PadGeometry
import Submission.Proof.Work12.PadPeel
import Submission.Proof.Work12.PadResidual
import Submission.Proof.Work12.DonorPrice

/-! # Reverse implication for the compressed polar incidence induction

Peel the lifted family, whose red caps cannot be assumed, at twice the original
radius. Returning each nontrivial block to its original red span increases the
red order strictly, so the only residual containing the same red order is priced
by the stated *split* claim. The theorem is uniform over all real ambient models
and covers either mode including `P = B` and the degenerate radical boundary.
-/
namespace Erdos1083.Pad12
open PolarClaims5 QuadraticMap Finset

theorem term_of_split_and_higher {m : Mode} {P B e f : ℕ} {ε : ℝ} (hPB : P ≤ B)
    (he : e < P) (hf : f < B) (hε : 0 ≤ ε)
    (sp : SplitClaim RealCanon B (B-P+e) f 4 ε)
    (higher : ∀ t, e < t → t < P → TermClaim RealCanon m P B t f ε) :
    TermClaim RealCanon m P B e f ε := by
  classical
  obtain ⟨K,hK,hres⟩ := pad_residual_price hPB he hf sp
  obtain ⟨J,hJ,hblock⟩ := block_price.{0} he hf hε higher
  refine ⟨K+J+2, by positivity, ?_⟩
  intro V _ _ _ Q hd R hR X Y hX hY hA
  obtain ⟨C⟩ := exists_model m Q hd hPB hX.mem_carrier hA
  obtain ⟨X0,blocks,hs,hg,hF,hdis,hbound⟩ := exists_pad_peel C hPB he hf hR hX hY
  have h₁ := hres V Q hd R hR X Y hX hY C X0 hs hg
  have h₂ := hblock V Q hd R hR X Y hX hY hA blocks id
    (fun F h => (hF F h).1) (fun F h => (hF F h).2) hdis
  let n := (P-e)+(B-f)-1
  have h₃ : ((2 * R^n : ℕ) : ℝ) ≤ 2*price (P-e) (B-f) R ε := by
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [price, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) (le_add_of_nonneg_right hε)
  calc
    _ ≤ ((flags Annihilates X0 Y).card : ℝ) +
        ((∑ F ∈ blocks, F.card * (Y.filter (Annihilates (F.sup id))).card : ℕ) : ℝ) + (2 * R^n : ℕ) := by
          exact_mod_cast hbound
    _ ≤ K * price (P-e) (B-f) R ε + J * price (P-e) (B-f) R ε + 2*price (P-e) (B-f) R ε :=
          add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

/-- Eliminate all the promoted compressed calls as well. At fixed budgets and
blue order, only the split claims at this and higher *red* orders are required. -/
theorem term_of_splits {m : Mode} {P B e f : ℕ} {ε : ℝ} (hPB : P ≤ B)
    (he : e < P) (hf : f < B) (hε : 0 ≤ ε)
    (hs : ∀ t, e ≤ t → t < P → SplitClaim RealCanon B (B-P+t) f 4 ε) :
    TermClaim RealCanon m P B e f ε := by
  suffices H : ∀ k t, P-t=k → e≤t → t<P → TermClaim RealCanon m P B t f ε from H _ e rfl le_rfl he
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t htk het htp
    apply term_of_split_and_higher hPB htp hf hε (hs t het htp)
    intro u htu hup
    exact ih (P-u) (by omega) u rfl (het.trans htu.le) hup

end Erdos1083.Pad12
