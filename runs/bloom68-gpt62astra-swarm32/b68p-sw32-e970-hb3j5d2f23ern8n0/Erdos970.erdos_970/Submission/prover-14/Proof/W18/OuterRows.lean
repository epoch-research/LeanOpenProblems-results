import Submission.Proof.W18.CofactorBudget
import Submission.Proof.W14.RowBudget
import Submission.Proof.Work7.RootTail

/-! # Outer row selection on an actual signed cover

The constants supplied by the global tree control the *same* true cofactor rows
as the signed local inverse. No estimate on any incorrectly rounded level, and no
independence of distinct rows, is needed.
-/
namespace Budget18
open Finset Filter Real Pass31 Macro14
open Sec8.Room (L)

theorem rowErr_eq_error {A : ℤ} {X d : ℕ} {B : ℝ} (hd : d ∈ slab X B) :
    rowErr pathOrdinaryMain A X d = productError A X (root X) d := by
  have he : atProduct (root X) d = globalTarget X d := (globalTarget_eq_endState hd).symm
  rw [rowErr,productError,he]; rfl

theorem sift_eq_root_survivors (A : ℤ) (X w : ℕ) :
    sift A X 1 w = ((RootTail7.survivors A X w).card : ℝ) := by
  rw [RootTail7.survivors_eq_row_one]; exact sift_eq_physical A X 1 w

theorem localCount_eq_sift (A : ℤ) (X d : ℕ) :
    (localCount A X d : ℝ) = sift (A/(d:ℤ)) (Cof13.len A X d) 1 (rowPrime d) :=
  cofactor_eq_micro_sift A X d (rowPrime d)

/-- Exactly the micro count premise at origin `A/d` and *true integer length*. -/
theorem fitted_count {A : ℤ} {X d : ℕ} {B C : ℝ} (hd : FittedRow pathOrdinaryMain A X B C d) :
    sift (A/(d:ℤ)) (Cof13.len A X d) 1 (rowPrime d) ≤
      (Cof13.len A X d : ℝ) * main (localTarget A X d) +
      C * (Cof13.len A X d : ℝ) * log (L X) / (log (Cof13.len A X d : ℝ))^2 := by
  rw [← localCount_eq_sift]; exact hd.count_le

/-- The precise f-429 count and support law, with constants before the slab location. -/
def OuterScales : Prop :=
  ∃ K₂ > (0:ℝ), ∃ K₃ > (0:ℝ), ∀ B > (0:ℝ), ∀ᶠ X : ℕ in atTop,
    1 ≤ B * log (L X) ∧ ((root X).paths.card : ℝ) ≤ K₂*X/(L X)^2 ∧
    (∑ d ∈ slab X B, W (root X) d) ≤ K₃*X/(L X)^2 ∧
    ∀ d ∈ slab X B, ((atProduct (root X) d).paths.card : ℝ) ≤ K₂ * W (root X) d

/-- The lower main estimate is needed only once at the root; this is the weaker
half of the ordinary signed-main asymptotic. -/
def LowerLaw : Prop :=
  ∃ K > (0:ℝ), ∀ s : State, s.Good → 1 ≤ s.ell →
    -(K * (1 + log s.ell) / s.ell^2) ≤ main s

/-- The local true-count supply under a cover with at most `C₀√X` prime rows. `C`
is fixed before the slab location. -/
def OuterRows (C₀ ε C : ℝ) : Prop := ∀ B : ℝ, 1 ≤ B → ∀ᶠ X : ℕ in atTop,
    ∀ (A : ℤ) (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) → (P.card : ℝ) ≤ C₀ * sqrt X →
    (∀ z ∈ Ioc A (A + (X:ℤ)), ∃ p ∈ P, (p:ℤ) ∣ z) →
    ∃ T ⊆ slab X B, (∑ d ∈ slab X B \ T, W (root X) d) ≤ ε*((X:ℝ)/(L X)^2) ∧
      ∀ d ∈ T, FittedRow pathOrdinaryMain A X B C d

private theorem root_budget {A : ℤ} {X : ℕ} {B U V K : ℝ}
    (hV : 0 ≤ V) (hK : 0 ≤ K) (hL : 1 ≤ log (L X))
    (hS : sift A X 1 (root X).w ≤ U*X*log (L X)/(L X)^2)
    (hM : -(V*(1+log (L X))/(L X)^2) ≤ main (root X))
    (hsupp : ((root X).paths.card : ℝ) ≤ K*X/(L X)^2) :
    (∑ d ∈ slab X B, rowErr pathOrdinaryMain A X d) ≤
      (U+2*V+2*K)*X*log (L X)/(L X)^2 := by
  have hsum := sum_productError A X (B * log (L X))
  have heq := sum_congr rfl (fun d (hd : d ∈ slab X B) => rowErr_eq_error (A:=A) hd)
  rw [heq]
  apply hsum.trans
  let Z := (X:ℝ)/(L X)^2
  have hZ : 0 ≤ Z := div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h1 : Z ≤ log (L X)*Z := le_mul_of_one_le_left hZ hL
  have hc : (2*K)*Z ≤ (2*K)*(log (L X)*Z) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hm : V*Z ≤ V*(log (L X)*Z) := mul_le_mul_of_nonneg_left h1 hV
  have hmain := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg X : 0 ≤ (X:ℝ))
  calc sift A X 1 (root X).w - X*main (root X) + 2*((root X).paths.card : ℝ)
      ≤ U*X*log (L X)/(L X)^2 - X * -(V*(1+log (L X))/(L X)^2) + 2*(K*X/(L X)^2) := by
          linarith only [hS,hmain,hsupp]
    _ = U*(log (L X)*Z) + V*Z + V*(log (L X)*Z) + (2*K)*Z := by dsimp [Z]; ring
    _ ≤ U*(log (L X)*Z) + V*(log (L X)*Z) + V*(log (L X)*Z) + (2*K)*(log (L X)*Z) := by
          linarith only [hc,hm]
    _ = _ := by dsimp [Z]; ring

/-- f139 §6, with the exact signed antichain, the physical prime-row cover, and
no generic three-budget hypotheses at a caller. -/
theorem cover_rows_of_scales (hs : OuterScales) (hm : LowerLaw) {C₀ ε : ℝ}
    (hC₀ : 0 < C₀) (hε : 0 < ε) : ∃ C > (0:ℝ), OuterRows C₀ ε C := by
  obtain ⟨K,hK,J,_,scales⟩ := hs
  obtain ⟨V,hV,hM⟩ := hm
  obtain ⟨U,_,tail⟩ := RootTail7.upper_root C₀ hC₀
  refine ⟨rowBudgetA (U+2*V+2*K) K J ε 1,rowBudgetA_pos hε,?_⟩
  intro B hB
  filter_upwards [scales B (zero_lt_one.trans_le hB),tail,eventually_ge_atTop (2:ℕ),
      Sec8.Room.tendsto_L.eventually_ge_atTop (exp 100)] with X hsc htail hX hLX
  obtain ⟨_,hKX,hmass,hS⟩ := hsc
  intro A P hP hcard hcover
  have hLpos : 0 < L X := (exp_pos 100).trans_le hLX
  have hlog : 1 ≤ log (L X) := (le_log_iff_exp_le hLpos).mpr
    ((exp_le_exp.mpr (by norm_num : (1:ℝ) ≤ 100)).trans hLX)
  have hell : 1 ≤ (root X).ell := (one_le_exp (by norm_num : (0:ℝ) ≤ 100)).trans hLX
  apply rowBudget_ordinary A hLX hB hε (hfloor := ?_) (hmass := hmass)
  · apply root_budget hV.le hK.le hlog ?_ (hM _ (root_good_nat hX) hell) hKX
    rw [sift_eq_root_survivors]; exact htail A P hP hcard hcover
  · intro d hd; rw [rowErr_eq_error hd]
    simpa only [neg_mul] using (neg_le_neg (hS d hd)).trans (productError_floor A X hd)

end Budget18
