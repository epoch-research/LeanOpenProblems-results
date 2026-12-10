import Submission.Proof.Work.OrderZeroStar16
import Submission.Proof.Work.LowModRank16
import Submission.Proof.Work.NonNullStar16

/-! .                                                             

                                                                               
                                                                            
                                                                               
                                                                  
-/

noncomputable section
namespace Erdos1083.NarrowInputs16
open Module (finrank)
open Finset QuadraticMap PolarClaims5

/-- .                                                                       -/
theorem low_rank_selected {d e L : ℕ} {ε : ℝ} (he : 0 < e) (ht : e+1 < d) (hL : 2 ≤ L)
    (hε : 0 ≤ ε) (higher : SplitClaim RealCanon d (e+1) 0 L ε)
    (witt : TermClaim RealCanon .witt (d-e) d 0 0 ε) (lower : SplitClaim RealCanon (d-e) 0 0 L ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), finrank ℝ V = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 →
      ∀ (K : Space V), finrank ℝ K ≤ e+1 → ∀ (R : ℕ), 1 ≤ R →
      ∀ (X Y Z : Finset (Space V)), Good (RealCanon (associated Q)) d e R X →
      Good (RealCanon (associated Q)) d 0 R Y → Z ⊆ X →
      (∀ U ∈ Z, Perp (associated Q) U U ∧ finrank ℝ U = e+1) →
      (∀ U ∈ Z, finrank ℝ (U.map K.mkQ) ≤ 1) →
      ∀ E ⊆ ordinary (associated Q) d e 0 R L X Y,
        (∀ z ∈ E, z.1 ∈ Z ∧ z.2 ≤ LinearMap.BilinForm.orthogonal (associated Q) K) →
        (E.card : ℝ) ≤ C * price (d-e) d R ε :=
  LowModRank16.selected_price he ht hL hε higher witt
    (OrderZeroStar16.red_star_price (by omega) hL hε lower)

/-- .                                                                            
                                                                                    -/
theorem nonnull_star_selected {d e : ℕ} {ε : ℝ} (hed : e < d) (hε : 0 ≤ ε)
    (witt : TermClaim RealCanon .witt (d-e) d 0 0 ε)
    (negative : ∀ r ≤ e, TermClaim RealCanon .neg (d-e) (d-r) 0 0 ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), finrank ℝ V = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 →
      ∀ (R : ℕ), 1 ≤ R → ∀ (X Y : Finset (Space V)), Good (RealCanon (associated Q)) d e R X →
      Good (RealCanon (associated Q)) d 0 R Y → ∀ L, ∀ E ⊆ ordinary (associated Q) d e 0 R L X Y,
      (∃ K : Space V, finrank ℝ K = e+1 ∧ ∀ z ∈ E, K ≤ z.1 ∧ finrank ℝ z.1 = e+2) →
      (E.card : ℝ) ≤ C * price (d-e) d R ε := by
  classical
  obtain ⟨C, hC, star⟩ := NonNullStar16.star_bound hed hε witt negative
  refine ⟨C, hC, ?_⟩
  intro V _ _ _ Q hd hp hn R hR X Y hX hY L E hE ⟨K, hK, pages⟩
  let Z := E.image Prod.fst
  have hZX : Z ⊆ X := by
    intro U hU
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hU
    exact (mem_flags.mp (hE hz)).1
  have hpages : ∀ U ∈ Z, K ≤ U ∧ finrank ℝ U = e+2 := by
    intro U hU
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hU
    exact pages z hz
  have hsub : E ⊆ flags (Perp (associated Q)) Z Y := by
    intro z hz
    obtain ⟨_, hy, hp', _⟩ := mem_flags.mp (hE hz)
    exact mem_flags.mpr ⟨mem_image_of_mem _ hz, hy, hp'⟩
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    (star V Q hd hp hn K hK R hR Z Y (hX.mono hZX) hY hpages)

open Lean in
run_cmd do
  let env ← getEnv
  if env.contains `Erdos1083.PolarOuter19.SplitCalls then
    throwError "minimal-input client must not import the forward outer recursion"

#print axioms low_rank_selected
#print axioms nonnull_star_selected
end Erdos1083.NarrowInputs16
