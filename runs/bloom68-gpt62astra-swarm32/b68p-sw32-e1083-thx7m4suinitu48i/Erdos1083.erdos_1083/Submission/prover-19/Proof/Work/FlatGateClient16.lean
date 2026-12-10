import Submission.Proof.Work.FlatSplitPrice21
import Submission.Proof.Work.CoreStar31
import Submission.Proof.Work.JointCalls19

/-! .                                                                

                                                                               
                                                                               
-/
namespace Erdos1083.FlatGateClient16
open PolarClaims5 PolarJoint19 PolarForest32 FlatMaskPrice21 FlatCorePackages21

/-- .                                                     -/
theorem blue {d e f L h D F : ℕ} {ε : ℝ} (he : e < d) (hf : f < d) (hf' : 0 < f)
    (hL : 2 ≤ L) (hε : 0 < ε) (calls : SplitGate d e f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : SplitInput RealCanon d e f L), ∀ Xc ⊆ i.X, ∀ Yc ⊆ i.Y,
      ∀ (σ : Type) [Fintype σ] (g : Scene D F h f Xc Yc σ) (Z : Finset (Space i.A.V × Space i.A.V)),
      Z ⊆ Xc ×ˢ Yc → Z ⊆ (splitFamily RealCanon d e f L).flags i →
      (∀ a : Xc, ∀ j : Yc, (a.val, j.val) ∈ Z → g.x a ∈ flat g.A j.val) →
      (Z.card : ℝ) ≤ C * price (d-e) (d-f) i.R ε := by
  have lower : ∀ t, t < d-f → t ≤ e → e ≤ t+f → SplitClaim RealCanon (d-f) t 0 L ε :=
    fun t ht _ _ ↦ calls.smaller (d-f) t 0 ht (Nat.sub_pos_of_lt hf)
      (Nat.sub_lt (lt_trans hf' hf) hf') L hL ε hε
  have one : ∃ C, 0 < C ∧ FlatSplitPrice21.SelectedStar d e f L ε C :=
    CoreStar31.star_selected (k:=f) hf he hL hε.le lower
  obtain ⟨C,hC,run⟩ := FlatSplitPrice21.split_flat_blue (h:=h) (D:=D) (F:=F) hf hε.le one
  refine ⟨C,hC,?_⟩
  intro i Xc hXc Yc hYc σ _ g Z hsub ho hit
  exact run i.A.V i.A.Q i.hdim i.hpos i.hneg i.R i.R_one i.X i.Y i.hX i.hY
    Xc hXc Yc hYc σ g Z hsub ho hit

/-- .                                                                          
                                                                             -/
theorem red {d e f L h D F : ℕ} {ε : ℝ} (he : e < d) (hf : f < d) (he' : 0 < e)
    (hL : 2 ≤ L) (hε : 0 < ε) (calls : SplitGate d e f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : SplitInput RealCanon d e f L), ∀ Xc ⊆ i.X, ∀ Yc ⊆ i.Y,
      ∀ (σ : Type) [Fintype σ] (g : Scene D F h e Yc Xc σ) (Z : Finset (Space i.A.V × Space i.A.V)),
      Z ⊆ Xc ×ˢ Yc → Z ⊆ (splitFamily RealCanon d e f L).flags i →
      (∀ a : Yc, ∀ j : Xc, (j.val, a.val) ∈ Z → g.x a ∈ flat g.A j.val) →
      (Z.card : ℝ) ≤ C * price (d-e) (d-f) i.R ε := by
  have lower : ∀ t, t < d-e → t ≤ f → f ≤ t+e → SplitClaim RealCanon (d-e) t 0 L ε :=
    fun t ht _ _ ↦ calls.swapped.smaller (d-e) t 0 ht (Nat.sub_pos_of_lt he)
      (Nat.sub_lt (lt_trans he' he) he') L hL ε hε
  have oneSwapped : ∃ C, 0 < C ∧ FlatSplitPrice21.SelectedStar d f e L ε C :=
    CoreStar31.star_selected (k:=e) he hf hL hε.le lower
  obtain ⟨C,hC,run⟩ := FlatSplitPrice21.split_flat_red (h:=h) (D:=D) (F:=F) he hε.le oneSwapped
  refine ⟨C,hC,?_⟩
  intro i Xc hXc Yc hYc σ _ g Z hsub ho hit
  exact run i.A.V i.A.Q i.hdim i.hpos i.hneg i.R i.R_one i.X i.Y i.hX i.hY
    Xc hXc Yc hYc σ g Z hsub ho hit

end Erdos1083.FlatGateClient16
