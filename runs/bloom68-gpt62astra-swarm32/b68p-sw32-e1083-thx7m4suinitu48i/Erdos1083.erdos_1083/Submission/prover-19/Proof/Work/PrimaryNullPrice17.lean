import Submission.Proof.Work.PrimaryNullChart17
import Submission.Proof.QuadCore21Client
import Submission.Proof.Work.CoreResidualBill16

/-! .                                                                         

                                                                                
                                                                                
                                                                               
                                                                              
                                                                              
-/

namespace Erdos1083.PrimaryNullPrice17
noncomputable section
open Module MvPolynomial PolarClaims5 PolarJoint19 PolarForest32 SplitRoot32 SplitEndpoint32
open ConedPatch17 PrimaryNullChart17 QuadCore21Client
open scoped Classical
variable {d e f L : ℕ} {ε : ℝ}

/-- .                                                                               
                                                                               
                                                                          -/
theorem inputs_price (D : ℕ) (he : 2 ≤ d-e) (hf : 2 ≤ d-f) (hf' : 0 < f)
    (hL : 2 ≤ L) (hε : 0 < ε) (calls : SplitGate d e f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : SplitInput RealCanon d e f L) (X Y : Finset (Space i.A.V))
      (T : Charts i X Y 0 0) (E : Finset (Space i.A.V × Space i.A.V)),
      E ⊆ (splitFamily RealCanon d e f L).flags i → ∀ s : Set (Aff d e), Inputs T E s D →
      (E.card:ℝ) ≤ C * price (d-e) (d-f) i.R ε := by
  obtain ⟨C,hC,run⟩ := CoreResidualBill16.pay_selected (by omega : e < d) (by omega : f < d) hf' hL hε calls
  let h := hdim d e f
  let Dg := blockJetDegree (width d e) h D
  let F := blockProjDegree (width d e) h D
  let N := TopQuad17.bound (Fintype.card (Option (Fin (width d e)))) F
  let t := 2*max Dg 1
  have ht : 0 < t+5*L := by dsimp only [t]; omega
  refine ⟨(N:ℝ)*C+((t+5*L:ℕ):ℝ),by positivity,?_⟩
  intro i X Y T E helig s J
  obtain ⟨Ks,hN,hK,hrow⟩ := split_selected (AmbientForm i.A) J.symm J.nondeg (chartMap T) J.inj J.patch.eqs
    J.patch.degree J.patch.projection i.hdim J.hm J.hmp J.hH J.codim (rows E) (cols E) J.hu
    J.reg J.test J.full E J.trueFlag (fun u ↦ mark T u.val) J.hx J.hq J.ht
  exact run i (rows E) (cols E) J.red J.blueNull E helig J.ends Ks N t hN hK hrow

/-- .                                                                             
                                                                                 
                                                                       -/
theorem high_columns {K : Type*} [CommRing K] (D : ℕ) (he : 2 ≤ d-e) (hf : 2 ≤ d-f)
    (hf' : 0 < f) (hL : 2 ≤ L) (hε : 0 < ε) (calls : SplitGate d e f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : SplitInput RealCanon d e f L) (X Y : Finset (Space i.A.V))
      (T : Charts i X Y 0 0) (E : Finset (Space i.A.V × Space i.A.V)) (s : Set (Aff d e))
      (b : Strat.Block (Fin (width d e)) K) (ν : K →+* ℝ),
      b.guardedComplexity ≤ D → s ⊆ (b.mapCoeff ν).regLocus → width d e-b.k ≤ hdim d e f →
      E ⊆ (splitFamily RealCanon d e f L).flags i → E ⊆ X ×ˢ Y → s ⊆ T.redRoot →
      (∀ u ∈ rows E, T.rx u ∈ s) →
      (∀ U ∈ cols E, Strat.Block.ProjGE (s ∩ {z | eval z (T.redEq U)=0}) (hdim d e f-1)) →
      (E.card:ℝ) ≤ C * price (d-e) (d-f) i.R ε := by
  obtain ⟨C,hC,run⟩ := inputs_price D he hf hf' hL hε calls
  refine ⟨C,hC,?_⟩
  intro i X Y T E s b ν hb hs hh mask ends root point hi
  obtain ⟨J⟩ := regular T E s D b ν hb hs hh he hf mask ends root point hi
  exact run i X Y T E mask s J

/-- .                                                                            
                                                                              
                                                       -/
theorem high_rows {K : Type*} [CommRing K] (D : ℕ) (he : 2 ≤ d-e) (hf : 2 ≤ d-f)
    (he' : 0 < e) (hL : 2 ≤ L) (hε : 0 < ε) (calls : SplitGate d e f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : SplitInput RealCanon d e f L) (X Y : Finset (Space i.A.V))
      (T : Charts i X Y 0 0) (E : Finset (Space i.A.V × Space i.A.V)) (s : Set (Aff d f))
      (b : Strat.Block (Fin (width d f)) K) (ν : K →+* ℝ),
      b.guardedComplexity ≤ D → s ⊆ (b.mapCoeff ν).regLocus → width d f-b.k ≤ hdim d e f →
      E ⊆ (splitFamily RealCanon d e f L).flags i → E ⊆ X ×ˢ Y → s ⊆ T.blueRoot →
      (∀ v ∈ cols E, T.by' v ∈ s) →
      (∀ U ∈ rows E, Strat.Block.ProjGE (s ∩ {z | eval z (T.blueEq U)=0}) (hdim d e f-1)) →
      (E.card:ℝ) ≤ C * price (d-e) (d-f) i.R ε := by
  obtain ⟨C,hC,run⟩ := inputs_price D hf he he' hL hε calls.swapped
  refine ⟨C,hC,?_⟩
  intro i X Y T E s b ν hb hs hh mask ends root point hi
  obtain ⟨J⟩ := regular_blue T E D s b ν hb hs hh he hf mask ends root point hi
  have hh := run (transposeInput i) Y X (transposeChart T) (PrimaryNullChart17.flip E) (mask_flip mask) s J
  simpa only [flip_card, transposeInput, price, Nat.add_comm (d-f) (d-e)] using hh

end
end Erdos1083.PrimaryNullPrice17
