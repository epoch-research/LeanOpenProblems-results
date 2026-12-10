import Submission.Proof.Work.PrimaryFlat7
import Submission.Proof.BlockJet17
import Submission.Proof.Work.FlatGateClient16

/-! # Original ordinary split bill for same-patch primary high flat tests -/
noncomputable section
namespace Erdos1083.PrimaryFlatPrice7
open PrimaryFlat7 PolarClaims5 PolarForest32 PolarJoint19 SplitRoot32 SplitEndpoint32 ConedPatch17 Finset MvPolynomial
open scoped Classical
variable {K : Type*} [CommRing K] {d e f L : ℕ} {ε : ℝ}

/-- All three regular-block outputs (tangent, projection certificate, full flat)
are in the very same graded chart and use the same real patch at every call. -/
theorem patch {n h D : ℕ} {s : Set (Pt n)} (b : Strat.Block (Fin n) K) (ν : K →+* ℝ)
    (hb : b.guardedComplexity ≤ D) (hs : s ⊆ (b.mapCoeff ν).regLocus) (hh : n-b.k ≤ h) :
    Nonempty (Patch n h (blockJetDegree n h D) (blockProjDegree n h D) s Strat.Block.ProjGE) := by
  obtain ⟨P,deg,cert,tan,full,_⟩ := regular_inputs b ν hb (s:=s) hs hh
  exact ⟨⟨P,deg,cert,tan,full⟩⟩

private theorem images {i : SplitInput RealCanon d e f L} {Z : Finset (Space i.A.V × Space i.A.V)}
    (eligible : Z ⊆ (splitFamily RealCanon d e f L).flags i) :
    Z.image Prod.fst ⊆ i.X ∧ Z.image Prod.snd ⊆ i.Y ∧ Z ⊆ Z.image Prod.fst ×ˢ Z.image Prod.snd := by
  refine ⟨?_, ?_, fun _ hz ↦ mem_product.mpr ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩⟩
  · rintro _ ha; obtain ⟨z,hz,rfl⟩ := mem_image.mp ha; exact (mem_flags.mp (eligible hz)).1
  · rintro _ ha; obtain ⟨z,hz,rfl⟩ := mem_image.mp ha; exact (mem_flags.mp (eligible hz)).2.1

/-- Nonnull red markers and null blue testers, with all used blue labels saturated
on the same regular region. No testing or smoothness required on unused labels. -/
theorem high_columns (D : ℕ) (he : 2 ≤ d-e) (hf : 2 ≤ d-f) (hp : 0 < f)
    (hL : 2 ≤ L) (hε : 0 < ε) (calls : SplitGate d e f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : SplitInput RealCanon d e f L) (X Y : Finset (Space i.A.V))
      (T : Charts i X Y 1 0) (Z : Finset (Space i.A.V × Space i.A.V)) (s : Set (Pt (σn d e)))
      (b : Strat.Block (Fin (σn d e)) K) (ν : K →+* ℝ), b.guardedComplexity ≤ D →
      s ⊆ (b.mapCoeff ν).regLocus → σn d e - b.k ≤ total d e f →
      Z ⊆ (splitFamily RealCanon d e f L).flags i → Z ⊆ X ×ˢ Y →
      (∀ u ∈ Z.image Prod.fst, T.rx u ∈ s) →
      (∀ U ∈ Z.image Prod.snd, Strat.Block.ProjGE (s ∩ {z | eval z (T.redEq U)=0}) (total d e f - 1)) →
      (Z.card : ℝ) ≤ C * price (d-e) (d-f) i.R ε := by
  obtain ⟨C,hC,pay⟩ := FlatGateClient16.blue (h:=total d e f)
    (D:=blockJetDegree (σn d e) (total d e f) D) (F:=blockProjDegree (σn d e) (total d e f) D)
    (by omega : e<d) (by omega : f<d) hp hL hε calls
  refine ⟨C,hC,?_⟩
  intro i X Y T Z s b ν hb hs hdim eligible ends marks high
  obtain ⟨p⟩ := patch b ν hb hs hdim
  obtain ⟨g,hit⟩ := blue_scene Z T (by omega) (by omega) (by dsimp [total]; omega) p eligible ends
    (fun _ hz ↦ marks _ (mem_image_of_mem _ hz)) (fun _ hz ↦ high _ (mem_image_of_mem _ hz))
  obtain ⟨hx,hy,he⟩ := images eligible
  exact pay i _ hx _ hy _ g Z he eligible hit

/-- Opposite orientation, still priced as the original red-first ordinary mask. -/
theorem high_rows (D : ℕ) (he : 2 ≤ d-e) (hf : 2 ≤ d-f) (hp : 0 < e)
    (hL : 2 ≤ L) (hε : 0 < ε) (calls : SplitGate d e f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : SplitInput RealCanon d e f L) (X Y : Finset (Space i.A.V))
      (T : Charts i X Y 0 1) (Z : Finset (Space i.A.V × Space i.A.V)) (s : Set (Pt (σn d f)))
      (b : Strat.Block (Fin (σn d f)) K) (ν : K →+* ℝ), b.guardedComplexity ≤ D →
      s ⊆ (b.mapCoeff ν).regLocus → σn d f - b.k ≤ total d e f →
      Z ⊆ (splitFamily RealCanon d e f L).flags i → Z ⊆ X ×ˢ Y →
      (∀ v ∈ Z.image Prod.snd, T.by' v ∈ s) →
      (∀ U ∈ Z.image Prod.fst, Strat.Block.ProjGE (s ∩ {z | eval z (T.blueEq U)=0}) (total d e f - 1)) →
      (Z.card : ℝ) ≤ C * price (d-e) (d-f) i.R ε := by
  obtain ⟨C,hC,pay⟩ := FlatGateClient16.red (h:=total d e f)
    (D:=blockJetDegree (σn d f) (total d e f) D) (F:=blockProjDegree (σn d f) (total d e f) D)
    (by omega : e<d) (by omega : f<d) hp hL hε calls
  refine ⟨C,hC,?_⟩
  intro i X Y T Z s b ν hb hs hdim eligible ends marks high
  obtain ⟨p⟩ := patch b ν hb hs hdim
  obtain ⟨g,hit⟩ := red_scene Z T (by omega) (by omega) (by dsimp [total]; omega) p eligible ends
    (fun _ hz ↦ marks _ (mem_image_of_mem _ hz)) (fun _ hz ↦ high _ (mem_image_of_mem _ hz))
  obtain ⟨hx,hy,he⟩ := images eligible
  exact pay i _ hx _ hy _ g Z he eligible hit
end Erdos1083.PrimaryFlatPrice7
