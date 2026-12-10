import Submission.Proof.NativeArms29
import Submission.Proof.Work.NativeDescent11

/-! .                                                                                 

                                                                                        
                                                                                      
                                                                                        
                                                                                         
                                                                                         
-/

noncomputable section
namespace Erdos1083.NativeGeometry29
open PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32 SceneCover29
open PositiveScreenFold11 NativeOffer29 NativeRaw11 PrimarySite7

/-- .                                                                                      
                                                                                             -/
def Covers (d : ℕ) : Prop := ∀ fmt, ∃ Q : ℕ, ∀ n ≤ 2*d+1, ∀ S : Set (SplitEndpoint32.Pt n),
    RQE.HasFormat (RingHom.id ℝ) S fmt → ∃ I : Type, ∃ R : Cover (RingHom.id ℝ) S I,
      R.Bounded Q ∧ ∀ j ∈ R.slots, SecondaryExit29.Clean (R.U j)

/-- .                                                                                
                                                                                    -/
theorem geometry_of_rules {d e f L : ℕ} {ε : ℝ} (H : SourceMask (splitFamily RealCanon d e f L))
    (hp : 0 < e) (ha : 2 ≤ d-e) (hb : 2 ≤ d-f) (hε : 0 ≤ ε)
    (atlas : Covers d)
    (prim : ∀ Q, ∃ A : ℝ, 0 < A ∧ PrimaryRule Q d e f L ε A)
    (five : f=0 → ∀ Q, ∃ G : ℝ, 0 < G ∧ RankFiveRule1.Rule Q d e ε G)
    (sec : f=0 → ∀ Q, ∃ (out : ℕ) (P : ℝ), 0 ≤ P ∧ SecondaryExit29.Rule d e L Q out ε P) :
    Geometry (Mask d e f L) H ε := by
  intro r fmt
  obtain ⟨Q,cover⟩ := atlas fmt
  obtain ⟨A,hA,pr⟩ := prim (max Q Q)
  have fixed : ∃ (out : ℕ) (G P : ℝ), (f=0 → RankFiveRule1.Rule Q d e ε G) ∧
      (f=0 → SecondaryExit29.Rule d e L Q out ε P) := by
    by_cases heq : f=0
    · obtain ⟨G,_,g⟩ := five heq Q
      obtain ⟨out,P,_,p⟩ := sec heq Q
      exact ⟨out,G,P,fun _ => g,fun _ => p⟩
    · exact ⟨0,0,0,fun h => (heq h).elim,fun h => (heq h).elim⟩
  obtain ⟨out,G,P,five',sec'⟩ := fixed
  refine ⟨key d Q Q, ?_⟩
  intro N
  let fmt' := max (max (max (Q+1) (Q+1)) N) out
  let q := allowance d Q Q L fmt' 0 1 (max A G) (max (max A G) P)
  refine ⟨q, ?_⟩
  rintro i _ E hE ⟨w⟩
  obtain ⟨I,R,hR,_⟩ := cover (width d (e+w.δ)) (Nat.sub_le ..) w.S w.red_fmt
  obtain ⟨J,B,hB,clean⟩ := cover (width d (f+w.θ)) (Nat.sub_le ..) w.V w.blue_fmt
  let C : NativeScreen29.Scene w.T E R B Q Q :=
    ⟨hE,w.ends,w.red_sub,w.blue_sub,w.sites,hR,hB,ha,hb,w.hδ,w.hθ⟩
  apply offers C (Prior (Mask d e f L) H r) q N hε (by omega) le_rfl le_rfl
  intro ij c _
  have ⟨⟨x⟩,⟨y⟩⟩ := NativeArms29.high c H hp hA.le pr five' sec' (le_max_right _ _ : out ≤ fmt')
    (clean _ c.slots.2) w.ranks
  exact ⟨⟨x, y, NativeDescent11.red c w.ranks (le_max_left ..), NativeDescent11.blue c w.ranks (le_max_left ..)⟩⟩

end Erdos1083.NativeGeometry29
end
