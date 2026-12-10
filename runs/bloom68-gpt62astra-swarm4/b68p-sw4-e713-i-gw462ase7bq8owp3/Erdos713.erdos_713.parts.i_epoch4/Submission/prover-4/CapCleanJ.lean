import Submission.CapClean
import Submission.PortCapBridge

/-!
# Specialization of capped cleanup to the port graph

The abstract preparation hypotheses are theorems here: instantiate the cut
by the actual isolated residual from `PortCapBridge`, and use the rich-wedge
estimate with the current graph's genuine rich witnesses.
-/

noncomputable section
namespace E713.CapCleanJ

open scoped Classical in
private theorem cut_witness {n B d K : ℕ} (H T : SimpleGraph (Fin n)) [dec : DecidableRel T.Adj]
    (S : Finset (Fin n)) (hs : B*S.card < n) (hle : T ≤ H) (hl : CapLock.Locked T K)
    (he : H.edgeFinset.card - T.edgeFinset.card ≤ S.card*d) :
    ∃ (U : Finset (Fin n)) (F : SimpleGraph (Fin n)), B*U.card < n ∧ F ≤ H ∧ CapLock.Locked F K ∧
      H.edgeFinset.card - F.edgeFinset.card ≤ U.card*d := by
  have hi := Subsingleton.elim dec (fun x y => Classical.propDecidable (T.Adj x y))
  subst dec
  exact ⟨S,T,hs,hle,hl,he⟩

/-- No assumptions on the port graph remain. -/
theorem prep : CapClean.PrepHyp J := by
  classical
  constructor
  · intro C B B₀ hc hb hb₀
    obtain ⟨N,hN⟩ := PortCapBridge.small_locked_cut.{0} C B B₀ hc hb hb₀
    refine ⟨N,fun n hn H d K hd hdeg hscale hK hJ => ?_⟩
    obtain ⟨S,hs,hl,he⟩ := hN H d K (by simpa only [Fintype.card_fin] using hn)
      (by simpa only [Fintype.card_fin] using hd) hdeg (by simpa only [Fintype.card_fin] using hscale) hK hJ
    exact cut_witness H (Ports.packageIsolate H S) S (by simpa only [Fintype.card_fin] using hs)
      (Ports.packageIsolate_le H S) hl he
  · intro C B hc hb
    obtain ⟨N,hN⟩ := PortCapBridge.small_rich_mass.{0} C B hc hb
    refine ⟨N,fun n hn H d hd hdeg hJ => ?_⟩
    simpa only [Fintype.card_fin] using hN H d (by simpa only [Fintype.card_fin] using hn)
      (by simpa only [Fintype.card_fin] using hd) hdeg hJ

theorem capped_upper : CapClip.CappedUpper J (Real.sqrt 8) := CapClean.capped_upper prep

theorem capped_cleanup : CapClip.CappedEnergyCleanup J (Real.sqrt 8) := CapClean.capped_cleanup prep

open scoped Classical in
/-- Arbitrary fixed host and threshold caps. -/
theorem capped_near (A κ ε : ℝ) (hA : 0 < A) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ H : SimpleGraph (Fin n), J.Free H →
      (∀ v, (H.degree v : ℝ) ≤ A*Real.sqrt n) → (Real.sqrt 8-δ)*CapClip.rate n ≤ 2*(H.edgeFinset.card : ℝ) →
      ∃ (G : SimpleGraph (Fin n)) (K : ℕ), CapClean.CleanAt H G K A κ ε :=
  CapClean.capped_near prep A κ ε hA hκ hε

open scoped Classical in
/-- The fixed `2√8` cap and cleaned residual, starting from an uncapped host. -/
theorem near_fixed_cap (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ H : SimpleGraph (Fin n), J.Free H →
      (Real.sqrt 8-δ)*CapClip.rate n ≤ 2*(H.edgeFinset.card : ℝ) →
      ∃ (G : SimpleGraph (Fin n)) (K : ℕ), CapClean.CleanAt H G K (2*Real.sqrt 8) κ ε :=
  CapClean.near_fixed_cap prep κ ε hκ hε

theorem uncapped_upper : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    2*(SimpleGraph.extremalNumber n J : ℝ) ≤ (Real.sqrt 8+ε)*CapClip.rate n := CapClean.uncapped_upper prep

end E713.CapCleanJ
