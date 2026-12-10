import Submission.RayTwin773

/-! # Finishing actual plus-host packets at the original Fourier resolution -/
namespace Erdos773.RayPacket
open RayHost RowRays Finset

/-- Finite output of the dense-return and coprime reduction argument. No graph
information is buried in the definition: `z` is the SAME node for both packets. -/
def PairCRTAt (M N K : ℕ) : Prop :=
  ∀ (d e : ℕ) (v v' : Phase) (A : Finset ℤ) (z : ℤ → Phase),
    0 < d → 0 < e → d.gcd e ≤ K →
    M^2 ≤ K*d → M^2 ≤ K*e → d ≤ K*M^2 → e ≤ K*M^2 →
    (∀ h ∈ A, |h| ≤ 4*(N:ℤ)) → N ≤ K*A.card →
    (∀ h ∈ A, ‖d • z h - h • v‖ ≤ (K:ℝ)*(M:ℝ)^2/N) →
    (∀ h ∈ A, ‖e • z h - h • v'‖ ≤ (K:ℝ)*(M:ℝ)^2/N) →
    ∃ α b : ℝ, ∃ T ⊆ A, N ≤ (16*K^3)*T.card ∧
      ∀ h ∈ T, ‖z h - h • (α:Phase) - (b:Phase)‖ ≤ (K:ℝ)^2/N

/-- Costs of branch freezing, sumset transfer, and vertical subdivision, in turn. -/
def thinCost (K D : ℕ) : ℕ := ((16*K^3)*D^3)*(2*K^2+1)

/-- Extract and transfer an ordinary tube at exactly `1/N`. Both the transfer
and refinement estimates count distinct lags, not points with multiplicity. -/
theorem thin_of_twin {Y : Host} {M N K D : ℕ} (hn : 0 < N) (ny : Y.Nonempty)
    (sy : SmallHost Y D) (tw : Twin Y M N K) (separate : PairCRTAt M N K) :
    Thin Y N (thinCost K D) := by
  classical
  rcases tw with ⟨d,e,v,w,A,hd,he,hg,ld,le,ud,ue,ha,hits⟩
  choose! z hz h₁ h₂ using fun h (hh : h ∈ A) => (hits h hh).2
  obtain ⟨α,b,T,hT,hc,hv⟩ := separate d e v w A z hd he hg ld le ud ue
    (fun h hh => (hits h hh).1) ha h₁ h₂
  let r := (K:ℝ)^2/N
  have sub : T ⊆ tubeLags (W Y 1) (α:Phase) (b:Phase) r := by
    intro h hh
    exact mem_tubeLags.mpr ⟨z h,hz h (hT hh),by simpa [sub_add_eq_sub_sub] using hv h hh⟩
  obtain ⟨b',hi⟩ := transfer_tube_W ny sy.doubling 1 (α:Phase) (b:Phase) r
  have rwid : r ≤ ((K^2:ℕ):ℝ)*(1/(N:ℝ)) := by dsimp [r]; push_cast; ring_nf; rfl
  have hδ : (0:ℝ) < 1/(N:ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr hn)
  obtain ⟨c,ht⟩ := thin_tube Y α (phaseLift b') (K^2) hδ rwid
  rw [coe_phaseLift] at ht
  refine ⟨α,c, hc.trans ?_⟩
  have hh := Nat.mul_le_mul_left (16*K^3) ((card_le_card sub).trans (hi.trans (Nat.mul_le_mul_left _ ht)))
  simpa only [thinCost, mul_assoc] using hh

/-- The true count permits increasing its bookkeeping budget. -/
theorem Thin.mono {Y : Host} {N K B : ℕ} (h : Thin Y N K) (hK : K ≤ B) : Thin Y N B := by
  obtain ⟨v,b,hv⟩ := h
  exact ⟨v,b,hv.trans (Nat.mul_le_mul_right _ hK)⟩

end Erdos773.RayPacket
