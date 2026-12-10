import Submission.Proof.RetuneFinite

/-! Actual R114 provenance adapter. R, ε, r, M are fixed BEFORE k and n.
The density premise concerns an actual incoming funded pack, not all hosts. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace Retune713
open Finset SimpleGraph
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

theorem funded_original_cap {G : SimpleGraph V} {b M : ℝ}
    (F : Balance713.FundedPack G b M) (e : Sym2 V) :
    Balance713.activity F.pack F.mu e ≤ 1 := by
  by_cases he : e ∈ G.edgeFinset
  · exact F.budget e he
  · rw [Balance713.activity,F.pack.edgeLoad_zero_off he,Balance713.fundLoad_zero_off F.mu he]
    norm_num

/-- The supplied input is PRODUCED by BALANCEDENTRYR106. Its original funded
object, fixed iteration r, exact whole-root funds and one activity are retained.
No n-dependent balancing and no claim of existence from arbitrary hosts. -/
theorem exists_input_from_R114
    (R ε : ℝ) (hR : 8 ≤ R) (hε : 0 < ε) (hεsmall : ε ≤ 1/2240)
    (r : ℕ) (hr : 1 ≤ r) (hchoice : 8*R/ε ≤ (2:ℝ)^r)
    (M : ℝ) (hM : (2:ℝ)^(3*r*2^r) ≤ M)
    (k D σ₀ : ℝ) (hk : 0 < k) (_hσ : 0 < σ₀)
    (J : SimpleGraph V) (hn : 0 < Fintype.card V)
    (F : Balance713.FundedPack J (2*(k/Real.sqrt (Fintype.card V))) M)
    (ht : F.Tight) (hS : 0 < F.pack.mass)
    (he : (J.edgeFinset.card:ℝ) ≤ R*F.pack.mass)
    (hf : F160.graph.Free J)
    (hdeg : ∀ x, (J.degree x:ℝ) ≤ D*Real.sqrt (Fintype.card V))
    (hdensity : σ₀*scale (Fintype.card V) ≤ Balance713.lambda^r*F.pack.mass/8) :
    ∃ B : Balance713.FundedPack J ((2*(k/Real.sqrt (Fintype.card V)))/2)
        (2/(ε*Balance713.theta r R)),
      B.Tight ∧ (∀ p u, B.mu (p,u) = B.pack.q p u/2) ∧
      Input J B.pack D σ₀ k (Balance713.activity F.pack F.mu) ∧
      (∀ e, Balance713.activity B.pack B.mu e = 2*B.pack.edgeLoad e) ∧
      Balance713.lambda^r*F.pack.mass/8 ≤ B.pack.mass := by
  have hs : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  obtain ⟨B,hBt,hbal,hact,hdom,hm,hq,hfloor,hbeta,hβ,_⟩ :=
    Balance713.BALANCEDENTRYR106 R ε hR hε r hr hchoice M hM _
      (by positivity) J F ht hS he
  refine ⟨B,hBt,hbal,?_,hact,hm⟩
  have hd (e : Sym2 V) : 2*B.pack.edgeLoad e ≤ Balance713.activity F.pack F.mu e := by
    rw [← hact e]; exact hdom e
  exact {
    free := hf
    degree := hdeg
    density := hdensity.trans hm
    cap := fun q => by
      have h := B.weight_le (by positivity) q
      linarith
    off := B.square_off
    load_cap := fun e => by linarith [hd e,funded_original_cap F e]
    activity := hd
    original_cap := funded_original_cap F
    beta := hβ.trans hεsmall }

end
end Retune713
