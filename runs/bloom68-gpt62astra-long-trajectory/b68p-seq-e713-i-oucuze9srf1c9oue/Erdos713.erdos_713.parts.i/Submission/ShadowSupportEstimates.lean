import Submission.ShadowSupportCuts
import Submission.ShadowSupportWedges
import Submission.ShadowSupportScale

/-! Apply the marked closed-lift bound in the retained graph, where all
of its (possibly unprescribed) joins use only active labels. -/
namespace Shadow713.Support
open Finset SimpleGraph Moment
noncomputable section

private theorem cap_sub {V : Type*} [Fintype V] {H G : SimpleGraph V} (h : H ≤ G) {L : ℝ}
    (hd : ∀ v, (deg G v : ℝ) ≤ L) (v : V) : (deg H v : ℝ) ≤ L :=
  (Nat.cast_le.mpr (deg_sub h v)).trans (hd v)

/-- Hexagon support counts distinct ordered pairs, already in the original graph. -/
theorem hex_small (h : MarkedLiftBound) (D η : ℝ) (hD : 0 < D) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V ≤ n → J.Free G → (∀ v, (deg G v : ℝ) ≤ D*scale n) →
    ((hexPairs G).card : ℝ) ≤ η*(scale n)^5 := by
  obtain ⟨n₀,hl⟩ := h D (η/729) hD (by positivity)
  refine ⟨n₀,?_⟩; intro n hn V _ G hcard hG hd
  by_contra! hbig
  obtain ⟨c,hc⟩ := hex_sample G
  have hm : η/729*(scale n)^5 ≤ (hexRel G c).card := by linarith only [hc,hbig]
  obtain ⟨f,hf⟩ := hl n hn V (cross G c) hcard (free_sub hG cross_le) (cap_sub cross_le hd) (hexRel G c)
    (fun _ _ ↦ hexRel_symm) (fun _ _ ↦ hexRel_valid) hm
  exact hG (hex_restore f hf)

/-- Square-supported ordered edges are negligible in the degree-sum scale. -/
theorem squares_small (h : MarkedLiftBound) (D η : ℝ) (hD : 0 < D) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V ≤ n → J.Free G → (∀ v, (deg G v : ℝ) ≤ D*scale n) →
    ((sqDarts G).card : ℝ) ≤ η*(scale n)^4 := by
  let a := η/81
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨n₁,hl⟩ := h D (a^2/256) hD (by positivity)
  obtain ⟨n₂,h₂⟩ := scale_large (max 1 (2*starCut (1/2)/a))
  refine ⟨n₁+n₂,?_⟩; intro n hn V _ G hcard hG hd
  have hk := h₂ n (by omega)
  have hkpos : 0 < scale n := zero_lt_one.trans_le ((le_max_left ..).trans hk)
  have hcut : starCut (1/2) ≤ a*scale n/2 := by
    linarith only [(div_le_iff₀ ha).mp ((le_max_right ..).trans hk)]
  by_contra! hbig
  obtain ⟨c,hc⟩ := sq_sample G
  have hdarts : a*(scale n)^4 ≤ (darts (sqKeep G c)).card := by dsimp only [a]; linarith only [hc,hbig]
  have hK := free_sub hG (sqKeep_le (c := c))
  have hm := lightRel_lower hK ha hkpos (by rw [scale_cube]; exact_mod_cast hcard) hcut hdarts
  obtain ⟨f,_⟩ := hl n (by omega) V (sqKeep G c) hcard hK (cap_sub sqKeep_le hd) (lightRel (sqKeep G c))
    (fun _ _ ↦ lightRel_symm) (fun _ _ ↦ lightRel_valid) hm
  exact hG (sq_restore f)

end
end Shadow713.Support
