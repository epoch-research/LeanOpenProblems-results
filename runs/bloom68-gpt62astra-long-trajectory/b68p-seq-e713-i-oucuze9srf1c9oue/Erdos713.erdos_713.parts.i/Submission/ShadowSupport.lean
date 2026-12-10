import Submission.ShadowSupportEstimates
import Submission.ShadowSupportExcess
import Submission.ShadowMoment

/-! # Uniform support cleaning at a fixed cube-root degree cap

Delete the square-supported edges, on the original vertex type. Choose the
first-mass cutoff before the hexagon tolerance, so that the small support
of the repeated entries controls the mass below the cutoff as well. -/
namespace Shadow713
open Finset SimpleGraph Support
noncomputable section

/-- The marked lift gives cheap square deletion, few hexagon-supported
ordered pairs, and small first excess. All cutoffs precede the host. -/
theorem supportBound_of_marked (h : MarkedLiftBound) : SupportBound := by
  intro D ε hD hε
  obtain ⟨s₀,nT,ht⟩ := Moment.tail3_uniform.{0} D (ε/3) hD.le (by positivity)
  let s := s₀+1
  have hs : (0 : ℝ) < s := by exact_mod_cast Nat.succ_pos s₀
  let η := min ε (ε/(3*s*D))
  have hη : 0 < η := lt_min hε (by positivity)
  have hηε : η ≤ ε := min_le_left ..
  have hexCoeff : (s:ℝ)*η*D ≤ ε/3 := by
    have h' : η ≤ ε/(3*s*D) := min_le_right ..
    linarith only [(le_div_iff₀ (by positivity)).mp h']
  obtain ⟨nH,hH⟩ := hex_small h D η hD hη
  obtain ⟨nC,hC⟩ := squares_small h D ε hD hε
  obtain ⟨nK,hK⟩ := scale_large (3*s*D^2/ε)
  refine ⟨nT+nH+nC+nK,?_⟩; intro n hn V _ G hcard hG hd
  let k := scale n
  have hk : 0 ≤ k := scale_nonneg n
  have hk3 : k^3 = (n:ℝ) := scale_cube n
  have h6 : k^6 = (n:ℝ)^2 := by rw [← hk3]; ring
  have hsize : (Fintype.card V : ℝ) ≤ k^3 := by rw [hk3]; exact_mod_cast hcard
  have lowCoeff : (s:ℝ)*D^2 ≤ ε/3*k := by
    have hb : 3*s*D^2/ε ≤ k := hK n (by omega)
    linarith only [(div_le_iff₀ hε).mp hb]
  let H := trim G
  have hHG : H ≤ G := trim_le
  have hfree := free_sub hG hHG
  have hsq : SquareFree H := trim_squareFree
  have hdeg (v : V) : (deg H v : ℝ) ≤ D*k := (Nat.cast_le.mpr (deg_sub hHG v)).trans (hd v)
  have hhex : ((hexPairs H).card : ℝ) ≤ η*k^5 := hH n (by omega) V H hcard hfree hdeg
  have hcost := hC n (by omega) V G hcard hG hd
  refine ⟨H,hHG,hsq,hhex.trans (mul_le_mul_of_nonneg_right hηε (pow_nonneg hk _)),?_,?_⟩
  · have htail : (tail3 H s : ℝ) ≤ ε/3*k^6 := by
      rw [h6]; exact ht s n (Nat.le_succ _) (by omega) H hfree hcard hdeg
    let d := ⌊D*k⌋₊
    have hdH : ∀ v, deg H v ≤ d := fun v ↦ Nat.le_floor (hdeg v)
    have hd' : (d:ℝ) ≤ D*k := Nat.floor_le (by positivity)
    calc
      (excess3 H : ℝ) ≤ (tail3 H s : ℝ) + s*(Fintype.card V*(d:ℝ)^2 + (hexPairs H).card*(d:ℝ)) := by
        exact_mod_cast excess_le hsq hdH s
      _ ≤ ε/3*k^6 + s*(k^3*(D*k)^2 + (η*k^5)*(D*k)) := by gcongr
      _ = ε/3*k^6 + ((s:ℝ)*D^2)*k^5 + ((s:ℝ)*η*D)*k^6 := by ring
      _ ≤ ε/3*k^6 + (ε/3*k)*k^5 + (ε/3)*k^6 := by gcongr
      _ = ε*(n:ℝ)^2 := by rw [← h6]; ring
  · rw [trim_cost (G := G)]; exact add_le_add le_rfl hcost

end
end Shadow713
