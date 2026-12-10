import Submission.E713.SavingForce
import Submission.E713.SavingPeak

/-! # Polynomial saving in the high-codegree first moment

This is §§3–4 of the mixed-pair-links argument, for the ordinary host sequence
and the ordered-pair convention of `E713.tail`. The degree and hereditary edge
bounds are hypotheses; no trimming or preliminary extremal estimate is needed.
-/
namespace E713
open Finset Filter SimpleGraph MixedLink MildProof SavingProof
open scoped Classical
noncomputable section

/-- At every fixed positive codegree exponent the first moment saves a power. -/
theorem saved {G : Hosts} (hb : Bdd32) (hf : Avoids G) (hd : FineDeg G) : Saved G := by
  by_contra h
  obtain ⟨a,ha,hatt,caps⟩ := peak h
  obtain ⟨C,hC⟩ := hereditary hb
  let v := a/400000
  have hv : 0 < v := by dsimp [v]; positivity
  obtain ⟨g₂,hg₂,cap₂⟩ := caps (v/2) (by positivity)
  let u := min (v/2) (g₂/1000)
  have hu : 0 < u := lt_min (by positivity) (by positivity)
  have uv : u ≤ v/2 := min_le_left ..
  have ug : u ≤ g₂/1000 := min_le_right ..
  obtain ⟨g₁,hg₁,cap₁⟩ := caps (u/2) (by positivity)
  let e := min (u/2) (g₁/64)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have eu : e ≤ u/2 := min_le_left ..
  have eg : e ≤ g₁/64 := min_le_right ..
  have csmall : ∀ᶠ n : ℕ in atTop, (C : ℝ) ≤ (n : ℝ)^e :=
    ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  apply hatt e he
  filter_upwards [cap₁,cap₂,eventually_scale he,hd e he,csmall] with n c₁ c₂ sc degs hconst
  rintro ⟨s,t,k,hst,hk,hkn,hka,hm⟩
  let R := cutRel (G n) t s
  have flip : tr R = cutRel (G n) s t := by funext p x; exact propext ((G n).adj_comm _ _)
  have fr : freeRel R := free_cut (hf n) hst.symm ∅ ∅ ⊥
  have ft : freeRel (tr R) := by rw [flip]; exact free_cut (hf n) hst ∅ ∅ ⊥
  have hx : Fintype.card t ≤ n := by simpa using card_le_univ t
  have hy : Fintype.card s ≤ n := by simpa using card_le_univ s
  let D := ⌊(n : ℝ)^(1/2+e)⌋₊
  have degBound (x : Fin n) : (G n).degree x ≤ D := Nat.le_floor (degs x)
  have dx (x : t) : deg R x ≤ D := (deg_cut_le (G n) t s x).trans (degBound _)
  have dy (y : s) : deg (tr R) y ≤ D := (deg_cut_tr_le (G n) t s y).trans (degBound _)
  have h1 : (1:ℝ) < n := by exact_mod_cast sc.hn
  have hld : lg n D ≤ 1/2+e := by
    rcases Nat.eq_zero_or_pos D with h0 | hp
    · rw [h0,lg_zero]; linarith
    · exact (Real.logb_le_iff_le_rpow h1 (Nat.cast_pos.mpr hp)).mpr (Nat.floor_le (by positivity))
  have hlc : lg n C ≤ e := by
    rcases Nat.eq_zero_or_pos C with rfl | hp
    · simpa using he.le
    · exact (Real.logb_le_iff_le_rpow h1 (Nat.cast_pos.mpr hp)).mpr hconst
  apply no_capped_layer R fr ft sc hx hy dx dy hld hlc (hC (hf n) t s) (by linarith : e ≤ u) (by linarith : u ≤ v)
  · have hv' : 400000*v = a := by dsimp [v]; ring
    linarith only [hka,eu,uv,hv,hv']
  · rw [flip]; exact hm
  · intro K hK hKn hmass
    have hcut := c₁ t s hst.symm K hK hKn (by change 2-g₁ ≤ lg n (mass R K); linarith only [hmass,eg,hg₁])
    linarith only [hcut,hka,eu]
  · intro K hK hKn hmass; rw [flip] at hmass
    have hcut := c₂ s t hst K hK hKn (by linarith only [hmass,ug,hg₂])
    linarith only [hcut,hka,eu,uv,hv]
  · exact hkn

end
end E713
