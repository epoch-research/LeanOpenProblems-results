import Submission.ShadowMarkedMass
import Submission.ShadowMarkedRemoval
import Submission.ShadowMoment

/-! # Marked lift on the original finite host

The two tail tolerances are chosen in order. Source words are five-colored
at constant cost, with one prescribed witness for each ordered marked pair.
On a selected pole, compatible Ramsey samples certify Fano deletion distance
unless the red pools already supply fresh representatives. The blue estimate
then uses linear removal for exactly `rows`, not removal for a seven-clique.
-/
namespace Shadow713
open Finset SimpleGraph Marked
noncomputable section

/-- Uniform marked closed-card lift, with the given relation on `w,l`.
The order bound `n` need not be attained. -/
theorem markedLiftBound : MarkedLiftBound := by
  classical
  intro D ε hD hε
  obtain ⟨b,hb⟩ := triple_ramsey
  have hb' : 0 < b := by obtain ⟨i,_,_⟩ := hb (fun _ ↦ false); have h := (i 0).isLt; omega
  let a := sourceCoeff ε
  have ha : 0 < a := by dsimp [a,sourceCoeff]; positivity
  let η₁ := (ε^2/4)/(2*D)
  have hη₁ : 0 < η₁ := by dsimp [η₁]; positivity
  obtain ⟨L₀,n₁,ht₁⟩ := Moment.tail3_uniform.{0} D η₁ hD.le hη₁
  let L := L₀+1
  have hL : 0 < L := Nat.succ_pos _
  let η₂ := (a^3/4)/(switchTail b L D)
  have hst : 0 < switchTail b L D := by unfold switchTail; positivity
  have hη₂ : 0 < η₂ := div_pos (by positivity) hst
  obtain ⟨T,n₂,ht₂⟩ := Moment.tail3_uniform.{0} D η₂ hD.le hη₂
  obtain ⟨K,hK⟩ := removal_threshold b T hb hb' D (D*L) (a^3/2) hD (by positivity) (by positivity)
  let low₁ := (D^3+2*D^2)/(ε^2/4)
  let low₂ := switchLow b L D/(a^3/4)
  obtain ⟨m,hm⟩ := exists_nat_gt (max (max 1 K) (max low₁ low₂))
  refine ⟨max (max n₁ n₂) (m^3),?_⟩
  intro n hn V _ G hnV hG hdeg R _ hrel hR
  let k := (n:ℝ)^(1/3:ℝ)
  have hk₀ : 0 ≤ k := Real.rpow_nonneg (by positivity) _
  have hk3 : k^3 = (n:ℝ) := by rw [← Real.rpow_natCast k 3]; dsimp [k]; rw [← Real.rpow_mul (by positivity)]; norm_num
  have hmk : (m:ℝ) ≤ k := le_of_pow_le_pow_left₀ (n := 3) (by decide) hk₀ (by rw [hk3]; exact_mod_cast (le_max_right (max n₁ n₂) (m^3)).trans hn)
  have hk := hm.le.trans hmk
  have hk1 : 1 ≤ k := (le_max_left ..).trans ((le_max_left ..).trans hk)
  have hKk : K ≤ k := (le_max_right ..).trans ((le_max_left ..).trans hk)
  have hk' : 0 < k := zero_lt_one.trans_le hk1
  have hl₁ : low₁ ≤ k := (le_max_left ..).trans ((le_max_right ..).trans hk)
  have hl₂ : low₂ ≤ k := (le_max_right ..).trans ((le_max_right ..).trans hk)
  let d := ⌊D*k⌋₊
  have hd : ∀ v, deg G v ≤ d := fun v ↦ Nat.le_floor (hdeg v)
  have hd' : (d:ℝ) ≤ D*k := Nat.floor_le (by positivity)
  have hsize : (Fintype.card V : ℝ) ≤ k^3 := by rw [hk3]; exact_mod_cast hnV
  have hn1 := (le_max_left n₁ n₂).trans ((le_max_left ..).trans hn)
  have hn2 := (le_max_right n₁ n₂).trans ((le_max_left ..).trans hn)
  have h6 : (n:ℝ)^2 = k^6 := by rw [← hk3]; ring
  have htL := ht₁ L n (Nat.le_succ _) hn1 G hG hnV hdeg
  have htT := ht₂ T n le_rfl hn2 G hG hnV hdeg
  rw [h6] at htL htT
  change ε*k^5 ≤ (R.card:ℝ) at hR
  have hpos : 0 < (R.card:ℝ) := lt_of_lt_of_le (by positivity) hR
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < R.card by exact_mod_cast hpos)
  let : Nonempty V := ⟨v.1⟩
  let mid (x y : V) := if h : (x,y) ∈ R then (hrel x y h).2.choose else x
  let p : Prescription G R := ⟨mid,fun x y h ↦ (hrel x y h).1,fun x y h ↦ by
    simpa only [mid,dif_pos h] using (hrel x y h).2.choose_spec⟩
  obtain ⟨c,hc⟩ := source_mass p hk1 hD hε hη₁.le hsize hd hd' hR htL
    (by dsimp [η₁]; field_simp; linarith) (by rw [mul_comm (ε^2/4)]; exact (div_le_iff₀ (by positivity)).mp hl₁)
  obtain ⟨o,ho⟩ := select_pole (b := b) p hk' hD ha hη₂.le hsize hd hd' hc htT
    (by dsimp only [η₂]; rw [mul_comm (switchTail b L D),div_mul_cancel₀ _ hst.ne']) (by rw [mul_comm (a^3/4)]; exact (div_le_iff₀ (by positivity)).mp hl₂)
  let A := atPole p L c o
  refine hK k hKk d (d*L) hd' ?_ V (nodes p c o) A hd ?_ ?_ ho
  · push_cast; rw [mul_right_comm D]; gcongr
  · intro z; exact (atPole_card ..).le.trans (block_cap p hd)
  · calc _ ≤ (d:ℝ)^2 := by exact_mod_cast nodes_cap p hd c o
         _ ≤ _ := by gcongr

end
end Shadow713
