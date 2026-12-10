import Submission.Proof66.Work66.RatePoint
import Submission.Proof66.Work66.ShellWeight
import Submission.Proof66.Work66.CellBounds
import Submission.Proof66.Work66.FarEnvelope

/-! The (independent of state) conditional column mean for any candidate family. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Layout.Cells
open Finset Real

/-- The outcome of one cell on the right can affect very little expected left
mass. The powers of the active width are uniform in the earlier stage. -/
theorem colMass_bound {L : Layout} {i j n g : ℕ} {T : Finset (ℕ×ℕ)} (v : L.State j)
    (hT : T ⊆ L.truePairs i j n) (ij : i ≤ j) (hh : L.bot i ≤ L.bot j)
    (hi : L.J i ∣ L.D j) (hj : L.J j ∣ L.D j) (hcap : upperRootBound L i j) (hself : upperRootBound L j j) :
    ∑q∈rightSlice L j T g v, L.cellMass Erdos66Profile.w i (L.cell i q.1) ≤
      ((Nat.log 2 n:ℝ)+1)*2*(16:ℝ)^(L.active j).card*Real.sqrt (6*(3+Real.log n))/Real.sqrt (L.D i) := by
  classical
  rw [sum_rightSlice hT (fun a => L.cellMass Erdos66Profile.w i (L.cell i a))]
  let A := earlySites L T g v
  have hA (a) (ha : a∈A) : 0<a ∧ a≤n ∧ L.M i≤a := by
    obtain ⟨hp,_,_⟩ := (mem_earlySites hT).mp ha
    obtain ⟨eq,hs,_⟩ := L.mem_truePairs.mp (hT hp)
    have hm : L.M i≤a := (L.M_strictMono.monotone (Nat.le_add_right i 4)).trans hs.1
    exact ⟨(L.M_pos i).trans_le hm, by omega, hm⟩
  have hsub : Far.Common L i j ⊆ L.active j := by
    intro s hs
    have hs' : L.bot j ≤ s ∧ s < max (L.bot j) i := mem_Ico.mp hs
    exact mem_Ico.mpr ⟨hs'.1, lt_of_lt_of_le hs'.2 (max_le (L.bot_le _) ij)⟩
  have hpow : (8:ℝ)^(Far.Common L i j).card*(2:ℝ)^(L.active j).card ≤ (16:ℝ)^(L.active j).card := by
    calc _ ≤ (8:ℝ)^(L.active j).card * (2:ℝ)^(L.active j).card := by
           exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_card hsub)) (by positivity)
         _ = _ := by rw [←mul_pow]; norm_num
  have hV : 0≤2*(3+Real.log n) := by linarith [Real.log_natCast_nonneg n]
  have h := E66.Far.weighted_sum A (L.M i) (L.P i) (L.D i) n (2*16^(L.active j).card) (2*(3+Real.log n))
    (fun a => L.cellMass Erdos66Profile.w i (L.cell i a)) (L.M_pos _) (L.M_pos _) (by positivity) hV
    hA (L.P_le_sqrt_ratio i) ?_ ?_
  · simpa only [show (3:ℝ)*(2*(3+Real.log n))=6*(3+Real.log n) by ring, mul_assoc] using h
  · intro k
    let F := A.filter (fun a => 2^k ≤ a ∧ a < 2^(k+1))
    have e := earlySites_shell_le L (g:=g) v hT ij hh hi hj hcap hself F (filter_subset ..)
      (X:=2^k) (fun a ha => ⟨(mem_filter.mp ha).2.1, by simpa [pow_succ', Nat.mul_comm (2^k)] using (mem_filter.mp ha).2.2.le⟩)
    push_cast at e
    apply e.trans
    exact mul_le_mul_of_nonneg_right (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpow (zero_le_two : 0 ≤ (2:ℝ))) (Real.sqrt_nonneg _)
  · intro k a ha hl _
    have e := cellMass_dyadic (L:=L) (i:=i) (X:=2^k) (by positivity) hl (hA a ha).2.1 (hA a ha).2.2
    simpa using e

open Filter

/-- Stage envelope for the fixed-later first moment, uniform over both good
and unrestricted families (including the intermediate range). The enlarged
archive window includes the near window. -/
theorem eventually_colMass_le_exp (L : Layout) (hbot : Monotone L.bot)
    (hdiv : ∀ᶠ j in atTop, ∀i≤j+20, L.J i ∣ L.D j)
    (hcap : ∀ᶠ j in atTop, ∀i∈L.farIdx j, upperRootBound L i j)
    (hwidth : ∀ᶠ j in atTop, (16:ℝ)^(L.active j).card ≤ L.t j)
    (htarget : ∀ᶠ j in atTop, ∀n∈L.targets j, Real.log n ≤ 2*L.t j)
    (harch : ∀ᶠ j in atTop, ∀i∈L.farIdx j, (L.t j)^(0.8:ℝ) ≤ Real.log (L.D i)) :
    ∀ᶠ j in atTop, ∀i∈L.farIdx j, ∀n∈L.targets j, ∀ T ⊆ L.truePairs i j n, ∀g v,
      ∑ q∈rightSlice L j T g v, L.cellMass Erdos66Profile.w i (L.cell i q.1) ≤ Real.exp (-(L.t j)^(0.6:ℝ)) := by
  filter_upwards [hdiv,hcap,hwidth,htarget,harch,L.tendsto_t.eventually eventually_far_column_envelope]
    with j hd hc hw ht ha h i hi n hn T hT g v
  have hij : i≤j := by have _ : i<j+1 := (mem_Ico.mp hi).2; omega
  have hj : j∈L.farIdx j := mem_Ico.mpr ⟨(Nat.sub_le _ _).trans (L.bot_le _),Nat.lt_succ_self _⟩
  refine (colMass_bound v hT hij (hbot hij) (hd _ (by omega)) (hd _ (by omega)) (hc _ hi) (hc _ hj)).trans ?_
  simpa only [Nat.cast_add,Nat.cast_one] using h n (L.D i) (L.active j).card hw (ht _ hn) (ha _ hi)

end E66.Layout.Cells
