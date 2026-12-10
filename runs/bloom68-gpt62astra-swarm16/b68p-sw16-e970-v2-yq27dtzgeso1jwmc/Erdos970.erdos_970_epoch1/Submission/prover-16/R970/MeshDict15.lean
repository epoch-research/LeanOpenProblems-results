import Submission.R970.Pair14

/-! One global dictionary over the physical positive last-cell indices. -/

namespace Erdos970.MeshDict15
open Filter Real

private theorem cell_grows (e A : ℝ) (hA : 0 < A) :
    ∀ᶠ L : ℝ in atTop, A * L^e ≤ exp ((2/5) * L^(3/100 : ℝ)) := by
  have hlim : Tendsto (fun L : ℝ => L^(3/100 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h := hlim.eventually <| (isLittleO_rpow_exp_pos_mul_atTop (e/(3/100))
    (by norm_num : (0:ℝ) < 2/5)).bound (inv_pos.mpr hA)
  filter_upwards [h, eventually_gt_atTop (0:ℝ)] with L hl hL
  change ‖(L^(3/100 : ℝ))^(e/(3/100))‖ ≤ A⁻¹ * ‖exp ((2/5)*L^(3/100 : ℝ))‖ at hl
  rw [← rpow_mul hL.le, show (3/100 : ℝ)*(e/(3/100)) = e by ring,
    norm_of_nonneg (rpow_nonneg hL.le _), norm_of_nonneg (exp_pos _).le] at hl
  calc
    _ ≤ A * (A⁻¹ * exp ((2/5) * L^(3/100 : ℝ))) := mul_le_mul_of_nonneg_left hl hA.le
    _ = _ := by field_simp

private theorem factor_eq (C L : ℝ) (hL : 0 < L) :
    2 / ((L^(-C))^2/8)^2 = 128 * L^(4*C) := by
  have hn : L^(4*C) = (L^C)^4 := by rw [← rpow_mul_natCast hL.le C 4]; norm_num; ring
  rw [rpow_neg hL.le, hn]
  have hp : L^C ≠ 0 := (rpow_pos_of_pos hL _).ne'
  field_simp
  ring

/-- The threshold precedes the prime-cell family and labels. Empty cells never
make the fractional fit requirement vacuous. No sign restriction on Cg,C. -/
theorem eventually_dict (Cg C : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ (cell : ℕ → Finset ℕ) (phase : ℕ → ℤ),
    (∀ j p, p ∈ cell j → p.Prime) → ∃ D : Finset ℚ,
      (D.card : ℝ) ≤ (log H)^(Cg+4*C+6) ∧
      (∀ b ∈ D, (b.num.natAbs : ℝ) ≤ H^3 ∧ (b.den : ℝ) ≤ H^3) ∧
      ∀ {j : ℕ} {Y rho : ℝ}, (log H)^(3/100 : ℝ) ≤ Y → Y ≤ (log H)^(8/100 : ℝ) →
        47/100*Y ≤ (j : ℝ)*(log H)^(-Cg) → (j : ℝ)*(log H)^(-Cg) ≤ 51/100*Y →
        exp ((87/100)*((j : ℝ)*(log H)^(-Cg))) ≤ ((cell j).card : ℝ) → (log H)^(-C) ≤ rho →
        Pair14.dictionary (H^3) (cell j) phase (rho^2/8) ⊆ D := by
  classical
  let U : ℝ := (log 2 + 6)/log 2
  have h2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hU : 0 < U := by dsimp [U]; positivity
  filter_upwards [tendsto_log_atTop.eventually (cell_grows (4*C+1) (128*U) (by positivity)),
    tendsto_log_atTop.eventually_ge_atTop 128, eventually_gt_atTop (1:ℝ)] with H hg hL₀ hH
  intro cell phase hprime
  let L := log H
  have hL128 : 128 ≤ L := hL₀
  have hL1 : 1 ≤ L := by linarith
  have hL : 0 < L := zero_lt_one.trans_le hL1
  let ρ₀ := L^(-C)
  let β := ρ₀^2/8
  let pop := exp ((2/5) * L^(3/100 : ℝ))
  let ids := (Finset.Icc 1 ⌊L^(Cg+1)⌋₊).filter fun j => pop ≤ (cell j).card
  have βpos : 0 < β := by dsimp [β,ρ₀]; positivity
  have hfac : 2/β^2 = 128 * L^(4*C) := factor_eq C L hL
  have hpop (j : ℕ) (hj : j ∈ ids) : pop ≤ (cell j).card := (Finset.mem_filter.mp hj).2
  have hnon (j : ℕ) (hj : j ∈ ids) : (cell j).Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (exp_pos _).trans_le (hpop j hj)
  have hlog : log (2 * (H^3)^2) / log 2 ≤ U*L := by
    rw [log_mul (by norm_num) (by positivity), log_pow, log_pow]
    dsimp [U]; change (_ + _ * (_ * L)) / _ ≤ _ / _ * L
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right h2]
    nlinarith [mul_le_mul_of_nonneg_left hL1 h2.le]
  have hpack (j : ℕ) (hj : j ∈ ids) :
      log (2*(H^3)^2)/log 2 ≤ (β^2/2) * (cell j).card := by
    refine hlog.trans ?_
    rw [div_mul_eq_mul_div (β^2), le_div_iff₀ (by norm_num : (0:ℝ)<2),
      mul_comm (β^2), ← div_le_iff₀ (sq_pos_of_pos βpos)]
    calc
      U*L*2/β^2 = U*L*(2/β^2) := by ring
      _ = (128*U)*L^(4*C+1) := by rw [hfac, rpow_add hL, rpow_one]; ring
      _ ≤ pop := hg
      _ ≤ _ := hpop j hj
  let D := Pair14.globalDictionary ids (H^3) cell phase β
  refine ⟨D, ?_, ?_, ?_⟩
  · have hi : (ids.card:ℝ) ≤ L^(Cg+1) := by
      have h₁ : ids.card ≤ ⌊L^(Cg+1)⌋₊ := by
        simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_filter_le
          (Finset.Icc 1 ⌊L^(Cg+1)⌋₊) (fun j => pop ≤ (cell j).card)
      exact (Nat.cast_le.mpr h₁).trans (Nat.floor_le (rpow_nonneg hL.le _))
    have hs : 128 ≤ L^5 := calc
      _ ≤ L := hL128
      _ ≤ L^5 := le_self_pow₀ hL1 (by norm_num)
    change (D.card:ℝ) ≤ L^(Cg+4*C+6)
    calc
      _ ≤ ids.card * (2 / β^2) := Pair14.globalDictionary_card_le ids cell phase βpos hnon
        (fun j _ p hp => hprime j p hp) hpack
      _ ≤ L^(Cg+1)*(128*L^(4*C)) := by rw [hfac]; gcongr
      _ ≤ L^(Cg+1)*(L^5*L^(4*C)) := by gcongr
      _ = _ := by rw [← rpow_natCast L 5, ← rpow_add hL, ← rpow_add hL]; congr 1; push_cast; ring
  · intro b hb
    obtain ⟨_, _, hh, _⟩ := Pair14.mem_globalDictionary.mp hb
    simpa only [Pair14.height, Nat.cast_max, max_le_iff] using hh
  · intro j Y rho hYlo hYhi hyl hyu hgood hrho
    have hY : 0 < Y := (rpow_pos_of_pos hL _).trans_le hYlo
    have hj₁ : 1 ≤ j := by
      by_contra! hn
      have : j = 0 := by omega
      subst j; push_cast at hyl; nlinarith
    have hj₂ : (j:ℝ) ≤ L^(Cg+1) := by
      have hy : 51/100*Y ≤ L := calc
        _ ≤ Y := by linarith
        _ ≤ L^(8/100 : ℝ) := hYhi
        _ ≤ L := (rpow_le_rpow_of_exponent_le hL1 (by norm_num : (8/100:ℝ) ≤ 1)).trans_eq (rpow_one L)
      have h := hyu.trans hy
      change (j:ℝ)*L^(-Cg) ≤ L at h
      rw [rpow_neg hL.le, ← div_eq_mul_inv, div_le_iff₀ (rpow_pos_of_pos hL _)] at h
      rwa [rpow_add hL, rpow_one, mul_comm] 
    have hp : pop ≤ (cell j).card := by
      refine (exp_le_exp.mpr ?_).trans hgood
      change 2/5 * L^(3/100 : ℝ) ≤ 87/100 * ((j:ℝ)*L^(-Cg))
      change 47/100*Y ≤ (j:ℝ)*L^(-Cg) at hyl
      change L^(3/100 : ℝ) ≤ Y at hYlo
      nlinarith [show 0 ≤ L^(3/100 : ℝ) from (rpow_pos_of_pos hL _).le]
    have hids : j ∈ ids := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj₁,Nat.le_floor hj₂⟩,hp⟩
    have hβ : β ≤ rho^2/8 := by
      dsimp [β,ρ₀]; gcongr
    intro q hq
    obtain ⟨hh, hf⟩ := Pair14.mem_dictionary.mp hq
    exact Pair14.mem_globalDictionary.mpr ⟨j, hids, hh,
      (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg _)).trans hf⟩

end Erdos970.MeshDict15
