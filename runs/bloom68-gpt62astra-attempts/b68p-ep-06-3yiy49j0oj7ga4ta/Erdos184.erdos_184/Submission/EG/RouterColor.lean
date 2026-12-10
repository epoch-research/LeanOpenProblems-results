import Submission.EG.SampleMoment

/-!
# A simultaneous three-colour balance lemma

Use two finite Bernoulli experiments. In the first keep between `5/12` and
`7/12` of each sufficiently large set. Split the remainders a second time
with the same relative tolerance. Since `(5/12)^2 > 1/6`, all three parts
meet the requested lower bound. No probability measure on infinite colourings
is needed.
-/
namespace EG
open Filter

/-- A set has at least one sixth of its vertices in every colour. -/
def ColorBalanced (col : ℕ → Fin 3) (S : Finset ℕ) : Prop :=
  ∀ i : Fin 3, (S.card : ℝ) / 6 ≤ ((S.filter fun x => col x = i).card : ℝ)

namespace RouterColor
open Sampling

private def low (S T : Finset ℕ) : Prop := ((T ∩ S).card : ℝ) < 5/12 * S.card
private def high (S T : Finset ℕ) : Prop := 7/12 * (S.card : ℝ) < ((T ∩ S).card : ℝ)

/-- Two exponential Markov bounds, with tilts `-1/10` and `1/10`. -/
private lemma split_tail (M S : Finset ℕ) (hS : S ⊆ M) :
    mass M (1/2) (fun T => low S T ∨ high S T) ≤ 2 * Real.exp (-(S.card : ℝ)/360) := by
  have hneg : Real.exp (-(1/10 : ℝ)) ≤ 10/11 := by
    rw [Real.exp_neg, inv_eq_one_div]
    calc 1 / Real.exp (1/10 : ℝ) ≤ 1 / (1/10 + 1) := one_div_le_one_div_of_le
           (by norm_num) (Real.add_one_le_exp _)
         _ = _ := by norm_num
  have hpos : Real.exp (1/10 : ℝ) ≤ 10/9 := by
    convert Real.exp_bound_div_one_sub_of_interval (x := (1/10 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  have hlo := chernoff M S (p := 1/2) (by norm_num) (by norm_num) (-(1/10))
    (-(S.card : ℝ)/24) (low S) (by intro T _ h; unfold low at h; linarith only [h])
  have hhi := chernoff M S (p := 1/2) (by norm_num) (by norm_num) (1/10)
    (7*(S.card : ℝ)/120) (high S) (by intro T _ h; unfold high at h; linarith only [h])
  rw [Finset.inter_eq_right.mpr hS] at hlo hhi
  have hl : mass M (1/2) (low S) ≤ Real.exp (-(S.card : ℝ)/360) := by
    apply hlo.trans (Real.exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left hneg (Nat.cast_nonneg (α := ℝ) S.card),
      Nat.cast_nonneg (α := ℝ) S.card]
  have hh : mass M (1/2) (high S) ≤ Real.exp (-(S.card : ℝ)/360) := by
    apply hhi.trans (Real.exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left hpos (Nat.cast_nonneg (α := ℝ) S.card)]
  exact (mass_or_le M (p := 1/2) (by norm_num) (by norm_num) (low S) (high S)).trans (by linarith only [hl, hh])

/-- Split all sets above a given threshold simultaneously. -/
private lemma split_sets (A : Finset (Finset ℕ)) (b : ℝ)
    (hbudget : A.card * (2 * Real.exp (-b/360)) < 1) : ∃ T : Finset ℕ,
    ∀ S ∈ A, b ≤ (S.card : ℝ) →
      5/12 * (S.card : ℝ) ≤ ((T ∩ S).card : ℝ) ∧ 5/12 * (S.card : ℝ) ≤ ((S \ T).card : ℝ) := by
  classical
  let M := A.biUnion id
  let B := A.filter fun S => b ≤ (S.card : ℝ)
  have hbnd (S : Finset ℕ) (hS : S ∈ B) : mass M (1/2) (fun T => low S T ∨ high S T) ≤
      2 * Real.exp (-b/360) := by
    obtain ⟨hm, hb⟩ := Finset.mem_filter.mp hS
    exact (split_tail M S (fun x hx => Finset.mem_biUnion.mpr ⟨S, hm, hx⟩)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hb])) (by norm_num))
  have hsum := Finset.sum_le_sum hbnd
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (B.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_filter_le _ _
  obtain ⟨T, _, hT⟩ := exists_avoiding M (p := 1/2) (by norm_num) (by norm_num) B
    (fun S T => low S T ∨ high S T) (hsum.trans_lt ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_lt hbudget))
  refine ⟨T, fun S hS hb => ?_⟩
  obtain ⟨hl, hh⟩ := not_or.mp (hT S (Finset.mem_filter.mpr ⟨hS, hb⟩))
  replace hh := le_of_not_gt hh
  have hpartition : ((S \ T).card : ℝ) + ((T ∩ S).card : ℝ) = S.card := by
    rw [Finset.inter_comm]; exact_mod_cast Finset.card_sdiff_add_card_inter S T
  exact ⟨le_of_not_gt hl, by linarith only [hh, hpartition]⟩

private lemma eventually_budget : ∀ᶠ N : ℕ in atTop,
    (N : ℝ)^4 * (2 * Real.exp (-((N : ℝ)^(3/10 : ℝ)/3)/360)) < 1 := by
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3/10)).bound
    (c := 1/5400) (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl, eventually_ge_atTop (3 : ℕ)] with N h hN
  have hn : (2 : ℝ) < N := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ N := by linarith
  have hp : (0 : ℝ) < N := by linarith
  change ‖Real.log (N : ℝ)‖ ≤ 1 / 5400 * ‖(N : ℝ) ^ (3/10 : ℝ)‖ at h
  rw [Real.norm_of_nonneg (Real.log_nonneg h1), Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at h
  have he := Real.exp_le_exp.mpr (show -((N : ℝ)^(3/10 : ℝ)/3)/360 ≤ -(5 * Real.log N) by linarith only [h])
  have heq : Real.exp (5 * Real.log N) = (N : ℝ)^5 := by
    simpa only [Nat.cast_ofNat, Real.exp_log hp] using Real.exp_nat_mul (Real.log N) 5
  rw [Real.exp_neg, heq] at he
  calc (N : ℝ)^4 * (2 * Real.exp (-((N : ℝ)^(3/10 : ℝ)/3)/360)) ≤ (N : ℝ)^4 * (2 * ((N : ℝ)^5)⁻¹) := by gcongr
       _ = (2 : ℝ) / N := by field_simp
       _ < 1 := (div_lt_one hp).mpr hn

end RouterColor

/-- For large `N`, one colouring balances every prescribed set of size at least
`N^.3`, among **any** family of at most `N^4` finite sets. -/
theorem choose_balanced_colors : ∀ᶠ N : ℕ in atTop, ∀ A : Finset (Finset ℕ), A.card ≤ N^4 →
    ∃ col : ℕ → Fin 3, ∀ S ∈ A, (N : ℝ)^(3/10 : ℝ) ≤ S.card → ColorBalanced col S := by
  classical
  filter_upwards [RouterColor.eventually_budget] with N hN
  intro A hA
  let b := (N : ℝ)^(3/10 : ℝ)/3
  have budget (B : Finset (Finset ℕ)) (hB : B.card ≤ N^4) :
      B.card * (2 * Real.exp (-b/360)) < 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hB : (B.card : ℝ) ≤ (N : ℝ)^4)
      (by positivity)).trans_lt hN
  obtain ⟨T, hT⟩ := RouterColor.split_sets A b (budget A hA)
  let D := A.image fun S => S \ T
  obtain ⟨T', hT'⟩ := RouterColor.split_sets D b (budget D (Finset.card_image_le.trans hA))
  let col (x : ℕ) : Fin 3 := if x ∈ T then 0 else if x ∈ T' then 1 else 2
  refine ⟨col, fun S hs hlarge i => ?_⟩
  have h0 := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) N) (3/10 : ℝ)
  obtain ⟨hkeep, hrem⟩ := hT S hs (by dsimp [b]; linarith only [h0, hlarge])
  obtain ⟨hkeep', hrem'⟩ := hT' (S \ T) (Finset.mem_image_of_mem _ hs)
    (by dsimp [b]; linarith only [h0, hlarge, hrem])
  fin_cases i
  · have he : (S.filter fun x => col x = 0) = T ∩ S := by
      ext x; by_cases hx : x ∈ T <;> by_cases hx' : x ∈ T' <;> simp [col, hx, hx']
    change (S.card : ℝ) / 6 ≤ ((S.filter fun x => col x = 0).card : ℝ)
    rw [he]; linarith only [hkeep, Nat.cast_nonneg (α := ℝ) S.card]
  · have he : (S.filter fun x => col x = 1) = T' ∩ (S \ T) := by
      ext x; by_cases hx : x ∈ T <;> by_cases hx' : x ∈ T' <;> simp [col, hx, hx']
    change (S.card : ℝ) / 6 ≤ ((S.filter fun x => col x = 1).card : ℝ)
    rw [he]; linarith only [hkeep', hrem, Nat.cast_nonneg (α := ℝ) S.card]
  · have he : (S.filter fun x => col x = 2) = (S \ T) \ T' := by
      ext x; by_cases hx : x ∈ T <;> by_cases hx' : x ∈ T' <;> simp [col, hx, hx']
    change (S.card : ℝ) / 6 ≤ ((S.filter fun x => col x = 2).card : ℝ)
    rw [he]; linarith only [hrem', hrem, Nat.cast_nonneg (α := ℝ) S.card]

end EG
