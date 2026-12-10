import Submission.WalkBase

/-!
# Radix potentials for a finite walk

`digit` works backwards from the two terminal states. Its recurrence exposes a
factor of the radix on both skipping edges, so that successive digits agree
modulo the radix. `mass` keeps the unredirected value even at the root; the
potential redirects the root to the winning value and records the deficit in `M`.
-/

namespace E1

private theorem t_pos (h : ℕ) : 0 < T h := by unfold T; positivity

private theorem b_pos (h : ℕ) : 0 < B h := by
  unfold B
  have := t_pos h
  omega

/-- Reverse induction along the three edges, including the single-step edge. -/
private theorem walkInd {W : Walk} {p : ℕ → Prop} (win : p W.k) (lose : p (W.k + 1))
    (step : ∀ i < W.k, p (W.pos i) → p (W.neg i) → p (i + 1) → p i)
    (i : ℕ) (hi : i ≤ W.k + 1) : p i := by
  by_cases h : i < W.k
  · exact step i h (walkInd win lose step _ (W.pos_bound i h))
      (walkInd win lose step _ (W.neg_bound i h)) (walkInd win lose step _ (by omega))
  · obtain rfl | rfl : i = W.k ∨ i = W.k + 1 := by omega
    · exact win
    · exact lose
termination_by W.k + 1 - i
decreasing_by
  all_goals have := W.pos_later i h; have := W.neg_later i h; omega

private def digit (W : Walk) (h i : ℕ) : ℤ :=
  if _hi : i < W.k then
    B h * (T h * B h ^ (W.pos i - (i + 2)) * digit W h (W.pos i) +
           T h * B h ^ (W.neg i - (i + 2)) * digit W h (W.neg i)) + digit W h (i + 1)
  else if i = W.k then 1 else 0
termination_by W.k - i
decreasing_by
  all_goals have := W.pos_later i _hi; have := W.neg_later i _hi; omega

private theorem digit_step (W : Walk) (h i : ℕ) (hi : i < W.k) :
    digit W h i = B h * (T h * B h ^ (W.pos i - (i + 2)) * digit W h (W.pos i) +
      T h * B h ^ (W.neg i - (i + 2)) * digit W h (W.neg i)) + digit W h (i + 1) := by
  rw [digit, dif_pos hi]

private theorem digit_win (W : Walk) (h : ℕ) : digit W h W.k = 1 := by
  rw [digit]; simp

private theorem digit_lose (W : Walk) (h : ℕ) : digit W h (W.k + 1) = 0 := by
  rw [digit]; simp

private theorem digit_radix (W : Walk) (h i : ℕ) (hi : i ≤ W.k) :
    ∃ a : ℤ, digit W h i = 1 + B h * a := by
  by_cases hs : i < W.k
  · obtain ⟨a, ha⟩ := digit_radix W h (i + 1) hs
    refine ⟨T h * B h ^ (W.pos i - (i + 2)) * digit W h (W.pos i) +
      T h * B h ^ (W.neg i - (i + 2)) * digit W h (W.neg i) + a, ?_⟩
    rw [digit_step W h i hs, ha]
    ring
  · have he : i = W.k := by omega
    exact ⟨0, by simp [he, digit_win]⟩
termination_by W.k - i

private def cap (W : Walk) (h : ℕ) : ℤ := B h ^ (W.k - 1)
private def mass (W : Walk) (h i : ℕ) : ℤ := B h ^ i * digit W h i
private def potK (W : Walk) (h i : ℕ) : ℤ :=
  if i = 0 then cap W h else B h ^ (i - 1) * digit W h i

private theorem cap_pos (W : Walk) (h : ℕ) : 0 < cap W h := pow_pos (b_pos h) _

private theorem scale_cap (W : Walk) (h : ℕ) : B h * cap W h = B h ^ W.k := by
  rw [cap, ← pow_succ', Nat.sub_add_cancel W.hk]

private theorem potK_root (W : Walk) (h : ℕ) : potK W h 0 = cap W h := if_pos rfl

private theorem potK_win (W : Walk) (h : ℕ) : potK W h W.k = cap W h := by
  simp [potK, W.hk.ne', digit_win, cap]

private theorem potK_lose (W : Walk) (h : ℕ) : potK W h (W.k + 1) = 0 := by
  simp [potK, digit_lose]

private theorem scale_K (W : Walk) (h i : ℕ) (hi : 0 < i) :
    B h * potK W h i = mass W h i := by
  rw [potK, if_neg hi.ne', ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hi, mass]

/-- At any live state the unredirected mass is the sum of its outgoing values. -/
private theorem flow (W : Walk) (h i : ℕ) (hi : i < W.k) :
    mass W h i = T h * potK W h (W.pos i) + T h * potK W h (W.neg i) + potK W h (i + 1) := by
  have branch (j : ℕ) (hj : i + 1 < j) :
      B h ^ (i + 1) * (T h * B h ^ (j - (i + 2)) * digit W h j) = T h * potK W h j := calc
    _ = T h * ((B h ^ (i + 1) * B h ^ (j - (i + 2))) * digit W h j) := by ring
    _ = _ := by
      rw [← pow_add, show i + 1 + (j - (i + 2)) = j - 1 by omega, potK, if_neg (by omega)]
  rw [mass, digit_step W h i hi, mul_add, ← mul_assoc, ← pow_succ, mul_add,
    branch _ (W.pos_later i hi), branch _ (W.neg_later i hi)]
  simp [potK]

private theorem mass_le_of_next (W : Walk) (h i : ℕ) (hi : i < W.k)
    (hp : potK W h (W.pos i) ≤ cap W h) (hn : potK W h (W.neg i) ≤ cap W h)
    (hs : potK W h (i + 1) ≤ cap W h) : mass W h i ≤ (2 * T h + 1) * cap W h := calc
  _ = _ := flow W h i hi
  _ ≤ T h * cap W h + T h * cap W h + cap W h :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp (t_pos h).le)
      (mul_le_mul_of_nonneg_left hn (t_pos h).le)) hs
  _ = _ := by ring

private theorem potK_bounds (W : Walk) (h i : ℕ) (hi : i ≤ W.k + 1) :
    0 ≤ potK W h i ∧ potK W h i ≤ cap W h := by
  have hc := (cap_pos W h).le
  refine walkInd (W := W) (p := fun j => 0 ≤ potK W h j ∧ potK W h j ≤ cap W h)
    (by rw [potK_win]; exact ⟨hc, le_rfl⟩) (by rw [potK_lose]; exact ⟨le_rfl, hc⟩) ?_ i hi
  intro j hj hp hn hs
  by_cases hz : j = 0
  · rw [hz, potK_root]; exact ⟨hc, le_rfl⟩
  have hj' : 0 < j := Nat.pos_of_ne_zero hz
  constructor
  · apply nonneg_of_mul_nonneg_right _ (b_pos h)
    rw [scale_K W h j hj', flow W h j hj]
    exact add_nonneg (add_nonneg (mul_nonneg (t_pos h).le hp.1) (mul_nonneg (t_pos h).le hn.1)) hs.1
  · apply le_of_mul_le_mul_left _ (b_pos h)
    rw [scale_K W h j hj']
    exact (mass_le_of_next W h j hj hp.2 hn.2 hs.2).trans
      (mul_le_mul_of_nonneg_right (by unfold B; omega) hc)

private def gap (W : Walk) (h : ℕ) : ℤ := B h ^ W.k - mass W h 0

private theorem gap_ge (W : Walk) (h : ℕ) : 2 * cap W h ≤ gap W h := by
  have hu := mass_le_of_next W h 0 W.hk
    (potK_bounds W h _ (W.pos_bound 0 W.hk)).2 (potK_bounds W h _ (W.neg_bound 0 W.hk)).2
    (potK_bounds W h _ (by omega)).2
  rw [gap, ← scale_cap, B]
  linarith

private theorem gap_pos (W : Walk) (h : ℕ) : 0 < gap W h := by
  have := cap_pos W h
  have := gap_ge W h
  omega

private def potential (W : Walk) (h : ℕ) : Pot W h where
  K := potK W h
  C := (cap W h).toNat
  M := (gap W h).toNat
  Cpos := by have := cap_pos W h; omega
  Mpos := by have := gap_pos W h; omega
  root := (potK_root W h).trans (Int.toNat_of_nonneg (cap_pos W h).le).symm
  win := (potK_win W h).trans (Int.toNat_of_nonneg (cap_pos W h).le).symm
  lose := potK_lose W h
  bounds := by intro i hi; rw [Int.toNat_of_nonneg (cap_pos W h).le]; exact potK_bounds W h i hi
  eqn := by
    intro i hi
    by_cases hz : i = 0
    · subst i
      rw [if_pos rfl, potK_root, scale_cap, Int.toNat_of_nonneg (gap_pos W h).le, gap, flow W h 0 hi]
      ring
    · rw [if_neg hz, scale_K W h i (Nat.pos_of_ne_zero hz), flow W h i hi]
      ring
  radix := by
    intro i hi hik
    obtain ⟨a, ha⟩ := digit_radix W h i hik.le
    exact ⟨a, by rw [potK, if_neg hi.ne', ha]⟩
  Cpow := Int.toNat_of_nonneg (cap_pos W h).le

/-- The unredirected masses have the same recurrence at every live state. -/
private theorem mass_step (W : Walk) (h i : ℕ) (hi : i < W.k) :
    B h * mass W h i = T h * mass W h (W.pos i) + T h * mass W h (W.neg i) + mass W h (i + 1) := by
  have hp := W.pos_later i hi
  have hn := W.neg_later i hi
  rw [flow W h i hi, ← scale_K W h (W.pos i) (by omega), ← scale_K W h (W.neg i) (by omega),
    ← scale_K W h (i + 1) (by omega)]
  ring

private theorem realB_ne (h : ℕ) : (B h : ℝ) ≠ 0 := by exact_mod_cast (b_pos h).ne'

/-- Perturbed success probability, before redirecting the root. -/
private noncomputable def prob (W : Walk) (h i : ℕ) : ℝ := (mass W h i : ℝ) / (B h : ℝ) ^ W.k

private theorem prob_win (W : Walk) (h : ℕ) : prob W h W.k = 1 := by
  simp [prob, mass, digit_win, (b_pos h).ne']

private theorem prob_lose (W : Walk) (h : ℕ) : prob W h (W.k + 1) = 0 := by
  simp [prob, mass, digit_lose]

private theorem prob_step (W : Walk) (h i : ℕ) (hi : i < W.k) :
    prob W h i = (T h : ℝ) / (B h : ℝ) * (prob W h (W.pos i) + prob W h (W.neg i)) +
      (B h : ℝ)⁻¹ * prob W h (i + 1) := by
  have hm : (B h : ℝ) * (mass W h i : ℝ) = (T h : ℝ) * (mass W h (W.pos i) : ℝ) +
      (T h : ℝ) * (mass W h (W.neg i) : ℝ) + (mass W h (i + 1) : ℝ) := by
    exact_mod_cast mass_step W h i hi
  have hu : (mass W h i : ℝ) = (T h : ℝ) / (B h : ℝ) *
      ((mass W h (W.pos i) : ℝ) + (mass W h (W.neg i) : ℝ)) + (B h : ℝ)⁻¹ * (mass W h (i + 1) : ℝ) := by
    field_simp [realB_ne h]
    linarith
  unfold prob
  rw [hu]
  ring

open Filter
open scoped Topology

private theorem realB (h : ℕ) : (B h : ℝ) = (2 : ℝ) ^ (h + 1) + 3 := by
  simp [B, T, pow_succ']

private theorem base_atTop : Tendsto (fun h : ℕ => (2 : ℝ) ^ (h + 1)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)

private theorem inv_b_limit : Tendsto (fun h : ℕ => (B h : ℝ)⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop_mono _ base_atTop
  intro h
  rw [realB]
  linarith

private theorem t_over_b_limit : Tendsto (fun h : ℕ => (T h : ℝ) / (B h : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hl : Tendsto (fun h : ℕ => (1 - 3 * (B h : ℝ)⁻¹) / 2) atTop (𝓝 (1 / 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (inv_b_limit.const_mul 3)).div_const 2
  refine hl.congr fun h => ?_
  have hb : (B h : ℝ) = 2 * (T h : ℝ) + 3 := by simp [B]
  field_simp [realB_ne h]
  linarith

private theorem radix_scale_limit :
    Tendsto (fun h : ℕ => (B h : ℝ) / (2 : ℝ) ^ (h + 1)) atTop (𝓝 1) := by
  have hi : Tendsto (fun h : ℕ => ((2 : ℝ) ^ (h + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp base_atTop
  have ha : Tendsto (fun h : ℕ => 1 + 3 * ((2 : ℝ) ^ (h + 1))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hi.const_mul 3)
  refine ha.congr fun h => ?_
  rw [realB]
  field_simp

private theorem prob_limit (W : Walk) (S : Chance W) (i : ℕ) (hi : i ≤ W.k + 1) :
    Tendsto (fun h => prob W h i) atTop (𝓝 (S.val i)) := by
  refine walkInd (W := W) (p := fun j => Tendsto (fun h => prob W h j) atTop (𝓝 (S.val j)))
    ?_ ?_ ?_ i hi
  · simp only [prob_win, S.win]; exact tendsto_const_nhds
  · simp only [prob_lose, S.lose]; exact tendsto_const_nhds
  · intro j hj hp hn hs
    have he : (1 / 2 : ℝ) * (S.val (W.pos j) + S.val (W.neg j)) + 0 * S.val (j + 1) = S.val j := by
      rw [S.avg j hj]; ring
    rw [← he]
    exact ((t_over_b_limit.mul (hp.add hn)).add (inv_b_limit.mul hs)).congr
      fun h => (prob_step W h j hj).symm

private theorem cost_eq (W : Walk) (h : ℕ) :
    (((potential W h).M : ℝ) + 4 * (potential W h).C) / 2 ^ (W.k * (h + 1)) =
      (1 - prob W h 0 + 4 * (B h : ℝ)⁻¹) * ((B h : ℝ) / (2 : ℝ) ^ (h + 1)) ^ W.k := by
  have hc : ((potential W h).C : ℤ) = cap W h := Int.toNat_of_nonneg (cap_pos W h).le
  have hm : ((potential W h).M : ℤ) = B h ^ W.k - mass W h 0 := Int.toNat_of_nonneg (gap_pos W h).le
  have hc' : ((potential W h).C : ℝ) = (cap W h : ℝ) := by exact_mod_cast hc
  have hm' : ((potential W h).M : ℝ) = (B h : ℝ) ^ W.k - (mass W h 0 : ℝ) := by exact_mod_cast hm
  have hb : (B h : ℝ) * (cap W h : ℝ) = (B h : ℝ) ^ W.k := by exact_mod_cast scale_cap W h
  have hcap : (B h : ℝ)⁻¹ * (B h : ℝ) ^ W.k = (cap W h : ℝ) := by
    rw [← hb, ← mul_assoc, inv_mul_cancel₀ (realB_ne h), one_mul]
  rw [hm', hc', Nat.mul_comm W.k (h + 1), pow_mul, div_pow, ← mul_div_assoc,
    add_mul, sub_mul, one_mul, prob, div_mul_cancel₀ _ (pow_ne_zero _ (realB_ne h)), mul_assoc, hcap]

/-- The normalized cost of the potentials approaches the failure probability. -/
theorem smallPot (W : Walk) (S : Chance W) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (h : ℕ) (P : Pot W h), ((P.M : ℝ) + 4 * P.C) / 2 ^ (W.k * (h+1)) < 1 - S.val 0 + δ := by
  have hl := (((tendsto_const_nhds (x := (1 : ℝ))).sub (prob_limit W S 0 (by omega))).add
    (inv_b_limit.const_mul 4)).mul (radix_scale_limit.pow W.k)
  have hcost : Tendsto (fun h => (((potential W h).M : ℝ) + 4 * (potential W h).C) /
        2 ^ (W.k * (h + 1))) atTop (𝓝 (1 - S.val 0)) := by
    simpa only [mul_zero, add_zero, one_pow, mul_one] using hl.congr fun h => (cost_eq W h).symm
  obtain ⟨h, hh⟩ := (hcost.eventually_lt_const (lt_add_of_pos_right _ hδ)).exists
  exact ⟨h, potential W h, hh⟩

end E1
