import Submission.Erdos138Finite
import Submission.Erdos138Entropy
import Submission.Erdos138Palette

/-! Specialization of the finite statement to intervals of every fixed exponential size. -/
open Filter
namespace Erdos138.Param

private lemma small_exp (a : ℝ) (ha : 0 < a) (d : ℕ) (hd : d ≠ 0) :
    ∀ᶠ t : ℕ in atTop, Real.exp (-a * (t:ℝ)^d) < 1/8 := by
  obtain ⟨T, hT⟩ := exists_nat_gt (8/a)
  filter_upwards [eventually_ge_atTop T] with t ht
  have ht' : (T : ℝ) ≤ (t : ℝ)^d := by exact_mod_cast ht.trans (Nat.le_self_pow hd _)
  have hlt : 8 < (t : ℝ)^d * a := (div_lt_iff₀ ha).1 (hT.trans_le ht')
  rw [neg_mul, Real.exp_neg, one_div]
  apply (inv_lt_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 8)).2
  linarith [Real.add_one_le_exp (a * (t:ℝ)^d), mul_comm a ((t:ℝ)^d)]

private lemma two_pow_raw (C t : ℕ) :
    (raw C t : ℝ) * (2:ℝ)^(len t) ≤ Real.exp ((2 * (C:ℝ) + 1) * (len t:ℝ)) := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  rw [raw_eq_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  calc
    _ ≤ (Real.exp 1)^(2*C*len t + len t) := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private noncomputable def noise (C D : ℕ) := Real.exp (-((D:ℝ) * (4 * (C:ℝ) + 8)))

private lemma noise_pos (C D : ℕ) : 0 < noise C D := Real.exp_pos _

private lemma noise_half (C D : ℕ) (hD : 1 ≤ D) : noise C D ≤ 1/2 := by
  have h : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  rw [noise, Real.exp_neg, one_div]
  apply (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<2)).2
  nlinarith [Real.add_one_le_exp ((D:ℝ)*(4*(C:ℝ)+8)), (show 0 ≤ (D:ℝ)*(C:ℝ) by positivity)]

private lemma cast_div_mul_bound (k D : ℕ) : (k/D:ℕ) * (D:ℝ) ≤ (k:ℝ) := by
  exact_mod_cast Nat.div_mul_le_self k D

private lemma preservation (C D : ℕ) (hD : 1 ≤ D) : ∀ᶠ t : ℕ in atTop,
    (raw C t : ℝ)*(2:ℝ)^(len t)*(noise C D)^(len t / D) < 1/8 := by
  filter_upwards [eventually_ge_atTop D, small_exp 1 (by norm_num) 20 (by decide)] with t ht hs
  have hk : D ≤ len t := ht.trans (Nat.le_self_pow (by decide : 20 ≠ 0) _)
  have hquot := Nat.mod_add_div (len t) D
  have hmod := Nat.mod_lt (len t) hD
  have hquotpos : 1 ≤ len t/D := (Nat.le_div_iff_mul_le hD).2 (by simpa using hk)
  have hhalf : len t ≤ 2 * (D * (len t / D)) := by
    have hh : D ≤ D*(len t/D) := by simpa using Nat.mul_le_mul_left D hquotpos
    omega
  have hhalfR : (len t:ℝ) ≤ 2*((D:ℝ)*((len t/D:ℕ):ℝ)) := by exact_mod_cast hhalf
  have hbudget := mul_le_mul_of_nonneg_left hhalfR (show 0 ≤ 2*(C:ℝ)+4 by positivity)
  calc
    _ ≤ Real.exp ((2 * (C:ℝ) + 1) * (len t:ℝ)) * (noise C D)^(len t/D) := by
      exact mul_le_mul_of_nonneg_right (two_pow_raw C t) (pow_nonneg (noise_pos C D).le _)
    _ = Real.exp ((2*(C:ℝ)+1) * (len t:ℝ) - ((len t/D:ℕ):ℝ)*(D:ℝ)*(4*(C:ℝ)+8)) := by
      rw [noise, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-1*(t:ℝ)^20) := by
      apply Real.exp_le_exp.mpr
      rw [← Nat.cast_pow, ← show len t = t^20 from rfl]
      nlinarith only [hbudget, (show 0 ≤ (len t:ℝ) by positivity)]
    _ < _ := hs

private lemma compressed_tail (S : ℕ → ℕ) (e : ℝ) (he : 0 < e)
    (hS : ∀ᶠ t : ℕ in atTop, (S t:ℝ) ≤ Real.exp (e / 80 * (t:ℝ)^20)) :
    ∀ᶠ t : ℕ in atTop, 2*(S t:ℝ)*Real.exp (-(e*((len t:ℝ)/10)/4)) < 1/4 := by
  filter_upwards [hS, small_exp (e/80) (by positivity) 20 (by decide)] with t hT ht
  calc
    _ ≤ 2 * Real.exp (e / 80 * (t:ℝ)^20) * Real.exp (-(e*((len t:ℝ)/10)/4)) := by gcongr
    _ = 2 * Real.exp (-(e / 80) * (t:ℝ)^20) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; simp [len]; ring
    _ < _ := by linarith

private lemma light_bound (C : ℕ) : ∀ᶠ t : ℕ in atTop,
    2*(paths C t:ℝ)*Real.exp (-((1/2:ℝ)*((len t:ℝ)/3)/(4*(t^7:ℕ)))) < 1 := by
  filter_upwards [eventually_paths C (1/48) (by norm_num),
    small_exp (1/48) (by norm_num) 13 (by decide), eventually_ge_atTop 1] with t hT ht htpos
  have tx : 0 < (t:ℝ) := by exact_mod_cast htpos
  calc
    _ ≤ 2*Real.exp ((1/48:ℝ)*(t:ℝ)^13)*Real.exp (-((1/2:ℝ)*((len t:ℝ)/3)/(4*(t^7:ℕ)))) := by gcongr
    _ = 2*Real.exp (-(1/48:ℝ)*(t:ℝ)^13) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2
      simp only [len,Nat.cast_pow]; field_simp; ring
    _ < _ := by linarith

/-- For every `C > 0`, at all sufficiently large twentieth powers `k`,
`[0,2^(C*k))` admits a 2-coloring avoiding monochromatic `k`-term progressions. -/
theorem all_colors (C : ℕ) (hC : 0 < C) : ∀ᶠ t : ℕ in atTop, ∃ col : ℕ → Bool,
      ∀ a d : ℕ, 0 < d → (∀ i : Fin (t^20), a + i.val * d < 2^(C*(t^20))) →
        ∀ v : Bool, ∃ i : Fin (t^20), col (a + i.val*d) = v := by
  let e1 := noise C 200
  have he1 : 0 < e1 := noise_pos ..
  have he1' : e1 ≤ 1/2 := noise_half _ _ (by decide)
  obtain ⟨D, hD⟩ := exists_nat_gt (100/e1)
  have hd' : 0 < (D:ℝ) := (by positivity : (0:ℝ) < 100/e1).trans hD
  have hd : 1 ≤ D := Nat.cast_pos.mp hd'
  let e2 := noise C D
  have he2 : 0 < e2 := noise_pos ..
  have he2' : e2 ≤ 1/2 := noise_half _ _ hd
  have hm := compressed_tail _ e1 he1 (eventually_mid_entropy C (e1/80) (by positivity))
  have hf := compressed_tail _ e2 he2 (eventually_heavy_entropy C (e2/80) (by positivity))
  filter_upwards [eventually_palette C hC, eventually_q_lt_rad, light_bound C, hm, hf,
    preservation C 200 (by decide), preservation C D hd, eventually_ge_atTop 2] with
      t hpal hq hl hm hf ht2 ht3 ht
  obtain ⟨pal, δ, hp, hδ, hall, hbad, hh⟩ := hpal
  have htpos : 1 ≤ t := by omega
  have hlen : 2 ≤ len t := ht.trans (Nat.le_self_pow (by decide : 20 ≠ 0) _)
  have hdim : 1 ≤ dim C t := Nat.mul_pos hC (pow_pos htpos _)
  have hsmallbad : ((t^10/1000 * t^10 : ℕ) : ℝ) ≤ (len t : ℝ)/1000 := by
    rw [le_div_iff₀ (by norm_num)]
    have := Nat.mul_le_mul_right (t^10) (Nat.div_mul_le_self (t^10) 1000)
    exact_mod_cast (by dsimp [len]; nlinarith only [this] : t ^ 10 / 1000 * t ^ 10 * 1000 ≤ len t)
  have hus2 : (((len t)/200:ℕ):ℝ) ≤ (len t:ℝ)/200 := (le_div_iff₀ (by norm_num)).2 (cast_div_mul_bound ..)
  have hus3 : (((len t)/D:ℕ):ℝ) ≤ e1 * (len t:ℝ) / 100 := by
    apply (le_div_iff₀ (by norm_num)).2
    have hj := mul_le_mul_of_nonneg_left (cast_div_mul_bound (len t) D) he1.le
    have hs := mul_le_mul_of_nonneg_right ((div_lt_iff₀ he1).mp hD).le
      (show (0:ℝ) ≤ (len t/D:ℕ) by positivity)
    nlinarith only [hj, hs]
  have := Tier.radix_coloring (len t) (dim C t) (rad t) (paths C t) (raw C t) (vb C t) (coeff C t)
    (palMax t) (t^10) (t^7) (t^10) (t^13) (t^10/1000) (len t/200) (len t/D)
    hlen hdim hq le_rfl le_rfl rfl rfl (pow_pos htpos 7)
    (Nat.pow_le_pow_right htpos (by decide : 7 ≤ 10)) (by dsimp [len]; rw [← pow_add])
    (by dsimp [len]; rw [← pow_add]) pal hp hall δ e1 e2 hδ he1 he1' he2 he2' hbad hsmallbad hus2 hus3
    hh hl (by linarith only [hm,ht2]) (by linarith only [hf,ht3])
  simpa only [show (rad t) ^ dim C t = 2^(C * len t) from total_eq_pow C t, len] using this

end Erdos138.Param
