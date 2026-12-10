import Submission.E713.FanStability
import Submission.E713.GadgetBlow
import Submission.E713.LawTrim
import Submission.E713.Frames
import Submission.E713.LatinOrder

/-! # Excluding the orders `(3 * 2^k)^2` at the sharp fan rate

Peeling the base supplied by fan stability changes its edge count by only a
linear term, and does not change its vertex type. The resulting linear,
`D`-free graph is therefore subject to frame extraction and order rounding.
-/

namespace E713
open SimpleGraph Filter
open scoped Topology

open Classical in
/-- The peeled graph still has its full set of vertices (including isolates).
Its blowup sits inside the original blowup, and the positive-degree condition
now suffices to lift any putative copy of `D`. -/
private theorem peel_base {V : Type*} [Fintype V] (B : SimpleGraph V)
    (lin : Linear B) (free : H.Free (blow B 5)) :
    ∃ J : SimpleGraph V, J ≤ B ∧ Linear J ∧ D.Free J ∧
      B.edgeFinset.card ≤ J.edgeFinset.card + (2 * Fintype.card HV + 1) * Fintype.card V := by
  obtain ⟨J, sub, active, cost⟩ := Law.peel B (2 * Fintype.card HV + 1) 1
  simp only [one_mul, Nat.add_one_le_iff] at active
  simp only [one_mul] at cost
  have subBlow : blow J 5 ≤ blow B 5 := fun _ _ e => sub e
  refine ⟨J, sub, fun _ _ _ _ e₁ e₂ e₃ e₄ => lin (sub e₁) (sub e₂) (sub e₃) (sub e₄),
    D_free_of_H_free_blow (B := J) (fun h => free (h.trans_le subBlow)) active, ?_⟩
  exact cost.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)) _)

open Classical in
/-- A linear budget for lost edges becomes a vanishing `2*C/√n` budget
in the ordered-edge rate. -/
private theorem rate_after_peel {V : ℕ → Type*} [∀ i, Fintype (V i)]
    (B J : ∀ i, SimpleGraph (V i)) (sub : ∀ i, J i ≤ B i) (C : ℕ)
    (cost : ∀ i, (B i).edgeFinset.card ≤ (J i).edgeFinset.card + C * Fintype.card (V i))
    (hn : Tendsto (fun i => Fintype.card (V i)) atTop atTop)
    (hr : Tendsto (fun i => rate (B i)) atTop (𝓝 1)) :
    Tendsto (fun i => rate (J i)) atTop (𝓝 1) := by
  have lower := hr.sub ((Fan.root_top hn).const_div_atTop (2 * (C : ℝ)))
  rw [sub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower hr
  · filter_upwards [(Fan.order_top hn).eventually_gt_atTop 0] with i hi
    have hs : 0 < Fan.root (V i) := Real.sqrt_pos.mpr hi
    have loss : ((B i).edgeFinset.card : ℝ) ≤ (J i).edgeFinset.card + C * Fan.order (V i) := by
      exact_mod_cast cost i
    change 2 * ((B i).edgeFinset.card : ℝ) / (Fan.order (V i) * Fan.root (V i)) -
      2 * C / Fan.root (V i) ≤ 2 * ((J i).edgeFinset.card : ℝ) / (Fan.order (V i) * Fan.root (V i))
    field_simp [hi, hs]
    linarith only [loss]
  · exact Eventually.of_forall fun i => by dsimp only [rate]; gcongr; exact sub i

private theorem nat_top_of_ratio {a : ℕ → ℕ} {b : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hb : Tendsto b atTop atTop)
    (hab : Tendsto (fun i => (a i : ℝ) / b i) atTop (𝓝 c)) : Tendsto a atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply (hab.pos_mul_atTop hc hb).congr'
  filter_upwards [hb.eventually_gt_atTop 0] with i hi using div_mul_cancel₀ _ hi.ne'

private theorem square_two_pow (j : ℕ) : ((2 : ℝ)^j)^2 = 4^j := by
  calc
    _ = ((2 : ℝ)^2)^j := pow_right_comm ..
    _ = _ := by norm_num

/-- Squaring the frame scale and the one-percent Latin rounding bounds
places the vertex count within five percent of a power of four. -/
private theorem base_near_four {V : ℕ → Type*} [∀ i, Fintype (V i)] (J : ∀ i, SimpleGraph (V i))
    (hn : Tendsto (fun i => Fintype.card (V i)) atTop atTop)
    (lin : ∀ i, Linear (J i)) (free : ∀ i, D.Free (J i))
    (hr : Tendsto (fun i => rate (J i)) atTop (𝓝 1)) :
    ∀ᶠ i in atTop, ∃ j : ℕ, 95 * (4 : ℝ)^j ≤ 100 * (Fintype.card (V i) : ℝ) ∧
      100 * (Fintype.card (V i) : ℝ) ≤ 105 * (4 : ℝ)^j := by
  obtain ⟨h, L, rh, hc, hs⟩ := extract_frames V J hn lin free hr
  have ht : Tendsto h atTop atTop := nat_top_of_ratio one_pos (Fan.root_top hn) rh
  have sqRatio : Tendsto (fun i => (h i : ℝ)^2 / (Fintype.card (V i) : ℝ)) atTop (𝓝 1) := by
    simpa only [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_pow] using rh.pow 2
  filter_upwards [latin_order h L ht hc hs, (Fan.order_top hn).eventually_gt_atTop 0,
    sqRatio.eventually_const_le (by norm_num : (99 : ℝ)/100 < 1),
    sqRatio.eventually_le_const (by norm_num : (1 : ℝ) < 101/100)] with i hj hm hlo hhi
  obtain ⟨j, h₁, h₂⟩ := hj
  have lo := (le_div_iff₀ hm).mp hlo
  have hi := (div_le_iff₀ hm).mp hhi
  have a : 99 * (2 : ℝ)^j ≤ 100 * (h i : ℝ) := by exact_mod_cast h₁
  have b : 100 * (h i : ℝ) ≤ 101 * (2 : ℝ)^j := by exact_mod_cast h₂
  have sa := pow_le_pow_left₀ (by positivity) a 2
  have sb := pow_le_pow_left₀ (by positivity) b 2
  simp only [mul_pow, square_two_pow] at sa sb
  have nn : 0 ≤ (4 : ℝ)^j := by positivity
  exact ⟨j, by linarith only [sa, hi, nn], by linarith only [sb, lo, nn]⟩

/-- `9/5` lies well inside the gap between consecutive powers of four,
including the five-percent margins at both ends. -/
private theorem offscale_gap {m k : ℕ → ℕ}
    (size : Tendsto (fun i => (m i : ℝ) / (4 : ℝ)^k i) atTop (𝓝 (9/5)))
    (near : ∀ᶠ i in atTop, ∃ j : ℕ, 95 * (4 : ℝ)^j ≤ 100 * (m i : ℝ) ∧
      100 * (m i : ℝ) ≤ 105 * (4 : ℝ)^j) : False := by
  obtain ⟨i, ⟨j, low, high⟩, hl, hu⟩ := (near.and
    ((size.eventually_const_lt (by norm_num : (3/2 : ℝ) < 9/5)).and
     (size.eventually_lt_const (by norm_num : (9/5 : ℝ) < 2)))).exists
  have pos : 0 < (4 : ℝ)^k i := by positivity
  have lo := (lt_div_iff₀ pos).mp hl
  have hi := (div_lt_iff₀ pos).mp hu
  by_cases hj : j ≤ k i
  · have p : (4 : ℝ)^j ≤ 4^k i := pow_le_pow_right₀ (by norm_num) hj
    linarith only [p, pos, lo, high]
  · have p : (4 : ℝ)^(k i + 1) ≤ 4^j := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at p
    linarith only [p, pos, hi, low]

/-- No sequence of gadget-free, nine-arm-fan-free hosts at these off-scale
orders can attain limiting ordered-edge rate `√5`. -/
theorem offscale (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (G : ∀ i, SimpleGraph (Fin ((3 * 2 ^ k i) ^ 2)))
    (hH : ∀ i, H.Free (G i)) (hfan : ∀ i, FanFree (G i) 9)
    (hr : Tendsto (fun i => rate (G i)) atTop (𝓝 (Real.sqrt 5))) : False := by
  let V (i : ℕ) := Fin ((3 * 2 ^ k i) ^ 2)
  have twoTop : Tendsto (fun i => (2 : ℕ)^k i) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).comp hk
  have sideTop : Tendsto (fun i => 3 * 2 ^ k i) atTop atTop :=
    tendsto_atTop_mono (fun i => by omega) twoTop
  have hn : Tendsto (fun i => Fintype.card (V i)) atTop atTop := by
    simpa only [V, Fintype.card_fin, Function.comp_def] using
      (tendsto_pow_atTop (α := ℕ) (by decide : 2 ≠ 0)).comp sideTop
  obtain ⟨W, inst, B, lin, emb, size, hrB⟩ := fan_stability V G hn hfan hr
  -- The almost-spanning five-fold blowup has base order asymptotic to `(9/5)*4^k`.
  have ratio : Tendsto (fun i => (Fintype.card (W i) : ℝ) / (4 : ℝ)^k i) atTop (𝓝 (9/5)) := by
    have r := size.const_mul (9/5 : ℝ)
    rw [mul_one] at r
    apply r.congr
    intro i
    simp only [V, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow,
      square_two_pow]
    field_simp
    ring
  have fourTop : Tendsto (fun i => (4 : ℝ)^k i) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp hk
  have hm : Tendsto (fun i => Fintype.card (W i)) atTop atTop :=
    nat_top_of_ratio (by norm_num : (0 : ℝ) < 9/5) fourTop ratio
  choose J sub linJ freeJ loss using fun i =>
    peel_base (B i) (lin i) (fun h => hH i (h.trans (emb i)))
  have hrJ := rate_after_peel B J sub (2 * Fintype.card HV + 1) loss hm hrB
  exact offscale_gap ratio (base_near_four J hm linJ freeJ hrJ)

end E713
