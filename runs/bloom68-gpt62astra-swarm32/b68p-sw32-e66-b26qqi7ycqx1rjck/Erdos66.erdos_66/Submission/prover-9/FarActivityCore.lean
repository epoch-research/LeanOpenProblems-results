import Submission.ActivityRoll

/-!
# One-endpoint envelopes for clipped chart activity

The cell start is positive and larger than half the point even in the first
nonzero cell. Consequently the bounds only require a profile estimate at positive
arguments, but apply to *every* positive endpoint, including `1`. The exact
inverse-density mask needs no cardinality assumption. Its saturated majorant
uses `√radix` only for the active slots of the endpoint being estimated.
-/

namespace Erdos66.Roll.FarActivity

open Finset Real Activity

/-- A bound without a singularity at `1` (no condition on the size of `ρ 0`). -/
def ProfileBound (ρ : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ x : ℕ, 0 < x → ρ x ≤ B * √(Real.log ((x : ℝ) + 2) / ((x : ℝ) + 1))

/-- Lower bound for the number of live letters, required only on this stage. -/
def EnoughLive (c : Chart) (i : ℕ) : Prop :=
  ∀ j ∈ c.active i, (c.slot j).r ≤ (live (c.slot j)).card ^ 2

/-- Physical stage mask with a square-root radix penalty for each active digit. -/
noncomputable def satAt (c : Chart) (i a : ℕ) : ℝ :=
  open Classical in if c.validAt i a then ∏ j ∈ c.active i, √((c.slot j).r : ℝ) else 0

/-- Evaluate the saturated physical mask at the point's own stage. -/
noncomputable def sat (c : Chart) (a : ℕ) : ℝ := satAt c (c.stage a) a

/-- Equivalent per-digit form for weighted prefix counts. -/
theorem satAt_eq_prod (c : Chart) (i a : ℕ) :
    satAt c i a = ∏ j ∈ c.active i,
      if ((c.slot j).lab (c.digit a j)).isSome then √((c.slot j).r : ℝ) else 0 := by
  classical
  rw [Finset.prod_ite_zero]
  unfold satAt Chart.validAt
  split_ifs <;> rfl

theorem satAt_nonneg (c : Chart) (i a : ℕ) : 0 ≤ satAt c i a := by
  unfold satAt
  split_ifs
  · exact Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  · exact le_rfl

theorem sat_nonneg (c : Chart) (a : ℕ) : 0 ≤ sat c a := satAt_nonneg ..

theorem mask_nonneg (c : Chart) (i a : ℕ) : 0 ≤ mask c i a := by
  unfold mask
  split_ifs
  · exact inv_nonneg.mpr (density_nonneg ..)
  · exact le_rfl

theorem inv_delta_le_sqrt {s : Slot} (h : s.r ≤ (live s).card ^ 2) :
    (delta s)⁻¹ ≤ √(s.r : ℝ) := by
  have hr : (0 : ℝ) < s.r := by exact_mod_cast s.pos
  have hh : (s.r : ℝ) ≤ ((live s).card : ℝ)^2 := by exact_mod_cast h
  have hc : √(s.r : ℝ) ≤ (live s).card := (Real.sqrt_le_iff).2 ⟨by positivity, hh⟩
  have hp := (Real.sqrt_pos.2 hr).trans_le hc
  rw [delta, inv_div, div_le_iff₀ hp]
  calc (s.r : ℝ) = √(s.r : ℝ) * √(s.r : ℝ) := (Real.mul_self_sqrt hr.le).symm
       _ ≤ _ := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)

theorem mask_le_satAt {c : Chart} {i : ℕ} (h : EnoughLive c i) (a : ℕ) :
    mask c i a ≤ satAt c i a := by
  classical
  unfold mask satAt
  split_ifs
  · rw [density, ← Finset.prod_inv_distrib]
    exact Finset.prod_le_prod (fun _ _ ↦ inv_nonneg.mpr (delta_nonneg _))
      fun j hj ↦ inv_delta_le_sqrt (h j hj)
  · exact le_rfl

/-- Clipped probabilities, hence also point weights, are nonnegative even for a signed profile. -/
theorem pointWeight_nonneg (c : Chart) (ρ : ℕ → ℝ) (a : ℕ) : 0 ≤ pointWeight c ρ a := by
  cases e : c.key a with
  | none => simp [pointWeight, e]
  | some k => simpa [pointWeight, e] using (prob_mem_Icc c ρ k).1

/-- Transfer a one-endpoint weight estimate to the Bernoulli parameter of its key. -/
theorem prob_eq_pointWeight {c : Chart} {a : ℕ} {k : Key} (h : c.inFiber k a) (ρ : ℕ → ℝ) :
    prob c ρ k = pointWeight c ρ a := by
  change c.key a = some k at h
  simp [pointWeight, h]

/-- Upward clipping never exceeds the density-corrected nonnegative frozen profile.
There is no assumption that unclipping holds on the stage. -/
theorem pointWeight_le_base_mask {c : Chart} {ρ : ℕ → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (a : ℕ) :
    pointWeight c ρ a ≤ ρ (pointBase c a) * mask c (c.stage a) a := by
  classical
  by_cases hs : c.support a
  · simp only [pointWeight, Chart.key, hs, if_true, Option.elim_some, mask, hs.2]
    exact (prob_le_raw ρ hρ).trans_eq (raw_atKey c ρ (c.stage a) a)
  · rw [pointWeight, Chart.key, if_neg hs]
    exact mul_nonneg (hρ _) (mask_nonneg ..)

/-- `P ≤ a` suffices: `a % P < P ≤ base`. This does not need `2*P ≤ a`. -/
theorem pointBase_bounds (c : Chart) {a : ℕ} (ha : 0 < a) :
    0 < pointBase c a ∧ pointBase c a ≤ a ∧ a < 2 * pointBase c a := by
  let P := period c (c.stage a)
  have hP : 0 < P := period_pos ..
  have hPa : P ≤ a := (c.strictMono_place.monotone (c.hhi _)).trans (c.place_stage_le ha)
  have hPb : P ≤ a / P * P := Nat.le_mul_of_pos_left P (Nat.div_pos hPa hP)
  have hm : a % P < P := Nat.mod_lt _ hP
  have he : a % P + a / P * P = a := by simpa only [Nat.mul_comm P] using Nat.mod_add_div a P
  change 0 < a / P * P ∧ a / P * P ≤ a ∧ a < 2 * (a / P * P)
  exact ⟨hP.trans_le hPb, Nat.div_mul_le_self .., by omega⟩

theorem ProfileBound.const_nonneg {ρ : ℕ → ℝ} {B : ℝ} (h : ProfileBound ρ B)
    (hρ : ∀ x, 0 ≤ ρ x) : 0 ≤ B := by
  apply nonneg_of_mul_nonneg_left ((hρ 1).trans (h 1 (by decide)))
  exact Real.sqrt_pos.2 (div_pos (Real.log_pos (by norm_num)) (by norm_num))

private theorem sqrt_le_twice {s t : ℝ} (h : s ≤ 4 * t) : √s ≤ 2 * √t := by
  calc √s ≤ √(4 * t) := Real.sqrt_le_sqrt h
       _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num

private theorem shifted_sqrt_le {x n a : ℕ} (hn : 2 ≤ n) (hxn : x ≤ n)
    (ha : 0 < a) (hax : a ≤ 2 * x) :
    √(Real.log ((x : ℝ) + 2) / ((x : ℝ) + 1)) ≤ 2 * √(Real.log n / (a : ℝ)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hxn' : (x : ℝ) ≤ n := by exact_mod_cast hxn
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hax' : (a : ℝ) ≤ 2 * x := by exact_mod_cast hax
  have hpoly : (x : ℝ) + 2 ≤ (n : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (by positivity : (0 : ℝ) ≤ n + 1)]
  have hl : Real.log ((x : ℝ) + 2) ≤ 2 * Real.log n := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hpoly
  have hlg := Real.log_natCast_nonneg n
  apply sqrt_le_twice
  calc Real.log ((x : ℝ) + 2) / ((x : ℝ) + 1) ≤ (2 * Real.log n) / ((x : ℝ) + 1) :=
          div_le_div_of_nonneg_right hl (by positivity)
       _ ≤ (2 * Real.log n) / ((a : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (half_pos ha') (by linarith)
       _ = _ := by ring

/-- Generic envelope with the *actual* inverse-density mask; no live-count hypothesis. -/
theorem pointWeight_le_mask {c : Chart} {ρ : ℕ → ℝ} {B : ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (hp : ProfileBound ρ B) {n a : ℕ} (hn : 2 ≤ n) (ha : 0 < a) (han : a ≤ n) :
    pointWeight c ρ a ≤ (2 * B) * √(Real.log n / (a : ℝ)) * mask c (c.stage a) a := by
  obtain ⟨hb, hba, hab⟩ := pointBase_bounds c ha
  refine (pointWeight_le_base_mask hρ a).trans (mul_le_mul_of_nonneg_right ?_ (mask_nonneg ..))
  calc ρ (pointBase c a) ≤ _ := hp _ hb
       _ ≤ B * (2 * √(Real.log n / (a : ℝ))) := mul_le_mul_of_nonneg_left
          (shifted_sqrt_le hn (hba.trans han) ha hab.le) (hp.const_nonneg hρ)
       _ = _ := by ring

/-- Generic envelope using only the product of active radix square roots on live digits. -/
theorem pointWeight_le_sat {c : Chart} {ρ : ℕ → ℝ} {B : ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (hp : ProfileBound ρ B) {n a : ℕ} (hn : 2 ≤ n) (ha : 0 < a) (han : a ≤ n)
    (hc : EnoughLive c (c.stage a)) :
    pointWeight c ρ a ≤ (2 * B) * √(Real.log n / (a : ℝ)) * sat c a := by
  have hB := hp.const_nonneg hρ
  exact (pointWeight_le_mask hρ hp hn ha han).trans
    (mul_le_mul_of_nonneg_left (mask_le_satAt hc a) (by positivity))

/-- A dyadic slab may replace `a` by any positive lower endpoint `M`. This also applies
when the large (opposite) key is fixed, with no activity factor from that key. -/
theorem small_endpoint {c : Chart} {ρ : ℕ → ℝ} {B L : ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (hp : ProfileBound ρ B) {n M a : ℕ} (hn : 2 ≤ n) (hL : Real.log n ≤ L)
    (hM : 0 < M) (hMa : M ≤ a) (han : a ≤ n) (hc : EnoughLive c (c.stage a)) :
    pointWeight c ρ a ≤ (2 * B) * √(L / (M : ℝ)) * sat c a := by
  have hB := hp.const_nonneg hρ
  have hl : 0 ≤ L := (Real.log_natCast_nonneg n).trans hL
  have hr : Real.log n / (a : ℝ) ≤ L / (M : ℝ) :=
    (div_le_div_of_nonneg_right hL (Nat.cast_nonneg a)).trans
      (div_le_div_of_nonneg_left hl (by exact_mod_cast hM) (by exact_mod_cast hMa))
  exact (pointWeight_le_sat hρ hp hn (hM.trans_le hMa) han hc).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (by positivity))
      (sat_nonneg ..))

/-- The reflected endpoint only needs the scale `n`; the hypothesis even allows floor
division and `b > n`. When the small (opposite) key is fixed there is no activity
factor from that key. -/
theorem large_endpoint {c : Chart} {ρ : ℕ → ℝ} {B L : ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (hp : ProfileBound ρ B) {n b : ℕ} (hn : 3 ≤ n) (hL : Real.log n ≤ L)
    (hb : n / 2 ≤ b) (hc : EnoughLive c (c.stage b)) :
    pointWeight c ρ b ≤ (4 * B) * √(L / (n : ℝ)) * sat c b := by
  let m := max n b
  have hnm : n ≤ m := le_max_left ..
  have hbm : b ≤ m := le_max_right ..
  have hb' : 0 < b := by omega
  have hden : (m : ℝ)/4 ≤ (b : ℝ) := by
    have hmb : m ≤ 4 * b := max_le (by omega) (by omega)
    have : (m : ℝ) ≤ 4 * b := by exact_mod_cast hmb
    linarith
  have he : Real.exp 1 ≤ n := Real.exp_one_lt_three.le.trans (by exact_mod_cast hn)
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hdec : Real.log m / (m : ℝ) ≤ Real.log n / (n : ℝ) :=
    Real.log_div_self_antitoneOn he (he.trans hnm') hnm'
  have hr : Real.log m / (b : ℝ) ≤ 4 * (L / (n : ℝ)) := calc
    _ ≤ Real.log m / ((m : ℝ)/4) := div_le_div_of_nonneg_left (Real.log_natCast_nonneg m)
          (by have : 0 < m := hb'.trans_le hbm; positivity) hden
    _ = 4 * (Real.log m / (m : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
          (hdec.trans (div_le_div_of_nonneg_right hL (Nat.cast_nonneg _))) (by norm_num)
  have hB := hp.const_nonneg hρ
  calc pointWeight c ρ b ≤ _ := pointWeight_le_sat hρ hp (by omega : 2 ≤ m) hb' hbm hc
       _ ≤ (2 * B) * (2 * √(L / (n : ℝ))) * sat c b :=
         mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_le_twice hr) (by positivity))
           (sat_nonneg ..)
       _ = _ := by ring

end Erdos66.Roll.FarActivity
