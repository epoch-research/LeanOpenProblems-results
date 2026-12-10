import Submission.Hierarchy

/-! # Quantitative room for the two parent reservoirs

With `m = 10 ⌈L⌉`, the mean of a singleton-color row is at least `320 L`.
Clearing the four inverse powers of the cut parameter in the router test costs
at most `L^270`, well below the parent scale. All order bounds use `n = |S|`.
-/
namespace EG.Parent
noncomputable section
open Hierarchy Filter

/-- The same absolute log-room threshold used to construct the internal lists. -/
def threshold : ℕ := (eventually_atTop.mp eventually_log_room).choose

def colors (L : ℝ) : ℕ := 10 * ⌈L⌉₊

def load (L : ℝ) : ℕ := 2 * listCap L

def eps (L : ℝ) : ℝ := kappa L / 100

def sampledTol (L : ℝ) (s : ℕ) : ℝ :=
  eps L * (eps L * ((1 / (colors L : ℝ)) * ((s:ℝ)/4)) / 16)

structure Bounds (n : ℕ) (L : ℝ) (s : ℕ) : Prop where
  order : 2 ≤ n
  log_large : 2 ≤ L
  many : 2 ≤ colors L
  sparse_colors : 4 * L ≤ (colors L : ℝ)
  parent_room : L^3 ≤ cutoff n L
  mean_room : 320 * L ≤ (1 / (colors L : ℝ)) * L^3
  load_pos : 1 ≤ load L
  load_le : load L ≤ n
  eps_pos : 0 < eps L
  eps_small : eps L ≤ 1/100
  tol_pos : 0 < (s:ℝ)/4
  sample_room : 10000 * L ≤ (eps L)^2 * ((1 / (colors L : ℝ)) * ((s:ℝ)/4))
  route_room : 100000 * (load L : ℝ) * L^2 / (eps L)^2 ≤ sampledTol L s

private theorem cut_budgets {L a m r s : ℝ} (hc : 6400000 ≤ L) (ha : 0 < a) (hm : 0 < m)
    (hr : 0 ≤ r) (ha' : a ≤ L^51) (hm' : m ≤ L^2) (hr' : r ≤ L^61) (hs : L^3000 ≤ s) :
    10000 * L ≤ (1/a)^2 * ((1/m) * (s/4)) ∧
      100000 * r * L^2 / (1/a)^2 ≤ (1/a) * ((1/a) * ((1/m) * (s/4)) / 16) := by
  have hL : 1 ≤ L := by linarith only [hc]
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have h₁ : 40000*L*m*a^2 ≤ s := calc
    _ ≤ L*L*L^2*(L^51)^2 := by gcongr; linarith only [hc]
    _ = L^106 := by ring
    _ ≤ _ := (pow_le_pow_right₀ hL (show 106 ≤ 3000 by decide)).trans hs
  have h₂ : 6400000*r*L^2*m*a^4 ≤ s := calc
    _ ≤ L*L^61*L^2*L^2*(L^51)^4 := by gcongr
    _ = L^270 := by ring
    _ ≤ _ := (pow_le_pow_right₀ hL (show 270 ≤ 3000 by decide)).trans hs
  constructor
  · calc 10000*L ≤ s/(4*m*a^2) := (le_div_iff₀ (by positivity)).mpr (by linarith only [h₁])
         _ = _ := by field_simp
  · calc 100000*r*L^2/(1/a)^2 = 100000*r*L^2*a^2 := by field_simp
         _ ≤ s/(64*m*a^2) := (le_div_iff₀ (by positivity)).mpr (by linarith only [h₂])
         _ = _ := by field_simp; ring

/-- All scalar hypotheses used by sampling, routing and cleanup. -/
theorem bounds_at_threshold {n s : ℕ} (hn : threshold ≤ n)
    (hlo : (logOrder n)^3000 ≤ (s:ℝ)) (hhi : (s:ℝ)^20 ≤ (n:ℝ)^(1/10:ℝ)) :
    Bounds n (logOrder n) s := by
  let L := logOrder n
  obtain ⟨hn₂,h100,h24,hlog⟩ := (eventually_atTop.mp eventually_log_room).choose_spec n hn
  change 100 ≤ L at h100; change L^24 ≤ n at h24; change L^3000 ≤ (s:ℝ) at hlo
  have hL₁ : 1 ≤ L := by linarith only [h100]
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hhalf : 1/2 ≤ Real.log L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ L by linarith only [h100])
    linarith only [Real.log_two_gt_d9,h]
  have hc : 6400000 ≤ L := calc
    _ ≤ 10^14 * (1/2:ℝ)^2 := by norm_num
    _ ≤ 10^14 * (Real.log L)^2 := by gcongr
    _ ≤ _ := hlog
  have hmlo : 10*L ≤ (colors L : ℝ) := by
    simpa only [colors,Nat.cast_mul,Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_left (Nat.le_ceil L) (by norm_num : (0:ℝ) ≤ 10)
  have hmhi : (colors L:ℝ) ≤ 20*L := by
    simp only [colors,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [(Nat.ceil_lt_add_one hL₀.le).le,hL₁]
  have hm : 0 < (colors L:ℝ) := by linarith only [hmlo,hL₀]
  have hm' : (colors L:ℝ) ≤ L^2 := hmhi.trans <| by
    simpa only [pow_one] using coeff_pow_le hL₁ (show 20 ≤ L by linarith only [h100]) (show 1 < 2 by decide)
  have hmean : 320*L ≤ (1/(colors L:ℝ))*L^3 := by
    rw [one_div_mul_eq_div]; apply (le_div_iff₀ hm).mpr
    calc _ ≤ 320*L*(20*L) := mul_le_mul_of_nonneg_left hmhi (by positivity)
         _ = 6400*L^2 := by ring
         _ ≤ _ := coeff_pow_le hL₁ (by linarith only [hc]) (by decide)
  have hparent : L^3 ≤ cutoff n L := by
    apply (le_div_iff₀ (pow_pos hL₀ _)).mpr
    rw [← pow_add]; exact (pow_le_pow_right₀ hL₁ (show 3+12 ≤ 24 by decide)).trans h24
  have hR : (load L:ℝ) ≤ L^61 := calc
    _ = 2*(⌈L^60⌉₊:ℝ) := by simp [load,listCap]
    _ ≤ 4*L^60 := by linarith only [(Nat.ceil_lt_add_one (pow_nonneg hL₀.le 60)).le,one_le_pow₀ (n := 60) hL₁]
    _ ≤ _ := coeff_pow_le hL₁ (by linarith only [h100]) (by decide)
  have hRlo : 0 < load L := Nat.mul_pos (by decide) (Nat.ceil_pos.mpr (pow_pos hL₀ _))
  have hs : (1:ℝ) ≤ s := (one_le_pow₀ hL₁).trans hlo
  have hRn : load L ≤ n := by
    have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact_mod_cast calc (load L : ℝ) ≤ L^61 := hR
                        _ ≤ (s:ℝ) := (pow_le_pow_right₀ hL₁ (show 61 ≤ 3000 by decide)).trans hlo
                        _ ≤ (s:ℝ)^20 := le_self_pow₀ hs (by decide)
                        _ ≤ _ := hhi.trans (Real.rpow_le_self_of_one_le hn₁ (by norm_num))
  have heq : eps L = 1/(100*L^50) := by rw [eps,kappa,div_div,mul_comm]
  have he : 0 < eps L := by rw [heq]; positivity
  have he₁ : eps L ≤ 1/100 := by
    rw [heq]; apply one_div_le_one_div_of_le (by norm_num)
    linarith only [one_le_pow₀ (n := 50) hL₁]
  obtain ⟨hu,hv⟩ := cut_budgets hc (by positivity : 0 < 100*L^50) hm (Nat.cast_nonneg _)
    (coeff_pow_le hL₁ h100 (show 50 < 51 by decide)) hm' hR hlo
  rw [← heq] at hu hv
  exact ⟨hn₂,by linarith only [h100],by exact_mod_cast (show (2:ℝ) ≤ colors L by linarith only [hmlo,hL₁]),
    by linarith only [hmlo,hL₀],hparent,hmean,hRlo,hRn,he,he₁,by linarith only [hs],hu,hv⟩

end
end EG.Parent
