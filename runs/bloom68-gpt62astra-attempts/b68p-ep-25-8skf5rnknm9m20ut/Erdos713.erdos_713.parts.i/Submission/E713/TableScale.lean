import Submission.E713.TableAmbiguity

/-! # Moving cutoffs and quadratically small budgets -/
namespace E713.Table
open Filter SimpleGraph Shadow
open scoped Classical
noncomputable section

def PowerSave (f : ℕ → ℕ) := ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n:ℝ)^(2-a)

lemma pow_grows {a : ℝ} (ha : 0 < a) (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ (n:ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
lemma scale_le (c : ℝ) {a b : ℝ} (h : a < b) : ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^a ≤ (n:ℝ)^b := by
  filter_upwards [eventually_gt_atTop 0,pow_grows (sub_pos.mpr h) c] with n hn hc
  calc _ ≤ (n:ℝ)^(b-a)*(n:ℝ)^a := by gcongr
       _ = (n:ℝ)^b := by rw [← Real.rpow_add (by positivity)]; ring_nf

lemma PowerSave.mono {f g : ℕ → ℕ} (h : PowerSave f) (le : ∀ᶠ n in atTop, g n ≤ f n) : PowerSave g := by
  obtain ⟨a,ha,hh⟩ := h; refine ⟨a,ha,?_⟩; filter_upwards [hh,le] with n x y; exact le_trans (by exact_mod_cast y) x
lemma PowerSave.add {f g : ℕ → ℕ} (h : PowerSave f) (k : PowerSave g) : PowerSave fun n ↦ f n + g n := by
  obtain ⟨a,ha,hh⟩ := h; obtain ⟨b,hb,kk⟩ := k
  let c := min a b; have hc : 0 < c := lt_min ha hb
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hh,kk,scale_le 2 (by linarith : 2-c < 2-c/2)] with n hn h1 h2 h3
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hf := h1.trans (Real.rpow_le_rpow_of_exponent_le hN (sub_le_sub_left (min_le_left a b) 2))
  have hg := h2.trans (Real.rpow_le_rpow_of_exponent_le hN (sub_le_sub_left (min_le_right a b) 2))
  change _ ≤ (n:ℝ)^(2-c/2); push_cast; dsimp [c] at h3; linarith only [hf,hg,h3]
lemma PowerSave.small {f : ℕ → ℕ} (h : PowerSave f) : Small 2 f := by
  obtain ⟨a,ha,hh⟩ := h; intro ε hε
  filter_upwards [eventually_gt_atTop 0,hh,pow_grows ha ε⁻¹] with n hn h hc
  have hN : 0 < (n:ℝ) := by positivity
  have he : 1 ≤ ε*(n:ℝ)^a := by
    calc 1 = ε*ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
         _ ≤ _ := by gcongr
  apply h.trans; rw [Real.rpow_sub hN,Real.rpow_two,div_le_iff₀ (Real.rpow_pos_of_pos hN _)]
  nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (n:ℝ))]

lemma small_mono {f g : ℕ → ℕ} (h : Small 2 f) (hg : ∀ n, g n ≤ f n) : Small 2 g := by
  intro ε hε; filter_upwards [h ε hε] with n hn; exact le_trans (by exact_mod_cast hg n) hn
lemma small_add {f g : ℕ → ℕ} (h : Small 2 f) (k : Small 2 g) : Small 2 fun n ↦ f n + g n := by
  intro ε hε; filter_upwards [h (ε/2) (by positivity), k (ε/2) (by positivity)] with n h1 h2; push_cast; linarith
lemma small_mul (c : ℕ) {f : ℕ → ℕ} (h : Small 2 f) : Small 2 fun n ↦ c * f n := by
  intro ε hε; filter_upwards [h (ε/(c+1)) (by positivity)] with n hh
  push_cast; have hp : (0:ℝ) < c+1 := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ hp] at hh
  nlinarith only [hh,(show 0 ≤ (f n : ℝ) by positivity)]

abbrev cut (l : ℝ) (n : ℕ) := ⌈(n:ℝ)^l⌉₊
lemma cut_cap {l : ℝ} (hl : 0 < l) : ∀ᶠ n : ℕ in atTop, (cut l n : ℝ) ≤ (n:ℝ)^(2*l) := by
  filter_upwards [pow_grows hl 1,scale_le 2 (by linarith : l < 2*l)] with n h1 h2
  have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^l); change (⌈(n:ℝ)^l⌉₊ : ℝ) ≤ _; linarith

/-- A single uniform cap criterion, applicable both to fixed records at
three and the slowly increasing cap on four-set records. -/
lemma count_save {G : Hosts} (hf : Avoids G) (hd : FineDeg G) (M : (n : ℕ) → Menu (G n))
    (B : ℕ → ℕ) (hb : ∀ n a b, ((M n).out a b).card ≤ B n)
    (hc : ∀ᶠ n : ℕ in atTop, 1+(B n : ℝ) ≤ (n:ℝ)^((1:ℝ)/32)) :
    ∀ᶠ n : ℕ in atTop, ((M n).count : ℝ) ≤ (n:ℝ)^(2-(1:ℝ)/16) := by
  filter_upwards [eventually_gt_atTop 0,hc,hd (1/16) (by norm_num),pow_grows (by norm_num : 0 < (1:ℝ)/32) 2048,
    scale_le 2 (by norm_num : (1:ℝ)/2+1/16 < 5/8)] with n hn hB hdeg hcst hslack
  let N : ℝ := n; have np : 0 < N := by dsimp [N]; positivity
  have n1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ n by omega)
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let d := N^((1:ℝ)/2+1/16)
  have hd' (x : Fin n) : (G n).degree x ≤ ⌊d⌋₊ := Nat.le_floor (hdeg x)
  have dh : 1+(⌊d⌋₊ : ℝ) ≤ N^((5:ℝ)/8) := by
    have dd := Nat.floor_le (by dsimp [d]; positivity : 0 ≤ d)
    have d1 : 1 ≤ d := Real.one_le_rpow n1 (by norm_num)
    change 2*d ≤ _ at hslack; linarith
  have H := (M n).ambiguity_bound (hf n) (hb n) hd'; simp only [size,Fintype.card_fin] at H
  let P (u : ℝ) := N^u
  have pm (u v) : P u*P v=P (u+v) := (Real.rpow_add np ..).symm
  have pk (u) (k : ℕ) : (P u)^k=P (u*k) := (Real.rpow_mul_natCast np.le ..).symm
  have pd (u v) : P u/P v=P (u-v) := (Real.rpow_sub np ..).symm
  have p1 : P 1 = N := Real.rpow_one _
  have p2 : P 2 = N^2 := Real.rpow_two _
  have h4 : (((M n).count : ℝ)/N^2)^4 ≤ (P (-1/16))^4 := by
    apply H.trans
    calc _ ≤ P (1/32) * (P (1/32))^3 * P (5/8) / N := by gcongr
         _ = _ := by rw [pk,pm,pm,← p1,pd,pk]; norm_num
  have hh := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Real.rpow_nonneg np.le _) h4
  apply ((div_le_iff₀ (by positivity : 0 < N^2)).mp hh).trans_eq
  rw [← p2,pm]; norm_num [P,N]

end
end E713.Table
