import Submission.Basic

/-!
# Finite Fourier approximation of an interval

Sample the indicator on the grid `r/n - 1/2` and smooth it with a Fejér kernel.
A kernel of length `⌈n/2⌉` keeps the nonzero frequencies away from multiples of `n`.
-/

noncomputable section
namespace E821
open Finset Real
open scoped ComplexConjugate

namespace Approx

def D (k : ℕ) (t : ℝ) : ℂ := ∑ j ∈ range k, e (j * t)

lemma D_mul (k : ℕ) (t : ℝ) : D k t * (e t - 1) = e (k * t) - 1 := by
  simp only [D, e_nat_mul, geom_sum_mul]

/-- A lower bound for the chord when the argument is separated from `0` and `±1`. -/
lemma chord {t δ : ℝ} (hδ : 0 < δ) (h₀ : δ ≤ |t|) (h₁ : |t| ≤ 1 - δ) :
    2 * δ ≤ ‖e t - 1‖ := by
  have hs (y : ℝ) (hy : δ ≤ y) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1/2) :
      δ ≤ Real.sin (π * y) := by
    have h := Real.le_sin_mul (x := 2*y) (by linarith) (by linarith)
    rw [show π / 2 * (2*y) = π * y by ring] at h
    linarith
  have ht : δ ≤ Real.sin (π * |t|) := by
    by_cases h : |t| ≤ 1/2
    · exact hs _ h₀ (abs_nonneg _) h
    · rw [← Real.sin_pi_sub, ← mul_one_sub]
      exact hs _ (by linarith) (by linarith [abs_nonneg t]) (by linarith)
  have hn : ‖e t - 1‖ = ‖e |t| - 1‖ := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, e_neg, ← map_one (conj : ℂ →+* ℂ), ← map_sub, Complex.norm_conj, map_one]
  rw [hn, e, Real.fourierChar_apply, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * π * |t| / 2 = π * |t| by ring, Real.norm_eq_abs]
  exact le_trans (by linarith) (le_abs_self _)

lemma norm_D_le (k : ℕ) {t δ : ℝ} (hδ : 0 < δ) (h₀ : δ ≤ |t|) (h₁ : |t| ≤ 1 - δ) :
    ‖D k t‖ ≤ 1 / δ := by
  have h : ‖D k t‖ * (2 * δ) ≤ 1 + 1 := by
    calc
      _ ≤ ‖D k t‖ * ‖e t - 1‖ := mul_le_mul_of_nonneg_left (chord hδ h₀ h₁) (norm_nonneg _)
      _ = ‖e (k * t) - 1‖ := by rw [← norm_mul, D_mul]
      _ ≤ _ := by simpa only [norm_e, norm_one] using norm_sub_le (e (k * t)) 1
  rw [le_div_iff₀ hδ]
  linarith

def diff (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

def mult (k : ℕ) (m : ℤ) : ℕ :=
  #{p ∈ range k ×ˢ range k | diff p = m}

lemma mult_zero (k : ℕ) : mult k 0 = k := by
  have h : {p ∈ range k ×ˢ range k | diff p = 0} = (range k).diag := by
    ext ⟨i,j⟩
    rw [mem_filter, mem_product, mem_diag]
    simp only [diff, mem_range]
    omega
  rw [mult, h, diag_card, card_range]

lemma mult_le (k : ℕ) (m : ℤ) : mult k m ≤ k := by
  refine le_trans ?_ (card_range k).le
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · exact fun p hp => (mem_product.mp (mem_filter.mp hp).1).1
  · rintro ⟨a,b⟩ hp ⟨i,j⟩ hq he
    have h := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    simp only [diff] at h he
    exact Prod.ext he (by dsimp; omega)

lemma mult_freq {k n : ℕ} {m : ℤ} (hk : 2*k ≤ n+1) (hm : mult k m ≠ 0) :
    2 * |(m : ℝ)| ≤ n := by
  obtain ⟨⟨i,j⟩, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hm)
  rw [mem_filter, mem_product] at hp
  simp only [mem_range, diff] at hp
  have : 2 * |m| ≤ (n : ℤ) := by rw [abs_eq_max_neg]; omega
  exact_mod_cast this

def kernel (k : ℕ) (t : ℝ) : ℂ := D k t * conj (D k t)

lemma kernel_expand {k n : ℕ} (hk : k ≤ n) (t : ℝ) :
    kernel k t = ∑ m ∈ Icc (-(n : ℤ)) (n : ℤ), (mult k m : ℂ) * e (m * t) := by
  have hd (p : ℕ × ℕ) (hp : p ∈ range k ×ˢ range k) : diff p ∈ Icc (-(n : ℤ)) (n : ℤ) := by
    simp only [mem_product, mem_range] at hp
    rw [mem_Icc, diff]
    omega
  have h := sum_fiberwise_of_maps_to' hd (fun m : ℤ => e (m * t))
  simp only [sum_const, nsmul_eq_mul, sum_product] at h
  unfold mult
  rw [h, kernel, D, map_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [diff, Int.cast_sub, Int.cast_natCast, sub_mul, e_sub]

def grid (n r : ℕ) : ℝ := (r : ℝ) / n - 1/2

def weight (n k : ℕ) (x : ℝ) (r : ℕ) : ℂ :=
  kernel k (x - grid n r) / ((n : ℂ) * k)

def coeff (n k : ℕ) (s : Finset ℕ) (m : ℤ) : ℂ :=
  (mult k m : ℂ) * (∑ r ∈ s, e (-(m : ℝ) * grid n r)) / ((n : ℂ) * k)

lemma expansion {k n : ℕ} (hk : k ≤ n) (s : Finset ℕ) (x : ℝ) :
    (∑ m ∈ Icc (-(n : ℤ)) (n : ℤ), coeff n k s m * e (m * x)) =
      ∑ r ∈ s, weight n k x r := by
  simp only [coeff, weight, kernel_expand hk, div_mul_eq_mul_div, ← sum_div, mul_sum, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun r _ => sum_congr rfl fun m _ => ?_
  rw [mul_assoc, ← e_add]
  congr 2
  ring

lemma grid_sum (n u : ℕ) (m : ℤ) :
    (∑ r ∈ range u, e (-(m : ℝ) * grid n r)) = D u (-(m : ℝ) / n) * e (m / 2) := by
  rw [D, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [← e_add, grid]
  congr 1
  ring

lemma freq_bounds {k n : ℕ} {m : ℤ} (hn : 0 < n) (hk : 2*k ≤ n+1)
    (hm : m ≠ 0) (hw : mult k m ≠ 0) :
    0 < |-(m : ℝ) / n| ∧ |-(m : ℝ) / n| ≤ 1 - |-(m : ℝ) / n| := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hm' : 1 ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hf : |(m : ℝ)| / n ≤ 1/2 := by
    rw [div_le_iff₀ hn']
    linarith [mult_freq hk hw]
  rw [abs_div, abs_neg, abs_of_pos hn']
  exact ⟨div_pos (by linarith) hn', by linarith⟩

lemma total_weight {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : 2*k ≤ n+1)
    (x : ℝ) : (∑ r ∈ range n, weight n k x r) = 1 := by
  rw [← expansion (by omega : k ≤ n), sum_eq_single_of_mem 0 (by simp)]
  · simp [coeff, mult_zero, mul_comm, hk.ne', hn.ne']
  · intro m _ hm
    by_cases hw : mult k m = 0
    · simp [coeff, hw]
    obtain ⟨hpos, hle⟩ := freq_bounds hn hkn hm hw
    have hne : e (-(m : ℝ) / n) - 1 ≠ 0 := norm_pos_iff.mp
      (lt_of_lt_of_le (by positivity) (chord hpos le_rfl hle))
    have hD : D n (-(m : ℝ) / n) = 0 := by
      apply (mul_eq_zero.mp (show D n (-(m : ℝ) / n) * (e (-(m : ℝ) / n) - 1) = 0 from ?_)).resolve_right hne
      rw [D_mul, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
      simp
    simp only [coeff, grid_sum, hD, zero_mul, mul_zero, zero_div]

lemma weight_le {k n : ℕ} {ρ x : ℝ} {r : ℕ} (hn : 0 < n) (hkn : n ≤ 2*k)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/10) (hx : -1/3 ≤ x) (hx' : x ≤ 1/3)
    (hr : r ∈ range n) (hd : ρ ≤ |x - grid n r|) :
    ‖weight n k x r‖ ≤ 10 / ((n : ℝ)^2 * ρ^2) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkn' : (n : ℝ) ≤ 2*k := by exact_mod_cast hkn
  have hg : |x - grid n r| ≤ 1 - ρ := by
    have h : (r : ℝ) / n ≤ 1 := (div_le_one hn').2 (by exact_mod_cast (mem_range.mp hr).le)
    have h' : 0 ≤ (r : ℝ) / n := by positivity
    rw [grid, abs_le]
    constructor <;> linarith
  rw [weight, kernel, norm_div, norm_mul, norm_mul, Complex.norm_conj,
    Complex.norm_natCast, Complex.norm_natCast, ← sq]
  calc
    _ ≤ (1 / ρ)^2 / ((n : ℝ) * k) := by gcongr; exact norm_D_le k hρ hd hg
    _ ≤ _ := by field_simp; linarith

lemma coeff_le {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (s : Finset ℕ) (m : ℤ) :
    ‖coeff n k s m‖ ≤ ‖∑ r ∈ s, e (-(m : ℝ) * grid n r)‖ / n := by
  rw [coeff, norm_div, norm_mul, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast, Complex.norm_natCast]
  calc
    _ ≤ (k : ℝ) * ‖∑ r ∈ s, e (-(m : ℝ) * grid n r)‖ / (n*k) := by
      gcongr
      exact mult_le k m
    _ = _ := by field_simp

lemma coeff_card {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (s : Finset ℕ) (m : ℤ) :
    ‖coeff n k s m‖ ≤ (s.card : ℝ) / n := by
  refine (coeff_le hn hk s m).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa using norm_sum_le s (fun r => e (-(m : ℝ) * grid n r))

/-- On consecutive grid points, each coefficient is controlled by geometric sums. -/
lemma coeff_decay {n k u v : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : 2*k ≤ n+1)
    (huv : u ≤ v) (hs : Ico u v ⊆ range n) (m : ℤ) :
    ‖coeff n k (Ico u v) m‖ ≤ 4 / (1 + |(m : ℝ)|) := by
  have hn' : 0 < (n : ℝ) := by positivity
  by_cases hm : m = 0
  · subst m
    refine (coeff_card hn hk _ _).trans ?_
    have hc : (#(Ico u v) : ℝ) ≤ n := by exact_mod_cast (card_le_card hs).trans_eq (card_range n)
    rw [Int.cast_zero, abs_zero, add_zero, div_one, div_le_iff₀ hn']
    linarith
  by_cases hw : mult k m = 0
  · simp only [coeff, hw, Nat.cast_zero, zero_mul, zero_div, norm_zero]
    positivity
  obtain ⟨hpos, hle⟩ := freq_bounds hn hkn hm hw
  have hsum : ‖∑ r ∈ Ico u v, e (-(m : ℝ) * grid n r)‖ ≤ 2 / |-(m : ℝ) / n| := by
    rw [sum_Ico_eq_sub _ huv, grid_sum, grid_sum]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_e, mul_one, mul_one, show (2 : ℝ) = 1+1 by norm_num, add_div]
    exact add_le_add (norm_D_le v hpos le_rfl hle) (norm_D_le u hpos le_rfl hle)
  have hm' : 1 ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  calc
    _ ≤ _ := coeff_le hn hk _ _
    _ ≤ (2 / |-(m : ℝ) / n|) / n := div_le_div_of_nonneg_right hsum hn'.le
    _ = 2 / |(m : ℝ)| := by rw [abs_div, abs_neg, abs_of_pos hn']; field_simp
    _ ≤ _ := by rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith

lemma grid_interval {a b : ℝ} {n : ℕ} (hn : 0 < n) (ha : -1/3 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1/3) :
    ∃ u v : ℕ, u ≤ v ∧ Ico u v ⊆ range n ∧
      (∀ r, r ∈ Ico u v ↔ a ≤ grid n r ∧ grid n r ≤ b) ∧
      (#(Ico u v) : ℝ) ≤ (b-a)*n + 2 := by
  have hn' : 0 < (n : ℝ) := by positivity
  have h₀ : 0 ≤ (b+1/2)*n := mul_nonneg (by linarith) hn'.le
  let u := ⌈(a+1/2)*n⌉₊
  let v := ⌊(b+1/2)*n⌋₊ + 1
  have huv : u ≤ v :=
    (Nat.ceil_mono (mul_le_mul_of_nonneg_right (add_le_add_left hab _) hn'.le)).trans
      (Nat.ceil_le_floor_add_one _)
  have hv : v ≤ n := Nat.succ_le_of_lt ((Nat.floor_lt h₀).mpr (by nlinarith))
  refine ⟨u, v, huv, fun r hr => mem_range.mpr ((mem_Ico.mp hr).2.trans_le hv), ?_, ?_⟩
  · intro r
    dsimp [u,v,grid]
    rw [mem_Ico, Nat.ceil_le, Nat.lt_succ_iff, Nat.le_floor_iff h₀, le_sub_iff_add_le,
      sub_le_iff_le_add, le_div_iff₀ hn', div_le_iff₀ hn']
  · rw [Nat.card_Ico, Nat.cast_sub huv]
    dsimp [u,v]
    push_cast
    linarith [Nat.floor_le h₀, Nat.le_ceil ((a+1/2)*n)]

lemma tail {ρ x : ℝ} {n k : ℕ} (hn : 0 < n) (hkn : n ≤ 2*k) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1/10) (hx : -1/3 ≤ x) (hx' : x ≤ 1/3) {s : Finset ℕ} (hs : s ⊆ range n)
    (hd : ∀ r ∈ s, ρ ≤ |x - grid n r|) :
    ‖∑ r ∈ s, weight n k x r‖ ≤ 10 / ((n : ℝ) * ρ^2) := by
  have hc : s.card ≤ n := (card_le_card hs).trans_eq (card_range n)
  calc
    _ ≤ ∑ _r ∈ s, (10 / ((n : ℝ)^2 * ρ^2)) := norm_sum_le_of_le _ fun r hr =>
      weight_le hn hkn hρ hρ' hx hx' (hs hr) (hd r hr)
    _ ≤ (n : ℝ) * (10 / ((n : ℝ)^2 * ρ^2)) := by rw [sum_const, nsmul_eq_mul]; gcongr
    _ = _ := by field_simp

lemma separated {x y a b ρ : ℝ} (hρ : 0 < ρ) (hxa : ρ ≤ |x-a|) (hxb : ρ ≤ |x-b|)
    (hy : ¬ ((a ≤ x ∧ x ≤ b) ↔ (a ≤ y ∧ y ≤ b))) : ρ ≤ |x - y| := by
  rw [le_abs] at hxa hxb ⊢
  grind

end Approx

open Approx in
/-- Finite Fourier approximation of `[a,b]`, valid away from its two endpoints. -/
theorem fourier_approx (a b ρ : ℝ) (ha : -1/3 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/10) (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℤ → ℂ, (∀ m, ‖C m‖ ≤ b-a + 2/(n : ℝ)) ∧
      (∀ m, ‖C m‖ ≤ 4/(1+|(m : ℝ)|)) ∧
      (∀ x : ℝ, -1/3 ≤ x → x ≤ 1/3 → ρ ≤ |x-a| → ρ ≤ |x-b| →
        ‖(∑ m ∈ Icc (-(n : ℤ)) (n : ℤ), C m * e ((m : ℝ)*x)) -
          (if a ≤ x ∧ x ≤ b then 1 else 0)‖ ≤ 10/((n : ℝ)*ρ^2)) := by
  have hn₀ : 0 < n := by omega
  let k := (n+1)/2
  have hk : 0 < k := by dsimp [k]; omega
  have hk₁ : n ≤ 2*k := by dsimp [k]; omega
  have hk₂ : 2*k ≤ n+1 := by dsimp [k]; omega
  obtain ⟨u, v, huv, hs, hi, hc⟩ := grid_interval hn₀ ha hab hb
  refine ⟨coeff n k (Ico u v), ?_, coeff_decay hn₀ hk hk₂ huv hs, ?_⟩
  · intro m
    refine (coeff_card hn₀ hk _ m).trans ?_
    rw [div_le_iff₀ (by positivity : 0 < (n : ℝ)), add_mul, div_mul_cancel₀ _ (by positivity)]
    exact hc
  · intro x hx hx' hxa hxb
    rw [expansion (by omega : k ≤ n)]
    by_cases h : a ≤ x ∧ x ≤ b
    · rw [if_pos h, ← total_weight hn₀ hk hk₂ x, norm_sub_rev, ← sum_sdiff_eq_sub hs]
      refine tail hn₀ hk₁ hρ hρ' hx hx' sdiff_subset fun r hr => ?_
      exact separated hρ hxa hxb fun he => (mem_sdiff.mp hr).2 ((hi r).mpr (he.mp h))
    · rw [if_neg h, sub_zero]
      refine tail hn₀ hk₁ hρ hρ' hx hx' hs fun r hr => ?_
      exact separated hρ hxa hxb fun he => h (he.mpr ((hi r).mp hr))

end E821
