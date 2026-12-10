import Submission.E713.PrismCutDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Uniform scales under the degree hypothesis. Rounding `D/s` up further
to `n^.18` is harmless: the square-root term still costs at most `n^.26`. -/
noncomputable section
open Filter Topology
namespace Erdos713Partial.Prism.PPN

def pages (n : ℕ) := ⌈(n:ℝ)^(1/3 : ℝ)⌉₊
def factor (n : ℕ) := ⌈(n:ℝ)^(18/100 : ℝ)⌉₊
abbrev limit (n : ℕ) := 254000000 * factor n

lemma pages_lower (n : ℕ) : (n:ℝ)^(1/3 : ℝ) ≤ pages n := Nat.le_ceil _
lemma pages_upper {n : ℕ} (hn : 1 ≤ n) : (pages n : ℝ) ≤ 2*(n:ℝ)^(1/3 : ℝ) := by
  apply Nat.ceil_le_two_mul
  have h := Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by norm_num : (0:ℝ) ≤ 1/3)
  linarith

lemma factor_pos {n : ℕ} (hn : 1 ≤ n) : 0 < factor n :=
  Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _)

lemma degree_fits {n D : ℕ} (hn : 1 ≤ n) (thin : (D:ℝ) ≤ (n:ℝ)^(1/2+1/100 : ℝ)) :
    D ≤ factor n * pages n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h : (D:ℝ) ≤ (factor n:ℝ)*pages n := calc
    _ ≤ _ := thin
    _ ≤ (n:ℝ)^(18/100+1/3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
    _ = _ := Real.rpow_add hp _ _
    _ ≤ _ := mul_le_mul (Nat.le_ceil ((n:ℝ)^(18/100 : ℝ))) (pages_lower n) (by positivity) (by positivity)
  exact_mod_cast h

private theorem estimate {x l s k : ℝ} (hx : 1 ≤ x) (hl : 0 ≤ l) (hs : 0 ≤ s) (hk : 0 ≤ k)
    (h₁ : l ≤ k*x^(18/100 : ℝ)) (h₂ : s ≤ k*x^(1/3 : ℝ)) :
    x*(l+s) + x^(3/2+1/32 : ℝ)*Real.sqrt (l*(l+l+s)) ≤ 4*k*x^(9/5 : ℝ) := by
  have hp : 0 < x := by linarith
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (18/100 : ℝ) ≤ 1/3)) hk)
  have prod : x^(18/100 : ℝ) * x^(1/3 : ℝ) ≤ (x^(26/100 : ℝ))^2 := by
    rw [← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have root : Real.sqrt (l*(l+l+s)) ≤ 2*k*x^(26/100 : ℝ) := by
    apply Real.sqrt_le_iff.mpr; refine ⟨by positivity,?_⟩
    calc
      _ ≤ (k*x^(18/100 : ℝ)) * (3*k*x^(1/3 : ℝ)) :=
        mul_le_mul h₁ (by linarith) (by positivity) (by positivity)
      _ = (3*k^2) * (x^(18/100 : ℝ)*x^(1/3 : ℝ)) := by ring
      _ ≤ (3*k^2) * (x^(26/100 : ℝ))^2 := mul_le_mul_of_nonneg_left prod (by positivity)
      _ ≤ _ := by nlinarith only [sq_nonneg (k*x^(26/100 : ℝ))]
  have lin : x*x^(1/3 : ℝ) ≤ x^(9/5 : ℝ) := calc
    _ = x^(1+1/3 : ℝ) := by rw [Real.rpow_add hp,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have quad : x^(3/2+1/32 : ℝ)*x^(26/100 : ℝ) ≤ x^(9/5 : ℝ) := by
    rw [← Real.rpow_add hp]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  calc
    _ ≤ x*(2*k*x^(1/3 : ℝ)) + x^(3/2+1/32 : ℝ)*(2*k*x^(26/100 : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left (by linarith) hp.le) (mul_le_mul_of_nonneg_left root (by positivity))
    _ = 2*k*(x*x^(1/3 : ℝ)) + 2*k*(x^(3/2+1/32 : ℝ)*x^(26/100 : ℝ)) := by ring
    _ ≤ 2*k*x^(9/5 : ℝ) + 2*k*x^(9/5 : ℝ) := by gcongr
    _ = _ := by ring

lemma paired_scale {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)*((limit n:ℝ)+pages n) + (n:ℝ)^(3/2+1/32 : ℝ)*Real.sqrt
        ((limit n:ℝ)*(limit n+limit n+pages n : ℝ)) ≤ 4000000000*(n:ℝ)^(9/5 : ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [show (4000000000:ℝ) = 4*1000000000 by norm_num]
  apply estimate (l := (limit n : ℝ)) (s := (pages n : ℝ)) (k := 1000000000) hn' (by positivity) (by positivity) (by norm_num)
  · have h := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 18/100)
    have hf : (factor n:ℝ) ≤ 2 * (n:ℝ)^(18/100 : ℝ) := Nat.ceil_le_two_mul (by linarith)
    simp only [limit,Nat.cast_mul,Nat.cast_ofNat]; linarith
  · exact (pages_upper hn).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

lemma eventually_pages : ∀ᶠ n : ℕ in atTop, 4 ≤ pages n := by
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)^(1/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (4 : ℝ))] with n hn
  exact_mod_cast hn.trans (pages_lower n)

end Erdos713Partial.Prism.PPN
