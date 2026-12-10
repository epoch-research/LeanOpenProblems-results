import FormalConjecturesUtil

/-! # Numerical choices for all local slots of a given rank

The parameters are chosen *prior* to the individual prime moduli in that rank;
constants depending only on the rank can therefore be absorbed in the prime-size threshold.
-/

namespace Erdos66.RankBudget
open Real Finset

/-- Natural-number padding for neighboring epochs. -/
def wide (k : ℕ) : ℕ := k+16
/-- This upper-bounds any single graph-fiber weight in the near range. -/
irreducible_def wMax (k : ℕ) : ℕ := 64^(wide k)^2
/-- Parameter paying for the exponential moment of the maximum weight, the digit
count, tolerances, and all numerical constants in our estimates. -/
noncomputable irreducible_def core (k : ℕ) : ℕ :=
  ⌈10^6 * exp (wMax k : ℕ) * (wide k : ℝ)^24⌉₊ + 1
noncomputable def K (k : ℕ) : ℕ := core k ^ 12
noncomputable def H (k : ℕ) : ℕ := core k
noncomputable def m (k : ℕ) : ℕ := core k ^ 8
noncomputable def eps (r : ℕ) : ℝ := (1 / (r+1 : ℝ)^8)

@[simp] theorem core_pos (k : ℕ) : 0 < core k := by rw [core_def]; exact Nat.zero_lt_succ _
@[simp] theorem K_pos (k : ℕ) : 0 < K k := Nat.pow_pos (core_pos _)
@[simp] theorem H_pos (k : ℕ) : 0 < H k := core_pos _
@[simp] theorem m_pos (k : ℕ) : 0 < m k := Nat.pow_pos (core_pos _)
@[simp] theorem eps_pos (r : ℕ) : 0 < eps r := by unfold eps; positivity

theorem large_core (k : ℕ) : 10^6 * exp (wMax k : ℕ) * (wide k : ℝ)^24 ≤ core k := by
  rw [core_def]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

private theorem one_core (k : ℕ) : 1 ≤ (core k : ℝ) := by exact_mod_cast core_pos k

theorem monotone_core : Monotone core := by
  intro i j hij
  simp only [core_def]
  apply Nat.succ_le_succ
  apply Nat.ceil_mono
  have hw : wide i ≤ wide j := Nat.add_le_add_right hij _
  have hW : wMax i ≤ wMax j := by rw [wMax_def, wMax_def]; exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hw _)
  gcongr

/-- Generic normalized budget: all factors independently under a power of the padded rank,
and all edge MGF factors with exponent up to the padded weight, cost `o(1)`. -/
theorem pay {k r : ℕ} (hr : r ≤ k+4) {C V W : ℝ}
    (hC : C ≤ 10^6) (hV : 0 ≤ V) (hV' : V ≤ (r+1:ℝ)^4)
    (hW : W ≤ wMax k) : C * exp W * V / core k ≤ eps r := by
  have hwide : (r+1:ℝ) ≤ wide k := by exact_mod_cast (show r+1 ≤ wide k by unfold wide; omega)
  have hbase : (1:ℝ) ≤ wide k := by exact_mod_cast (show 1 ≤ wide k by unfold wide; omega)
  rw [eps, div_le_div_iff₀ (by exact_mod_cast core_pos k) (by positivity), one_mul]
  calc C * exp W * V * (r+1)^8 ≤ 10^6 * exp (wMax k : ℕ) * (r+1)^4 * (r+1)^8 := by
         gcongr
       _ = 10^6 * exp (wMax k : ℕ) * (r+1)^12 := by ring
       _ ≤ 10^6 * exp (wMax k : ℕ) * (wide k : ℝ)^12 := by gcongr
       _ ≤ 10^6 * exp (wMax k : ℕ) * (wide k : ℝ)^24 := by
         gcongr; norm_num
       _ ≤ _ := large_core k

/-- `K^(3/4)` with the prime-slot label-count chosen here. -/
theorem K_three_quarters (k : ℕ) : (K k:ℝ)^(3/4:ℝ) = (core k:ℝ)^9 := by
  rw [K, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
  norm_num

def nearWeight (r : ℕ) : ℕ := 2^(r^2)

theorem nearWeight_le {k r : ℕ} (hr : r ≤ k+4) : nearWeight r ≤ wMax k := by
  have hwr : r ≤ wide k := by unfold wide; omega
  rw [nearWeight,wMax_def]; gcongr <;> norm_num

/-- The full unmarked slot error per `K*H` is small compared to inverse powers of the rank,
including the harmless number-of-slots factor `V`. -/
theorem normal_budget {r k : ℕ} (hr : r ≤ k+4) {V : ℝ} (hV : 0 ≤ V) (hV' : V ≤ (r+1:ℝ)^4) :
    V * ((4*(K k : ℝ) + 10*(H k : ℝ)*(K k : ℝ)^(3/4:ℝ)) / ((H k:ℝ)*(K k:ℝ))) ≤ eps r := by
  have h := pay hr (C := 14) (by norm_num) hV hV' (W := 0) (by positivity)
  rw [exp_zero, mul_one] at h
  rw [K_three_quarters, H,K, Nat.cast_pow]
  refine le_trans ?_ h
  field_simp
  have hc := one_core k
  nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) hc) hV]

/-- Upper-tail cost of all ambiguous chart pairs, inclusive of a full MGF factor
`exp W` up to `nearWeight r`. -/
theorem mark_budget {r k : ℕ} (hr : r ≤ k+4) {V W : ℝ}
    (hV : 0 ≤ V) (hV' : V ≤ (r+1:ℝ)^4) (hW : W ≤ nearWeight r) :
    V * exp W * (32 * ((m k : ℝ)+1) / K k) ≤ eps r := by
  have hw' : W ≤ wMax k := hW.trans (by exact_mod_cast nearWeight_le hr)
  have h := pay hr (C := 64) (by norm_num) hV hV' hw'
  refine le_trans ?_ h
  unfold m K; push_cast
  have hm : (1:ℝ) ≤ (core k:ℝ)^8 := one_le_pow₀ (one_core k)
  have hp : (core k:ℝ)^8 ≤ (core k:ℝ)^11 := pow_le_pow_right₀ (one_core k) (by norm_num)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hm hV, mul_le_mul_of_nonneg_right hp hV]

/-- Entropy of an entire marked or unmarked local list, after the finite constants in
its palette have been absorbed into the large prime. -/
theorem entropy_budget {r k : ℕ} (hr : r ≤ k+4) {V A : ℝ}
    (hV : 0 ≤ V) (hV' : V ≤ (r+1:ℝ)^4) (hA : A ≤ 10^6) :
    V * (A*((K k:ℝ)*(H k:ℝ))/(m k:ℝ)^2) ≤ eps r := by
  have h := pay hr (C := (10^6:ℝ)) le_rfl hV hV' (W := 0) (by positivity)
  rw [exp_zero, mul_one] at h
  calc _ ≤ V * ((10^6:ℝ)*((K k:ℝ)*(H k:ℝ))/(m k:ℝ)^2) := by gcongr
       _ ≤ _ := le_trans ?_ h
  unfold K H m; push_cast
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) (one_core k)) hV]

open Filter

/-- At each fixed rank, all implicit constants in the number-field palette can be paid
for by taking the characteristic sufficiently large. The resulting entropy estimate is
uniform in every neighboring epoch and every local row and color alphabet. -/
theorem profile_eventually (k : ℕ) (C : ℝ) : ∀ᶠ p : ℕ in atTop,
    ∀ r : ℕ, r ≤ k+4 → ∀ R A : ℕ, R ≤ 32*(K k * H k) →
        (A:ℝ) ≤ C * (p:ℝ)^(16/(m k:ℝ)^2) →
        (r+1:ℝ)^2 * log (((1+2*A^2)^(2*R) : ℕ) : ℝ) ≤ eps r * log p := by
  let u := (1 : ℝ) / (m k:ℝ)^2
  have hu : 0 < u := one_div_pos.mpr (pow_pos (by exact_mod_cast m_pos k) _)
  have hc : Tendsto (fun p : ℕ ↦ (p:ℝ)^u) atTop atTop :=
    (tendsto_rpow_atTop hu).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [tendsto_atTop.mp hc (max C 3), eventually_ge_atTop (1:ℕ)] with p hbig hp
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by positivity
  intro r hr R A hR hA
  have ha : (A:ℝ) ≤ (p:ℝ)^(17*u) := by
    rw [show 17*u=u+(16/(m k:ℝ)^2) by dsimp [u]; ring, Real.rpow_add hp0]
    exact hA.trans (by gcongr; exact (le_max_left C 3).trans hbig)
  have hb : 1 + 2 * (A:ℝ)^2 ≤ (p:ℝ)^(35*u) := by
    rw [show 35*u=u+(17*u)*((2:ℕ):ℝ) by norm_num; ring, Real.rpow_add hp0,
      Real.rpow_mul_natCast hp0.le]
    have hq : (1:ℝ) ≤ (p:ℝ)^(17*u) := Real.one_le_rpow hp' (by positivity)
    have hq2 := one_le_pow₀ (n:=2) hq
    have h3 := (le_max_right C 3).trans hbig
    calc 1 + 2*(A:ℝ)^2 ≤ 3 * ((p:ℝ)^(17*u))^2 := by
           nlinarith [pow_le_pow_left₀ (by positivity) ha 2]
         _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have hud : log (1 + 2 * (A:ℝ)^2) ≤ 35*u*log p := by
    rw [← Real.log_rpow hp0]
    exact Real.log_le_log (by positivity) hb
  have hcd : (R:ℝ) ≤ 32*((K k:ℝ)*(H k:ℝ)) := by exact_mod_cast hR
  have hfin := entropy_budget hr (V:=(r+1:ℝ)^2) (by positivity)
    (pow_le_pow_right₀ (show (1:ℝ) ≤ r+1 by linarith [Nat.cast_nonneg (α:=ℝ) r]) (show (2:ℕ) ≤ 4 by decide))
    (A := 2240) (by norm_num)
  push_cast
  rw [Real.log_pow]
  calc _ ≤ (r+1:ℝ)^2*((2*(32*((K k:ℝ)*(H k:ℝ))))*(35*u*log p)) := by
         gcongr
         · exact Real.log_nonneg (by nlinarith [sq_nonneg (A:ℝ)])
         · push_cast; linarith
       _ = ((r+1:ℝ)^2 * (2240*((K k:ℝ)*(H k:ℝ))/(m k:ℝ)^2)) * log p := by dsimp [u]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hfin (Real.log_nonneg hp')

end Erdos66.RankBudget
