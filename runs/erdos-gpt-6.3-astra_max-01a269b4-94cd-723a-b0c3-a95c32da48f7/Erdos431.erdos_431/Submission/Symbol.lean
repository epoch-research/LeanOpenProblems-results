import Submission.Masks

/-!
# A finite Fourier test

The symbol is periodic on the grid. The local bound is only required on
vectors with few occupied frequencies modulo `t`. The signed-arc argument
seeks such a symbol with small third moment of the local bound.
-/
namespace Erdos431
open Finset Real
noncomputable section
variable {t N z r : ℕ} {U V : Finset ℕ} {ρ : ℝ} {h : ℕ → ℂ} {e : ℕ → ℝ}

def Sparse (t z : ℕ) (W : Finset ℕ) (F : ℕ → ℂ) :=
  (#(residues W t):ℝ) ≤ (2/3)^(z^2) * t ∧
    ∃ c : ℕ → ℂ, ∀ j : ℕ, F j = ∑ w ∈ W, c w * (root t ^ w)^j

def power (t : ℕ) (F : ℕ → ℂ) := √(∑ j ∈ range t, ‖F j‖^2)

structure Symbol (r t z N : ℕ) (U V : Finset ℕ) (ρ : ℝ) (h : ℕ → ℂ) (e : ℕ → ℝ) : Prop where
  positive : 0 < ρ
  periodic : ∀ a, h (a+N) = h a
  lower : ∀ p : ℕ, p.Prime → r^2 < p → p ≤ 2*r^4 →
    ρ * N ≤ (r:ℝ)^2 * (∑ a ∈ range N, h a * (root N ^ p)^a).re
  nonneg : ∀ a, 0 ≤ e a
  local_bound : ∀ a ∈ range N, ∀ F G : ℕ → ℂ, Sparse t z U F → Sparse t z V G →
      ‖∑ j ∈ range t, h (a + N/t*j) * F j * G j‖ ≤ e a * power t F * power t G

def wave (U : Finset ℕ) (N a : ℕ) : ℂ := expSum U N a / (√(#U:ℝ):ℂ)

theorem norm_wave (U : Finset ℕ) (N a : ℕ) : ‖wave U N a‖ = amp U N a := by
  simp [wave,amp,abs_of_nonneg (sqrt_nonneg _)]

theorem wave_period (hn : 0 < N) (U : Finset ℕ) (i : ℕ) : wave U N (i+N) = wave U N i := by
  have he (w : ℕ) : (root N ^ w) ^ N = 1 := by rw [← pow_mul,mul_comm,pow_mul,root_period hn,one_pow]
  simp [wave,expSum,trig,pow_add,he]

theorem wave_sparse (hn : 0 < N) (hd : t ∣ N) (U : Finset ℕ)
    (hu : (#(residues U t):ℝ) ≤ (2/3)^(z^2) * t) (a : ℕ) :
    Sparse t z U (fun j ↦ wave U N (a + N/t*j)) := by
  refine ⟨hu,(fun w ↦ (root N ^ w)^a / (√(#U:ℝ):ℂ)),fun j ↦ ?_⟩
  dsimp only
  rw [wave,exp_shift U hn hd,sum_div]
  exact sum_congr rfl fun w _ ↦ by ring

private theorem block_bound (t : ℕ) (F : ℕ → ℂ) :
    (power t F)^3 ≤ √t * ∑ j ∈ range t, ‖F j‖^3 := by
  have he (j : ℕ) : raise (‖F j‖^2) = ‖F j‖^3 := by
    rw [raise,sqrt_sq (norm_nonneg _)]; ring
  have hh := holder3 (range t) (fun _ ↦ 1) (fun j ↦ ‖F j‖^2)
    (fun _ ↦ zero_le_one) (fun _ ↦ sq_nonneg _)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,he] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [power,mul_pow,sq_sqrt (by positivity),← pow_mul,mul_comm (3:ℕ),pow_mul,
    sq_sqrt (by positivity)]
  exact hh

private theorem block_sum (hn : 0 < N) (U : Finset ℕ) (t : ℕ) :
    ∑ a ∈ range N, power t (fun j ↦ wave U N (a + N/t*j)) ^ 3 ≤
      √t * (t * ∑ i ∈ range N, amp U N i ^ 3) := by
  refine (sum_le_sum (s := range N) fun a _ ↦ block_bound t
    (fun j ↦ wave U N (a+N/t*j))).trans (le_of_eq ?_)
  rw [← mul_sum,sum_comm]
  have ht (i : ℕ) : ‖wave U N (i+N)‖^3 = ‖wave U N i‖^3 := by rw [wave_period hn]
  have he (j : ℕ) : (∑ a ∈ range N, ‖wave U N (a+N/t*j)‖^3) =
      ∑ a ∈ range N, ‖wave U N a‖^3 := sum_period (fun i ↦ ‖wave U N i‖^3) ht _
  simp only [he,sum_const,nsmul_eq_mul,card_range]
  simp only [norm_wave]

private theorem triple (N : ℕ) (a b c : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, 0 ≤ c i) :
    (∑ i ∈ range N, a i * b i * c i)^3 ≤
      (∑ i ∈ range N, a i ^ 3) * (∑ i ∈ range N, b i ^ 3) * ∑ i ∈ range N, c i ^ 3 := by
  have he (i : ℕ) : raise (b i * c i) = raise (b i) * raise (c i) := by
    unfold raise; rw [sqrt_mul (hb _)]; ring
  have hm := holder3 (range N) a (fun i ↦ b i * c i) ha (fun i ↦ mul_nonneg (hb _) (hc _))
  simp only [← mul_assoc,he] at hm
  rw [mul_assoc (∑ i ∈ range N, a i ^ 3)]
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun i _ ↦ pow_nonneg (ha _) _))
  simpa only [fun i ↦ raise_sq (hb i),fun i ↦ raise_sq (hc i)] using
    sum_mul_sq_le_sq_mul_sq (range N) (fun i ↦ raise (b i)) (fun i ↦ raise (c i))

def signal (U V : Finset ℕ) (N : ℕ) (h : ℕ → ℂ) :=
  ∑ i ∈ range N, h i * wave U N i * wave V N i

theorem Symbol.upper (hs : Symbol r t z N U V ρ h e) (hn : 0 < N) (ht : 0 < t) (hd : t ∣ N)
    (hu : (#(residues U t):ℝ) ≤ (2/3)^(z^2)*t)
    (hv : (#(residues V t):ℝ) ≤ (2/3)^(z^2)*t) :
    ‖signal U V N h‖^3 ≤ (∑ i ∈ range N, e i ^ 3) * (∑ i ∈ range N, amp U N i ^ 3) *
      ∑ i ∈ range N, amp V N i ^ 3 := by
  let F (i : ℕ) := h i * wave U N i * wave V N i
  let B (U : Finset ℕ) (i : ℕ) := power t (fun j ↦ wave U N (i + N/t*j))
  have hf (i : ℕ) : F (i+N) = F i := by simp only [F, hs.periodic,wave_period hn]
  have h₁ : (t:ℝ) * ‖signal U V N h‖ ≤ ∑ i ∈ range N, e i * B U i * B V i := by
    have he : (t:ℂ)*signal U V N h = ∑ i ∈ range N, ∑ j ∈ range t, F (i+N/t*j) := by
      rw [sum_comm]
      simp only [sum_period F hf,sum_const,card_range,nsmul_eq_mul]
      rfl
    have hn' := norm_sum_le (range N) (fun i ↦ ∑ j ∈ range t, F (i+N/t*j))
    rw [← he,norm_mul,Complex.norm_natCast] at hn'
    exact hn'.trans (sum_le_sum fun i hi ↦ hs.local_bound i hi _ _ (wave_sparse hn hd U hu i)
      (wave_sparse hn hd V hv i))
  have h₂ := triple N e (B U) (B V) hs.nonneg (fun _ ↦ sqrt_nonneg _) (fun _ ↦ sqrt_nonneg _)
  have h₃ : 0 ≤ ∑ i ∈ range N, e i ^ 3 := sum_nonneg fun i _ ↦ pow_nonneg (hs.nonneg _) _
  have h₄ (W : Finset ℕ) : 0 ≤ ∑ i ∈ range N, B W i ^ 3 :=
    sum_nonneg fun _ _ ↦ pow_nonneg (sqrt_nonneg _) _
  have h₅ := mul_le_mul_of_nonneg_left (mul_le_mul (block_sum hn U t) (block_sum hn V t)
    (h₄ V) (le_trans (h₄ U) (block_sum hn U t))) h₃
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)^3 by positivity)
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) h₁ _).trans (h₂.trans ?_)
  rw [mul_assoc]
  refine h₅.trans (le_of_eq ?_)
  rw [mul_mul_mul_comm (√t) _ (√t), mul_self_sqrt (by positivity)]
  ring

private theorem signal_expand (h : ℕ → ℂ) (U V : Finset ℕ) (N : ℕ) :
    signal U V N h = (∑ u ∈ U, ∑ v ∈ V, ∑ i ∈ range N, h i * (root N^(u+v))^i) /
      ((√(#U:ℝ):ℂ) * (√(#V:ℝ):ℂ)) := by
  simp only [signal,wave,expSum,trig,one_mul,sum_div,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  exact sum_congr rfl fun i _ ↦ by rw [pow_add,mul_pow]; ring

theorem Symbol.bias (hs : Symbol r t z N U V ρ h e) (hr : PrimeRectangle r U V)
    (hu : U.Nonempty) (hv : V.Nonempty) :
    √(#U:ℝ)*√(#V:ℝ) * (ρ*N) ≤ (r:ℝ)^2 * ‖signal U V N h‖ := by
  have h₀ : (0:ℝ) < #U := Nat.cast_pos.mpr (card_pos.mpr hu)
  have h₁ : (0:ℝ) < #V := Nat.cast_pos.mpr (card_pos.mpr hv)
  let T (p : ℕ) := ∑ i ∈ range N, h i * (root N^p)^i
  have h₂ : (#U:ℝ) * (#V * (ρ*N)) ≤ (r:ℝ)^2 * (∑ u ∈ U, ∑ v ∈ V, T (u+v)).re := by
    have hl (u : ℕ) (hu : u ∈ U) (v : ℕ) (hv : v ∈ V) : ρ*N ≤ (r:ℝ)^2 * (T (u+v)).re := by
      have := hr.left u hu; have := hr.right v hv
      exact hs.lower _ (hr.prime _ hu _ hv) (by omega) (by omega)
    simpa only [Complex.re_sum,mul_sum,sum_const,nsmul_eq_mul] using
      sum_le_sum (s := U) (fun u hu ↦ sum_le_sum (s := V) (hl u hu))
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg _))
  rw [signal_expand,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  rw [show √(#U:ℝ)*√(#V:ℝ)*(ρ*N)*(√(#U:ℝ)*√(#V:ℝ)) =
      (√(#U:ℝ))^2*((√(#V:ℝ))^2*(ρ*N)) by ring,sq_sqrt h₀.le,sq_sqrt h₁.le]
  exact h₃
end
end Erdos431
