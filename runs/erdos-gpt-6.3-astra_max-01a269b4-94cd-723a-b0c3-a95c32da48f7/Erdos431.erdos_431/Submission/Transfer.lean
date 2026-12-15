import Submission.ShiftSieve

/-! Exact transfer off the nonzero shifts, and a pointwise `L^(3/2)` inequality. -/
namespace Erdos431
open Real Finset
noncomputable section
variable {V W : Finset ℕ} {A : Set ℕ} {p a X P r N : ℕ}

def move (N : ℕ) (x : ℕ × ℕ) := N / x.1 * x.2

theorem root_scale (hm : 0 < N) (hp : p ∣ N) : root N ^ (N / p) = root p := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_zero_of_dvd_ne_zero hm.ne' hp)
  have hm' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hdiv : ((N / p : ℕ) : ℂ) * p = N := by exact_mod_cast Nat.div_mul_cancel hp
  unfold root
  rw [← Complex.exp_nat_mul]
  congr 1
  field_simp
  rw [← hdiv]

theorem root_sum (hp : 0 < p) (k : ℕ) :
    ∑ a ∈ range p, (root p ^ k)^a = if p ∣ k then (p:ℂ) else 0 := by
  have hh : IsPrimitiveRoot (root p) p := Complex.isPrimitiveRoot_exp _ hp.ne'
  split
  · rename_i h
    simp [(hh.pow_eq_one_iff_dvd k).mpr h]
  rename_i h
  refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (mt (hh.pow_eq_one_iff_dvd k).mp h))
  rw [mul_geom_sum,← pow_mul,mul_comm,pow_mul,hh.pow_eq_one,one_pow,sub_self]

theorem exp_shift (W : Finset ℕ) (hm : 0 < N) (hp : p ∣ N) (a j : ℕ) :
    expSum W N (a + N / p * j) = ∑ w ∈ W, (root N ^ w)^a * (root p ^ w)^j := by
  simp only [expSum,trig,one_mul,pow_add]
  exact sum_congr rfl fun w _ ↦ by
    rw [pow_mul,← pow_mul (root N) w (N/p),mul_comm w (N/p),pow_mul,root_scale hm hp]

private theorem identity_at (h : Sample A P r V) (hW : ∀ w ∈ W, w ∈ A)
    (hn : 0 < N) (hp : p ∈ P.primesLE) (hd : p ∣ N) (a : ℕ) :
    ∑ j ∈ (range p).erase 0, expSum V p j * expSum W N (a+N/p*j) =
      -(#V:ℂ) * expSum W N a := by
  have hp' := (Nat.prime_of_mem_primesLE hp).pos
  rw [sum_erase_eq_sub (mem_range.mpr hp')]
  have he : (∑ j ∈ range p, expSum V p j * expSum W N (a+N/p*j)) = 0 := by
    simp_rw [exp_shift W hn hd]
    simp only [expSum,trig,one_mul,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun w hw ↦ ?_
    rw [sum_comm]
    refine sum_eq_zero fun v hv ↦ ?_
    calc
      _ = (root N ^ w)^a * ∑ j ∈ range p, (root p ^ (w+v)) ^ j := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [pow_add,mul_pow]; ring
      _ = 0 := by rw [root_sum hp',if_neg (h.avoids w (hW w hw) v hv p hp),mul_zero]
  rw [he]; simp [expSum,trig]

theorem Sample.identity (h : Sample A P r V) (hW : ∀ w ∈ W, w ∈ A)
    (hn : 0 < N) (hd : ∀ p ∈ P.primesLE, p ∣ N) (a : ℕ) :
    (∑ x ∈ moves P, expSum V x.1 x.2 * expSum W N (a + move N x)) =
      -(#P.primesLE:ℂ) * #V * expSum W N a := by
  rw [sum_moves]
  change ∑ p ∈ P.primesLE, ∑ j ∈ (range p).erase 0,
    expSum V p j * expSum W N (a+N/p*j) = _
  rw [sum_congr rfl fun p hp ↦ identity_at h hW hn hp (hd p hp) a,sum_const,nsmul_eq_mul]
  ring

def amp (W : Finset ℕ) (N a : ℕ) := ‖expSum W N a‖ / √(#W:ℝ)

def raise (x : ℝ) := x * √x

def orbit (P N : ℕ) (g : ℕ → ℝ) (a : ℕ) := ∑ x ∈ moves P, g (a+move N x)

theorem amp_nonneg (W : Finset ℕ) (N a : ℕ) : 0 ≤ amp W N a := by unfold amp; positivity

theorem Sample.transfer (h : Sample A P r V) (hW : ∀ w ∈ W, w ∈ A)
    (hn : 0 < N) (hd : ∀ p ∈ P.primesLE, p ∣ N) (a : ℕ) :
    (#P.primesLE:ℝ) * #V * amp W N a ≤ ∑ x ∈ moves P, kernel V x * amp W N (a+move N x) := by
  have hi := norm_sum_le (moves P) (fun x ↦ expSum V x.1 x.2 * expSum W N (a+move N x))
  rw [h.identity hW hn hd] at hi
  simp only [norm_mul,norm_neg,Complex.norm_natCast] at hi
  simpa only [amp,kernel,sum_div,mul_div_assoc] using
    (div_le_div_of_nonneg_right hi (sqrt_nonneg (#W:ℝ)))

theorem raise_sq {x : ℝ} (hx : 0 ≤ x) : raise x ^ 2 = x^3 := by
  rw [raise,mul_pow,sq_sqrt hx]; ring

theorem holder3 {J : Type} (S : Finset J) (m f : J → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ S, m i * f i)^3 ≤ (∑ i ∈ S, m i ^ 3) * (∑ i ∈ S, raise (f i))^2 := by
  let a i := m i * f i
  let b i := m i ^ 2 * √(f i)
  have ha i : 0 ≤ a i := mul_nonneg (hm i) (hf i)
  have hb i : 0 ≤ b i := mul_nonneg (sq_nonneg _) (sqrt_nonneg _)
  have hc i : 0 ≤ raise (f i) := mul_nonneg (hf i) (sqrt_nonneg _)
  have h₁ : (∑ i ∈ S, a i)^2 ≤ (∑ i ∈ S, b i) * ∑ i ∈ S, raise (f i) := by
    have hh (i : J) : √(b i) * √(raise (f i)) = a i := by
      rw [← sqrt_mul (hb _),show b i * raise (f i) = a i ^ 2 by
        unfold a b raise; nlinarith only [congrArg (fun x ↦ m i ^ 2 * f i * x) (sq_sqrt (hf i))],
        sqrt_sq (ha _)]
    simpa only [hh, fun i ↦ sq_sqrt (hb i),fun i ↦ sq_sqrt (hc i)] using
      sum_mul_sq_le_sq_mul_sq S (fun i ↦ √(b i)) (fun i ↦ √(raise (f i)))
  have h₂ : (∑ i ∈ S, b i)^2 ≤ (∑ i ∈ S, m i ^ 3) * ∑ i ∈ S, a i := by
    have hp (i : J) : 0 ≤ m i ^ 3 := pow_nonneg (hm _) _
    have hh (i : J) : √(m i ^ 3) * √(a i) = b i := by
      rw [← sqrt_mul (hp _),show m i ^ 3 * a i = b i ^ 2 by
        unfold a b; rw [mul_pow,sq_sqrt (hf _)]; ring,sqrt_sq (hb _)]
    have hq (i : J) : √(m i ^ 3) ^ 2 = m i ^ 3 := sq_sqrt (hp _) 
    have hm :=
      sum_mul_sq_le_sq_mul_sq S (fun i ↦ √(m i ^ 3)) (fun i ↦ √(a i))
    simp_rw [hh,hq,fun i ↦ sq_sqrt (ha i)] at hm
    exact hm
  change (∑ i ∈ S, a i)^3 ≤ _
  rcases (sum_nonneg (s := S) fun i _ ↦ ha i).eq_or_lt with h|h
  · rw [← h]; simp only [ne_eq, OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact mul_nonneg (sum_nonneg fun i _ ↦ pow_nonneg (hm _) _) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ h
  have hl := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (∑ i ∈ S, raise (f i)))
  have hr := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
  linarith only [hl,hr]

theorem Sample.cube (h : Sample A P r V) (hp : 0 < P) (hr : 8*lsConstant^2 ≤ r)
    (hcount : (P:ℝ)^3 ≤ (r:ℝ) * (#P.primesLE:ℝ)^3) :
    (∑ x ∈ moves P, kernel V x ^ 3) * ((r:ℝ)*P^2) ≤ ((#P.primesLE:ℝ) * #V)^3 := by
  have hh : (P:ℝ) ≤ r * (#V:ℝ) := by exact_mod_cast h.size
  have h0 : 0 < (P:ℝ) := by exact_mod_cast hp
  have hr' : 0 < (r:ℝ) := by
    have : 0 < lsConstant := by unfold lsConstant; positivity
    exact lt_of_lt_of_le (by positivity) hr
  apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ)^2 by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  have hc := h.ls hp
  have hi : (8*lsConstant^2) * (P:ℝ)^3 ≤ (r:ℝ) * (r * (#V:ℝ))^3 :=
    mul_le_mul hr (pow_le_pow_left₀ h0.le hh 3) (by positivity) hr'.le
  have hf : (∑ x ∈ moves P, kernel V x ^ 3)^2 * (r:ℝ)^4 ≤ (P:ℝ)^2 * (#V:ℝ)^6 := by
    apply le_of_mul_le_mul_right _ (pow_pos hr' 4)
    linarith only [hc,mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (P:ℝ)^2*(#V:ℝ)^3)]
  -- After inserting the estimate for the kernel, only the prime count remains.
  apply le_of_mul_le_mul_right _ (pow_pos hr' 2)
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcount 2)
    (by positivity : (0:ℝ) ≤ (#V:ℝ)^6 * r^4)
  linarith only [ht,mul_le_mul_of_nonneg_right hf (by positivity : (0:ℝ) ≤ (P:ℝ)^4 * r^4)]

theorem Sample.pointwise (h : Sample A P r V) (hp : 0 < P) (hr : 8*lsConstant^2 ≤ r)
    (hcount : (P:ℝ)^3 ≤ (r:ℝ) * (#P.primesLE:ℝ)^3) (hW : ∀ w ∈ W, w ∈ A)
    (hn : 0 < N) (hd : ∀ p ∈ P.primesLE, p ∣ N) (a : ℕ) :
    raise (amp W N a)^2 * ((r:ℝ)*P^2) ≤ (orbit P N (fun t ↦ raise (amp W N t)) a)^2 := by
  have hv := Nat.pos_of_mul_pos_left (hp.trans_le h.size)
  have hπ : 0 < #P.primesLE := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,zero_pow (by decide),mul_zero] at hcount
    exact hcount.not_gt (by positivity)
  have hf := h.transfer hW hn hd a
  have h1 := pow_le_pow_left₀ (by have := amp_nonneg W N a; positivity) hf 3
  have h2 := holder3 (moves P) (kernel V) (fun x ↦ amp W N (a+move N x))
    (fun _ ↦ norm_nonneg _) (fun _ ↦ amp_nonneg ..)
  have h3 := h.cube hp hr hcount
  rw [raise_sq (amp_nonneg ..)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((#P.primesLE:ℝ) * #V)^3 by positivity)
  rw [mul_pow] at h1
  unfold orbit
  linarith only [mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity : (0:ℝ) ≤ r * (P:ℝ)^2),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg (∑ x ∈ moves P, raise (amp W N (a+move N x))))]
end
end Erdos431
