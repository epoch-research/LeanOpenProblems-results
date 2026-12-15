import Submission.Criterion
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Signed Farey arcs on an integral grid. Each arc is half open. The
prime-frequency signal can be evaluated exactly by Möbius inversion. -/
namespace Erdos431
open Real Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
variable {N R L p q r : ℕ}

def centers (N q : ℕ) := (range N).filter fun j ↦ denom N j = q

def ramanujan (N p q : ℕ) := ∑ i ∈ centers N q, (root N ^ p)^i

private theorem ram_divsum (hN : 0 < N) (hd : q ∣ N) (hq : 0 < q) (hp : p.Prime) (h : q < p) :
    ∑ d ∈ q.divisors, ramanujan N p d = if q = 1 then 1 else 0 := by
  have hu : 0 < N / q := Nat.div_pos (Nat.le_of_dvd hN hd) hq
  have hs : (∑ d ∈ q.divisors, ramanujan N p d) = ∑ j ∈ grid N q, (root N ^ p)^j := by
    simp only [ramanujan,centers,grid,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [sum_ite_eq, Nat.mem_divisors, ne_eq,hq.ne',not_false_eq_true,and_true,denom_dvd hN]
  rw [hs,grid_formula hN hd,sum_image (fun _ _ _ _ ↦ Nat.eq_of_mul_eq_mul_left hu)]
  have he (a : ℕ) : (root N ^ p)^(N/q*a) = (root q ^ p)^a := by
    rw [pow_mul,← pow_mul (root N) p,mul_comm p,pow_mul,root_scale hN hd]
  simp_rw [he]
  rw [root_sum hq]
  by_cases h1 : q = 1
  · simp [h1]
  · have hq' : ¬q ∣ p := fun hd ↦ h.ne ((Nat.dvd_prime hp).mp hd |>.resolve_left h1)
    simp [hq',h1]

theorem ramanujan_prime (hn : 0 < N) (hd : q ∣ N) (hq : 0 < q) (hp : p.Prime) (h : q < p) :
    ramanujan N p q = (μ q:ℂ) := by
  let s : Set ℕ := {d | d ∣ q}
  have hh : ∀ m n, m ∣ n → n ∈ s → m ∈ s := fun _ _ h g ↦ h.trans g
  have hu (n : ℕ) (hn' : 0 < n) (hs : n ∈ s) :
      ∑ d ∈ n.divisors, ramanujan N p d = if n = 1 then 1 else 0 :=
    ram_divsum hn ((show n ∣ q from hs).trans hd) hn' hp ((Nat.le_of_dvd hq hs).trans_lt h)
  have he := (sum_eq_iff_sum_mul_moebius_eq_on (f := ramanujan N p)
    (g := fun d ↦ if d = 1 then 1 else 0) s hh).mp hu q hq (dvd_refl q)
  rw [← he,sum_eq_single (q,1)]
  · simp
  · rintro ⟨d,e⟩ hm he
    have he' : e ≠ 1 := by
      rintro rfl
      have hh := (Nat.mem_divisorsAntidiagonal.mp hm).1
      simp at hh; exact he (by simp [hh])
    simp [he']
  · simp [Nat.mem_divisorsAntidiagonal,hq.ne']

def arc (N L q i : ℕ) : ℂ := ∑ j ∈ centers N q, ∑ d ∈ range L,
    if i%N = j+d then 1 else 0

def arcs (R N L : ℕ) (D : ℕ → ℝ) (i : ℕ) : ℂ := ∑ q ∈ Icc 1 R, D q * arc N L q i

def bias (R : ℕ) (D : ℕ → ℝ) : ℝ := ∑ q ∈ Icc 1 R, D q * (μ q : ℝ)

theorem arcs_periodic (R N L : ℕ) (D : ℕ → ℝ) (i : ℕ) :
    arcs R N L D (i+N) = arcs R N L D i := by simp [arcs,arc]

private theorem center_lt (hn : 0 < N) (hl : R * L ≤ N) (hq : 0 < q) (hr : q ≤ R)
    (hd : q ∣ N) {i d : ℕ} (hi : i ∈ centers N q) (hd' : d ∈ range L) : i+d < N := by
  have hg : i ∈ grid N q := mem_filter.mpr ⟨(mem_filter.mp hi).1,
    (denom_dvd hn _ _).mp (dvd_of_eq (mem_filter.mp hi).2)⟩
  rw [grid_formula hn hd] at hg
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
  have hL := (Nat.le_div_iff_mul_le hq).mpr (show L*q ≤ N by
    rw [mul_comm]; exact (Nat.mul_le_mul_right _ hr).trans hl)
  have h1 := Nat.mul_le_mul_left (N/q) (show a+1 ≤ q from mem_range.mp ha)
  rw [Nat.div_mul_cancel hd,mul_add,mul_one] at h1
  have := mem_range.mp hd'; omega

theorem arcs_fourier (D : ℕ → ℝ) (hn : 0 < N) (hl : R*L ≤ N) (hd : ∀ q ∈ Icc 1 R, q ∣ N)
    (hp : p.Prime) (hr : R < p) :
    ∑ i ∈ range N, arcs R N L D i * (root N ^ p)^i =
      (bias R D : ℂ) * ∑ d ∈ range L, (root N ^ p)^d := by
  simp only [arcs,bias,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q hq ↦ ?_
  obtain ⟨hq',hr'⟩ := mem_Icc.mp hq
  rw [← ramanujan_prime hn (hd q hq) hq' hp (hr'.trans_lt hr)]
  simp only [arc,ramanujan,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun d hd' ↦ ?_
  have he := center_lt hn hl hq' hr' (hd q hq) hj hd'
  rw [sum_eq_single_of_mem (j+d) (mem_range.mpr he)]
  · rw [Nat.mod_eq_of_lt he,if_pos rfl,mul_one,pow_add]; ring
  · intro i hi hei
    rw [Nat.mod_eq_of_lt (mem_range.mp hi),if_neg hei,mul_zero,zero_mul]

private theorem phase_bound (hL : 0 < L) (hN : N = 100 * r^4 * L) (hr : 0 < r)
    (hp : p ≤ 2*r^4) (d : ℕ) (hd : d ∈ range L) :
    1/2 ≤ ((root N ^ p)^d).re := by
  have hn : 0 < N := by rw [hN]; positivity
  have ha : (root N ^ p)^d = Complex.exp (Complex.I * ((2*π*p*d/N:ℝ):ℂ)) := by
    rw [← pow_mul,root,← Complex.exp_nat_mul]; push_cast; congr 1; ring
  have hh : ‖(root N ^ p)^d - 1‖ ≤ 1/2 := by
    rw [ha]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (Nat.cast_pos.mpr hn)]
    have hp' : (p:ℝ) ≤ 2*(r:ℝ)^4 := by exact_mod_cast hp
    have hd' : (d:ℝ) ≤ L := by exact_mod_cast (mem_range.mp hd).le
    rw [hN]; push_cast
    calc
      _ ≤ 2*4*(2*(r:ℝ)^4)*L := by gcongr; exact pi_le_four
      _ ≤ _ := by linarith [show 0 ≤ (r:ℝ)^4*L by positivity]
  have he := (Complex.abs_re_le_norm ((root N ^ p)^d - 1)).trans hh
  rw [Complex.sub_re,Complex.one_re,abs_le] at he
  linarith only [he.1]

def strength (r : ℕ) (D : ℕ → ℝ) := bias (r^2) D / (200*(r:ℝ)^2)

/-- All primes in the range of a rectangle have the required positive response. -/
theorem signed_lower (D : ℕ → ℝ) (hb : 0 < bias (r^2) D)
    (hL : 0 < L) (hN : N = 100 * r^4 * L) (hr : 0 < r) (hd : ∀ q ∈ Icc 1 (r^2), q ∣ N)
    (hp : p.Prime) (hp' : r^2 < p) (hp'' : p ≤ 2*r^4) :
    strength r D * N ≤ (r:ℝ)^2 * (∑ i ∈ range N, arcs (r^2) N L D i * (root N ^ p)^i).re := by
  have hn : 0 < N := by rw [hN]; positivity
  have hl : r^2 * L ≤ N := by
    rw [hN]; exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right hr (by decide : 2 ≤ 4)).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  rw [arcs_fourier D hn hl hd hp hp',Complex.re_ofReal_mul,Complex.re_sum]
  have hh := sum_le_sum (s := range L) (phase_bound hL hN hr hp'')
  rw [sum_const,nsmul_eq_mul,card_range] at hh
  calc
    _ = (r:ℝ)^2 * (bias (r^2) D * (L * (1/2:ℝ))) := by
      rw [strength,hN]; push_cast; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hb.le) (sq_nonneg _)

/-- Remaining signed-arc estimate. `D` may depend on the packet, but no
factorization of primes, summands, or special choice of masks is assumed. -/
def ArcEstimate : Prop :=
  ∀ m n M : ℕ, ∃ r z : ℕ, M ≤ r ∧ M ≤ z ∧ 0 < r ∧
    ∀ T, Packet z T → ∀ b : ℕ, 0 < b →
    let t := ∏ p ∈ T, p
    ∀ U V : Finset ℕ, (#(residues U t):ℝ) ≤ (2/3)^(z^2)*t →
      (#(residues V t):ℝ) ≤ (2/3)^(z^2)*t →
    ∃ (D : ℕ → ℝ) (N L : ℕ) (e : ℕ → ℝ),
      0 < L ∧ N = 100*r^4*L ∧ (∀ q ∈ Icc 1 (r^2), q ∣ N) ∧ b ∣ N ∧ t ∣ N ∧
      0 < bias (r^2) D ∧ Strong r N m n (strength r D) e ∧ (∀ i, 0 ≤ e i) ∧
      ∀ a ∈ range N, ∀ F G : ℕ → ℂ, Sparse t z U F → Sparse t z V G →
        ‖∑ j ∈ range t, arcs (r^2) N L D (a + N/t*j) * F j * G j‖ ≤ e a * power t F * power t G

theorem ArcEstimate.cancellation (h : ArcEstimate) : Cancellation := by
  intro m n M
  obtain ⟨r,z,hr,hz,hr',ht⟩ := h m n M
  refine ⟨r,z,hr,hz,fun T hT U V hu hv b hb ↦ ?_⟩
  obtain ⟨D,N,L,e,hL,hN,hq,hb',hd,hbias,hs,he,hh⟩ := ht T hT b hb U V hu hv
  have hlt : r^4 < N := by
    rw [hN]; exact lt_of_lt_of_le (by linarith only [show 0 < r^4 by positivity] : r^4 < 100*r^4)
      (Nat.le_mul_of_pos_right _ hL)
  exact ⟨N,strength r D,arcs (r^2) N L D,e,hlt,hb',hd,⟨by unfold strength; positivity,
    arcs_periodic _ _ _ _,fun _ ↦ signed_lower D hbias hL hN hr' hq,he,hh⟩,hs⟩
end
end Erdos431
