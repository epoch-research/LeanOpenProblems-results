import Submission.Mix

/-! The diagonal contribution to the dispersion energy. -/
namespace E821.Frame
open Finset Real
variable {a : Frame} {N M R H c : ℕ}

/-- The marker costs at most `K`, and the two divisor indices cost at most `tau u ^ 2`. -/
lemma val_bound (a : Frame) (D : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ d ∈ D, |f d| ≤ (a.K:ℝ)^2) (u : ℕ) (hu : 0 < u) :
    |a.val D f u| ≤ (a.K:ℝ)^3 * tau u^2 := by
  rw [val, abs_mul, abs_of_nonneg (a.b.mark_nn ..), pow_succ' _ 2, mul_assoc]
  refine mul_le_mul ((a.b.mark_bound ..).trans a.marker) ?_ (abs_nonneg _) a.kr.le
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero]
  exact jdv_bound (sq_nonneg (a.K:ℝ)) D a.S (fun d => f d) 0
    (fun d hd => by simpa [Complex.norm_real] using hf d hd) u hu

/-- For fixed `n,m` we pay for at most `tau (n*m-1)` possible moduli. -/
private lemma diag_pair (R : ℕ) {n m : ℕ} (hnm : 2 ≤ n*m)
    {x : ℝ} (hx : |x| ≤ a.K * tau n) {V : ℕ → ℝ}
    (hv : ∀ u : ℕ, 0 < u → |V u| ≤ (a.K:ℝ)^3 * tau u^2) :
    (∑ r ∈ dy R, (r:ℝ) * (if r ∣ n*m-1 then (x * V ((n*m-1)/r))^2 else 0)) ≤
      (R:ℝ) * a.K^8 * (2 * tau (n*m)^2 * tau (n*m-1)^5) := by
  have ht : 0 < n*m-1 := by omega
  have hx' : |x| ≤ a.K * tau (n*m) := hx.trans
    (mul_le_mul_of_nonneg_left (tau_dvd (dvd_mul_right ..) (by omega)) a.kr.le)
  let B := 2*(R:ℝ) * (a.K * tau (n*m) * ((a.K:ℝ)^3 * tau (n*m-1)^2))^2
  simp only [mul_ite, mul_zero, ← sum_filter]
  calc
    _ ≤ ∑ r ∈ dy R with r ∣ n*m-1, B := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hr, hd⟩ := mem_filter.mp hr
      have hq := Nat.div_dvd_of_dvd hd
      have hv' : |V ((n*m-1)/r)| ≤ (a.K:ℝ)^3 * tau (n*m-1)^2 :=
        (hv _ (Nat.pos_of_dvd_of_pos hq ht)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (tau_nonneg _) (tau_dvd hq ht) 2) (by positivity))
      unfold B
      refine mul_le_mul (by exact_mod_cast (mem_Ico.mp hr).2.le) ?_ (sq_nonneg _) (by positivity)
      rw [← sq_abs, abs_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul hx' hv' (abs_nonneg _) ((abs_nonneg _).trans hx')) _
    _ ≤ ∑ _r ∈ (n*m-1).divisors, B := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by unfold B; positivity
      exact fun r hr => Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2, ht.ne'⟩
    _ = _ := by rw [sum_const, nsmul_eq_mul]; unfold B tau; ring

/-- Group pairs by their product `t`, then separate the moments at `t` and `t-1`. -/
private lemma diag_moment (a : Frame) {Z : ℕ} (hZ : Z ≤ a.X^8)
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, p.1*p.2 ∈ Icc 2 Z) :
    (∑ p ∈ P, 2 * tau (p.1*p.2)^2 * tau (p.1*p.2-1)^5) ≤ 2 * ((Z:ℝ) * a.K) := by
  have hm (k : ℕ) (hk : k ≤ 1) (i : ℕ) (hi : i ≤ 500) :
      (∑ t ∈ Icc 2 Z, tau (t-k)^i) ≤ (Z:ℝ) * a.K := by
    have hs : (Icc 2 Z).image (· - k) ⊆ Icc 1 Z := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      rw [mem_Icc] at ht ⊢
      omega
    have hb {t : ℕ} (ht : t ∈ Icc 2 Z) : k ≤ t :=
      hk.trans (le_trans (by decide) (mem_Icc.mp ht).1)
    refine le_trans ?_ (a.moments.sum Z hZ i hi)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => pow_nonneg (tau_nonneg _) _)
    rw [sum_image (fun _ hx _ hy he => (tsub_left_inj (hb hx) (hb hy)).mp he)]
  let F (t : ℕ) := 2 * tau t^2 * tau (t-1)^5
  calc
    _ = ∑ t ∈ Icc 2 Z, ∑ p ∈ P with p.1*p.2 = t, F t :=
      (sum_fiberwise_of_maps_to' (g := fun p : ℕ × ℕ => p.1*p.2) hP F).symm
    _ ≤ ∑ t ∈ Icc 2 Z, (tau t^6 + tau (t-1)^10) := by
      refine sum_le_sum fun t ht => ?_
      have ht0 : t ≠ 0 := by have := (mem_Icc.mp ht).1; omega
      have hs : {p ∈ P | p.1*p.2 = t} ⊆ t.divisorsAntidiagonal :=
        fun _ hp => Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2, ht0⟩
      have ht' := tau_nonneg (t-1)
      calc
        _ ≤ ∑ _p ∈ t.divisorsAntidiagonal, F t :=
          sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by unfold F; positivity
        _ = 2 * tau t^3 * tau (t-1)^5 := by
          rw [← Nat.map_div_right_divisors, sum_const, card_map, nsmul_eq_mul]
          unfold F tau
          ring
        _ ≤ _ := by
          rw [show 6 = 3*2 by rfl, show 10 = 5*2 by rfl, pow_mul, pow_mul]
          exact two_mul_le_add_sq _ _
    _ ≤ _ := by
      rw [sum_add_distrib, two_mul]
      exact add_le_add (hm 0 (by decide) 6 (by decide)) (hm 1 le_rfl 10 (by decide))

theorem diag_bound (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α)
    (D : Finset ℕ) (f : ℕ → ℝ) (hf : a.Tail N c D f) :
    a.diag N R c α (a.val D f) ≤ scale N M / (a.K:ℝ)^1500 := by
  let P := a.pool N ×ˢ Icc 2 (4*M)
  have hP (p : ℕ × ℕ) (hp : p ∈ P) : p.1*p.2 ∈ Icc 2 (8*N*M) := by
    obtain ⟨hn, hm⟩ := mem_product.mp hp
    obtain ⟨hl, hu⟩ := mem_Icc.mp hm
    refine mem_Icc.mpr ⟨hl.trans (Nat.le_mul_of_pos_left _ (a.pool_rough hn).1), ?_⟩
    calc
      _ ≤ (2*N)*(4*M) := Nat.mul_le_mul (mem_Ico.mp (a.pool_dy N hn)).2.le hu
      _ = _ := by ring
  have hZ : 8*N*M ≤ a.X^8 := calc
    _ = 8*(N*M) := mul_assoc ..
    _ ≤ a.X*a.X := Nat.mul_le_mul (le_trans (by decide) (a.kbig.trans a.kx)) s.hi
    _ ≤ _ := by rw [← pow_two]; exact Nat.pow_le_pow_right a.xpos (by decide)
  have hb (r : ℕ) (hr : r ∈ dy R) : belt c r ⊆ Icc 2 (4*M) := by
    intro m hm
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hm
    obtain ⟨hr1, hr2⟩ := mem_Ico.mp hr
    have hc : 0 < c*r := Nat.mul_pos s.cp (s.rp.trans hr1)
    refine mem_Icc.mpr ⟨by omega, hu.trans ?_⟩
    calc
      _ ≤ 4*c*(2*R) := Nat.mul_le_mul_left _ hr2.le
      _ = 4*M := by rw [s.mr]; ring
  calc
    _ ≤ ∑ r ∈ dy R, ∑ p ∈ P, (r:ℝ) * (if r ∣ p.1*p.2-1 then
        (α p.1 * a.val D f ((p.1*p.2-1)/r))^2 else 0) := by
      rw [diag]
      refine sum_le_sum fun r hr => ?_
      rw [← sum_product_right', mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (product_subset_product Subset.rfl (hb r hr))
        fun p _ _ => by split <;> positivity
    _ ≤ (R:ℝ) * a.K^8 * ∑ p ∈ P, 2 * tau (p.1*p.2)^2 * tau (p.1*p.2-1)^5 := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun p hp => ?_
      exact diag_pair R (mem_Icc.mp (hP p hp)).1 (ha _ (mem_product.mp hp).1)
        (a.val_bound D f hf.bound)
    _ ≤ (R:ℝ) * a.K^8 * (2 * (((8*N*M:ℕ):ℝ) * a.K)) :=
      mul_le_mul_of_nonneg_left (diag_moment a hZ P hP) (by positivity)
    _ ≤ _ := by
      have hK := a.kr
      have hH := s.hp
      have hM := s.mp
      have hR : 0 < R := s.rp
      have hh : (a.K:ℝ)^2000 ≤ H := by exact_mod_cast s.hlo
      rw [scale, s.nr]
      push_cast
      rw [show (8:ℝ) = 2^3 by norm_num]
      grow [a.k2, hh]

end E821.Frame
