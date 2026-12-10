import Submission.ShellBase

/-!
# Rates for the shell catalogs

For a prescribed base `B` we keep `D`, `s` and `m` fixed and use lengths
`k = s * n^3`. The local catalog has polynomial growth in `n`; the global
catalog is polynomial in `2^(n^2)`, even after including the factorial in
`q`. The quadratic catalog costs a fixed power of `R`, *independent* of `m`
(the threshold in `n` can depend on `m`).
-/

namespace SC138

open Filter

/-- All four rate conditions, with both probability exponents using natural division. -/
def ShellRateBounds (B D s m n : ℕ) : Prop :=
  let k := s * n^3
  let U := n
  let L := n.factorial
  let q := L * 8 * (k+1)^3
  let e := n^3
  let R := 2^e
  let N := B^(8*k)
  let C := 100 * (k+1)^2 * (m*e+1)^2
  L*N < R^m ∧ 2 ≤ R ∧
    (k : ℝ) * ((glob m k q C : ℝ) * Real.exp (-(k : ℝ)/1000) +
      (loc m k C : ℝ) * Real.exp (-(U : ℝ)/1000)) < 1/16 ∧
    (((N+1)^2 : ℕ) : ℝ) * 2^k * (1 / (D : ℝ))^(k/16) +
      2 * ((glob m k q C * quadBound m R : ℕ) : ℝ) * (1 - 1 / (D : ℝ))^(k/2) < 1

/-! A single polynomial majorant argument works with either scale `x n = n`
or `x n = 2^(n^2)`. Absorb the coefficients into the degree eventually. -/

private def PolyIn (x f : ℕ → ℕ) : Prop := ∃ d : ℕ, ∀ᶠ n in atTop, f n ≤ x n ^ d

private theorem poly_one_degree {x f : ℕ → ℕ} (h : ∀ᶠ n in atTop, f n ≤ x n) : PolyIn x f :=
  ⟨1, by simpa only [pow_one] using h⟩

private theorem poly_const {x : ℕ → ℕ} (hx : Tendsto x atTop atTop) (c : ℕ) :
    PolyIn x (fun _ => c) := poly_one_degree (hx.eventually_ge_atTop c)

private theorem poly_add {x f g : ℕ → ℕ} (hx : Tendsto x atTop atTop)
    (hf : PolyIn x f) (hg : PolyIn x g) : PolyIn x (fun n => f n + g n) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b + 1, ?_⟩
  filter_upwards [ha, hb, hx.eventually_ge_atTop 2] with n hf hg hn
  have h₁ := hf.trans (Nat.pow_le_pow_right (by omega : 0 < x n) (le_max_left a b))
  have h₂ := hg.trans (Nat.pow_le_pow_right (by omega : 0 < x n) (le_max_right a b))
  rw [pow_succ]
  exact (Nat.add_le_add h₁ h₂).trans (by
    simpa only [Nat.mul_two] using Nat.mul_le_mul_left (x n ^ max a b) hn)

private theorem poly_mul {x f g : ℕ → ℕ} (hf : PolyIn x f) (hg : PolyIn x g) :
    PolyIn x (fun n => f n * g n) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a+b, ?_⟩
  filter_upwards [ha, hb] with n hf hg
  rw [pow_add]; exact Nat.mul_le_mul hf hg

private theorem poly_pow {x f : ℕ → ℕ} (a : ℕ) (hf : PolyIn x f) :
    PolyIn x (fun n => f n ^ a) := by
  obtain ⟨b, hb⟩ := hf
  refine ⟨b*a, ?_⟩
  filter_upwards [hb] with n hf
  rw [pow_mul]; exact Nat.pow_le_pow_left hf a

/-- Close a `PolyIn` goal for an ordinary natural polynomial in the inputs. -/
local macro "catalog_poly" : tactic => `(tactic|
  repeat' first | assumption | exact poly_const (by assumption) _ |
    apply poly_pow | apply poly_mul | apply poly_add (by assumption))

private abbrev rk (s n : ℕ) := s * n^3
private abbrev rq (s n : ℕ) := n.factorial * 8 * (rk s n + 1)^3
private abbrev rc (s m n : ℕ) := 100 * (rk s n + 1)^2 * (m*n^3 + 1)^2
private abbrev rg (s m n : ℕ) := glob m (rk s n) (rq s n) (rc s m n)
private abbrev rl (s m n : ℕ) := loc m (rk s n) (rc s m n)

private theorem factorial_bound (n : ℕ) : n.factorial ≤ 2^(n^2) := by
  calc
    n.factorial ≤ n^n := Nat.factorial_le_pow n
    _ ≤ (2^n)^n := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)).le _
    _ = _ := by rw [← pow_mul, pow_two]

private theorem local_poly (s m : ℕ) : PolyIn id (fun n => rk s n * rl s m n) := by
  have hx : Tendsto (id : ℕ → ℕ) atTop atTop := tendsto_id
  have hn : PolyIn (id : ℕ → ℕ) (fun n => n) := poly_one_degree (Eventually.of_forall fun _ => le_rfl)
  unfold rl loc repeatBound rc rk
  catalog_poly

private theorem global_poly (s m : ℕ) :
    PolyIn (fun n => 2^(n^2)) (fun n => (rk s n + 2) * rg s m n) := by
  have hle (n : ℕ) : n ≤ 2^(n^2) :=
    (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_pow (by decide : 0 < 2)))
  have hx : Tendsto (fun n : ℕ => 2^(n^2) : ℕ → ℕ) atTop atTop :=
    tendsto_atTop_mono (f := id) hle tendsto_id
  have hn : PolyIn (fun n => 2^(n^2)) (fun n => n) := poly_one_degree (Eventually.of_forall hle)
  have hL : PolyIn (fun n => 2^(n^2)) Nat.factorial := poly_one_degree (Eventually.of_forall factorial_bound)
  unfold rg glob rq rc rk
  catalog_poly

private theorem global_le_radix (s m : ℕ) :
    ∀ᶠ n in atTop, (rk s n + 2) * rg s m n ≤ 2^(n^3) := by
  obtain ⟨d, hd⟩ := global_poly s m
  filter_upwards [hd, eventually_ge_atTop d] with n hg hn
  apply hg.trans
  rw [← pow_mul, show n^3 = n^2 * n by ring]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hn)

private theorem quad_le_radix_pow {m R : ℕ} (hR : 8*(m+1)+1 ≤ R) :
    quadBound m R ≤ R^15 := by
  have h₂ : 2 ≤ R := by omega
  have hsq : R+1 ≤ R^2 := by nlinarith [Nat.mul_le_mul_left R h₂]
  have hp : 1 ≤ (R+1)^2 := Nat.one_le_pow _ _ (by omega)
  have h : 8*(m+1)*(R+1)^2+1 ≤ R^5 := calc
    _ ≤ (8*(m+1)+1)*(R+1)^2 := by nlinarith only [hp]
    _ ≤ R * (R^2)^2 := Nat.mul_le_mul hR (Nat.pow_le_pow_left hsq 2)
    _ = _ := by ring
  exact (Nat.pow_le_pow_left h 3).trans_eq (by ring)

private theorem interval_fits (B s n : ℕ) (hn : 0 < n) :
    n.factorial * B^(8*rk s n) < (2^(n^3))^(8*B*s+2) := by
  have hf := (factorial_bound n).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_right hn (by decide : 2 ≤ 3)))
  calc
    _ ≤ 2^(n^3) * (2^B)^(8*rk s n) :=
      Nat.mul_le_mul hf (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := B)).le _)
    _ < _ := by
      rw [← pow_mul, ← pow_add, ← pow_mul]
      apply Nat.pow_lt_pow_right (by decide)
      unfold rk
      nlinarith only [show 0 < n^3 by positivity]

private theorem two_pow_le_exp (a : ℕ) : (2 : ℝ)^a ≤ Real.exp a := calc
  _ ≤ (Real.exp 1)^a := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  _ = _ := by rw [← Real.exp_nat_mul, mul_one]

private theorem exp_neg_small {a : ℕ} (ha : 32 ≤ a) : Real.exp (-(a : ℝ)) < 1/32 := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_lt_one_div_of_lt (by norm_num)
  have h : (32 : ℝ) ≤ a := by exact_mod_cast ha
  linarith [Real.add_one_le_exp a]

private theorem polynomial_decay (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^d * Real.exp (-(n : ℝ)/1000) < 1/32 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) (1/1000)
    (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ) < 1/32)] with n hn
  simpa only [Function.comp_apply, Real.rpow_natCast, div_eq_mul_inv, one_mul,
    neg_mul, mul_neg, mul_comm] using hn

private theorem global_term_le {k g e : ℕ} (hg : k*g ≤ 2^e) (hk : 2000*e ≤ k) :
    (k : ℝ) * g * Real.exp (-(k : ℝ)/1000) ≤ Real.exp (-(e : ℝ)) := by
  have hcast : (k : ℝ) * g ≤ (2 : ℝ)^e := by exact_mod_cast hg
  calc
    _ ≤ Real.exp (e : ℝ) * Real.exp (-(k : ℝ)/1000) := by
      gcongr; exact hcast.trans (two_pow_le_exp e)
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h : (2000 : ℝ) * e ≤ k := by exact_mod_cast hk
      linarith

private theorem slow_term_le {g Q e k D : ℕ} (hD : 2 ≤ D)
    (hcount : 2*(g*Q) ≤ 2^(16*e)) (hk : 17*D*e ≤ k/2) :
    2 * ((g*Q : ℕ) : ℝ) * (1 - 1 / (D : ℝ))^(k/2) ≤ Real.exp (-(e : ℝ)) := by
  have h₁ : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hpos : (0:ℝ) < D := lt_of_lt_of_le zero_lt_one h₁
  have hc : 2 * ((g*Q : ℕ) : ℝ) ≤ (2:ℝ)^(16*e) := by exact_mod_cast hcount
  have hprob : 0 ≤ 1 - 1 / (D:ℝ) := sub_nonneg.mpr ((div_le_one hpos).mpr h₁)
  calc
    _ ≤ Real.exp ((16*e : ℕ) : ℝ) * (Real.exp (-(1 / (D:ℝ))))^(k/2) :=
      mul_le_mul (hc.trans (two_pow_le_exp _))
        (pow_le_pow_left₀ hprob (Real.one_sub_le_exp_neg _) _)
        (pow_nonneg hprob _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have h : (17:ℝ) * D * e ≤ ((k/2 : ℕ) : ℝ) := by exact_mod_cast hk
      have hh : (17:ℝ) * e ≤ ((k/2 : ℕ) : ℝ) / D := (le_div_iff₀ hpos).mpr (by linarith)
      push_cast
      simp only [mul_neg, mul_one_div]
      linarith

private theorem physical_term_le {B D k : ℕ} (hB : 2 ≤ B)
    (hD : (4*B^16)^16 ≤ D) (hk : 16 ∣ k) :
    (((B^(8*k)+1)^2 : ℕ) : ℝ) * 2^k * (1 / (D : ℝ))^(k/16) ≤
      4 * (1/2 : ℝ)^k := by
  have hB₀ : 0 < B := by omega
  have hN := Nat.one_le_pow (8*k) B hB₀
  have hN₂ : (B^(8*k)+1)^2 ≤ 4 * (B^16)^k := calc
    _ ≤ (2*B^(8*k))^2 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  have hscale : (1 / (D : ℝ))^(k/16) ≤ (1/(4*(B:ℝ)^16))^k := calc
    _ ≤ (1 / (((4*B^16)^16 : ℕ) : ℝ))^(k/16) := by
      apply pow_le_pow_left₀ (by positivity)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hD)
    _ = _ := by
      push_cast
      rw [one_div_pow, ← pow_mul, Nat.mul_div_cancel' hk, one_div_pow]
  have hbase : (B:ℝ)^16 * 2 * (1 / (4*(B:ℝ)^16)) = 1/2 := by
    have h : (B:ℝ) ≠ 0 := by exact_mod_cast hB₀.ne'
    field_simp; norm_num
  have hcount : (((B^(8*k)+1)^2 : ℕ) : ℝ) * 2^k ≤ (4*((B:ℝ)^16)^k)*2^k :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hN₂) (by positivity)
  calc
    _ ≤ (4*((B:ℝ)^16)^k) * 2^k * (1/(4*(B:ℝ)^16))^k :=
      mul_le_mul hcount hscale (by positivity) (by positivity)
    _ = _ := by rw [← hbase, mul_pow, mul_pow]; ring

private theorem minD_two_le {B : ℕ} (hB : 2 ≤ B) : 2 ≤ (4*B^16)^16 := by
  have h₁ := Nat.one_le_pow 16 B (by omega)
  exact (show 2 ≤ 4*B^16 by omega).trans (Nat.le_pow (by decide : 0 < 16))

/-- Sufficient fixed-parameter inequalities. Increasing the dimension does not
change the conclusion: it can delay the cutoff, but never changes the power
`15` in the eventual bound on `quadBound`. -/
theorem shell_rates_of_bounds {B D s m : ℕ} (hB : 2 ≤ B) (hD : (4*B^16)^16 ≤ D)
    (hs : 2000 ≤ s) (hsD : 34*D ≤ s) (hs16 : 16 ∣ s) (hm : 8*B*s+2 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ShellRateBounds B D s m n := by
  obtain ⟨d, hd⟩ := local_poly s m
  filter_upwards [global_le_radix s m, hd, polynomial_decay d,
    eventually_ge_atTop (8*(m+1)+1), eventually_ge_atTop 32] with n hg hl hdec hmR hn
  let e := n^3
  let R : ℕ := 2^e
  let k := rk s n
  let J := rg s m n
  let H := rl s m n
  change (k+2)*J ≤ R at hg
  change k*H ≤ n^d at hl
  have hne : n ≤ e := Nat.le_pow (by decide : 0 < 3)
  have hR : 8*(m+1)+1 ≤ R := hmR.trans (hne.trans Nat.lt_two_pow_self.le)
  have hk : 2000*e ≤ k := Nat.mul_le_mul_right _ hs
  have hk₄ : 4 ≤ k := by omega
  have hkhalf : 17*D*e ≤ k/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    calc
      17*D*e*2 = (34*D)*e := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hsD
  have he_small := exp_neg_small (hn.trans hne)
  have hJ : k*J ≤ 2^e := (Nat.mul_le_mul_right J (by omega : k ≤ k+2)).trans hg
  have hJ₂ : 2*J ≤ R := (Nat.mul_le_mul_right J (by omega : 2 ≤ k+2)).trans hg
  have hJQ : 2*(J*quadBound m R) ≤ 2^(16*e) := calc
    _ = (2*J)*quadBound m R := (mul_assoc _ _ _).symm
    _ ≤ R * R^15 := Nat.mul_le_mul hJ₂ (quad_le_radix_pow hR)
    _ = _ := by dsimp [R]; rw [← pow_mul, ← pow_add]; congr 1; ring
  refine ⟨(interval_fits B s n (by omega)).trans_le (Nat.pow_le_pow_right (by positivity) hm),
    (by omega : 2 ≤ R), ?_, ?_⟩
  · change (k : ℝ) * ((J : ℝ)*Real.exp (-(k:ℝ)/1000) + (H : ℝ)*Real.exp (-(n:ℝ)/1000)) < 1/16
    have h₁ := (global_term_le hJ hk).trans_lt he_small
    have hc : (k : ℝ)*H ≤ (n : ℝ)^d := by exact_mod_cast hl
    have h₂ := (mul_le_mul_of_nonneg_right hc (Real.exp_pos (-(n:ℝ)/1000)).le).trans_lt hdec
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    linarith only [h₁, h₂]
  · change (((B^(8*k)+1)^2 : ℕ) : ℝ) * 2^k * (1/(D:ℝ))^(k/16) +
      2 * ((J * quadBound m R : ℕ) : ℝ) * (1-1/(D:ℝ))^(k/2) < 1
    have h₁ := physical_term_le hB hD (dvd_mul_of_dvd_left hs16 e)
    have h₄ : 4 * (1/2 : ℝ)^k ≤ 4 * (1/2 : ℝ)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk₄) (by norm_num)
    have h₂ := slow_term_le ((minD_two_le hB).trans hD) hJQ hkhalf
    apply lt_of_le_of_lt (add_le_add (h₁.trans h₄) h₂)
    linarith only [he_small]

/-- Choose `D = (4*B^16)^16`, `s = 16000*D` and `m = 8*B*s+2`. All are
independent of the subsequence index, and the four bounds hold simultaneously. -/
theorem shell_rates (B : ℕ) (hB : 2 ≤ B) :
    ∃ D s m : ℕ, 2 ≤ D ∧ 0 < s ∧ 0 < m ∧
      ∀ᶠ n : ℕ in atTop, ShellRateBounds B D s m n := by
  let D := (4*B^16)^16
  let s := 16000*D
  let m := 8*B*s+2
  have hD : 2 ≤ D := minD_two_le hB
  have hs : 2000 ≤ s := by dsimp [s]; omega
  refine ⟨D, s, m, hD, by omega, by dsimp [m]; omega,
    shell_rates_of_bounds hB le_rfl hs ?_ ?_ le_rfl⟩
  · dsimp [s]; omega
  · exact ⟨1000*D, by dsimp [s]; ring⟩

/-- Every sufficiently large `K` lies between a usable cubic length and eight
such lengths, even if all indices below `n₀` are discarded. -/
theorem cubic_cover {s : ℕ} (hs : 0 < s) (n₀ : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∃ n : ℕ, n₀ ≤ n ∧ s*n^3 ≤ K ∧ K < 8*(s*n^3) := by
  let f (n : ℕ) := s*n^3
  have hm : StrictMono f := by
    intro i j hij
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hij (by decide)) hs
  filter_upwards [eventually_ge_atTop (f (n₀+1))] with K hK
  let P := fun n : ℕ => f n ≤ K
  let n := Nat.findGreatest P (K+1)
  have hbase : n₀+1 ≤ K+1 := (hm.le_apply.trans hK).trans (Nat.le_succ _)
  have hidx : n₀+1 ≤ n := Nat.le_findGreatest hbase hK
  have hn : f n ≤ K := Nat.findGreatest_spec (P := P) hbase hK
  have hnext : ¬ P (n+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self n)
    (Nat.succ_le_succ (hm.le_apply.trans hn))
  change ¬ f (n+1) ≤ K at hnext
  have step : (n+1)^3 ≤ (2*n)^3 := Nat.pow_le_pow_left (by omega) _
  refine ⟨n, by omega, hn, (lt_of_not_ge hnext).trans_le ?_⟩
  calc
    f (n+1) ≤ s*(2*n)^3 := Nat.mul_le_mul_left _ step
    _ = _ := by ring

/-- Transfer the cubic-subsequence lower bound to every sufficiently large
length of any monotone `W`. -/
theorem cubic_transfer {s B : ℕ} {W : ℕ → ℕ} (hs : 0 < s) (hB : 0 < B)
    (hW : Monotone W) (h : ∀ᶠ n : ℕ in atTop, B^(8*(s*n^3)) ≤ W (s*n^3)) :
    ∀ᶠ K : ℕ in atTop, B^K ≤ W K := by
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp h
  filter_upwards [cubic_cover hs n₀] with K hK
  obtain ⟨n, hi, hlo, hhi⟩ := hK
  exact (Nat.pow_le_pow_right hB hhi.le).trans ((h₀ n hi).trans (hW hlo))

/-- A lower bound at the cubic lengths, with the multiplier allowed to depend
on the base, suffices for the all-length root limit. -/
theorem tendsto_root_of_cubic {W : ℕ → ℕ} (hW : Monotone W)
    (h : ∀ B : ℕ, 2 ≤ B → ∃ s : ℕ, 0 < s ∧
      ∀ᶠ n : ℕ in atTop, B^(8*(s*n^3)) ≤ W (s*n^3)) :
    Tendsto (fun k : ℕ => (W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  obtain ⟨j, hj⟩ := exists_nat_ge b
  let B := j+2
  have hB : 2 ≤ B := by dsimp [B]; omega
  obtain ⟨s, hs, hsub⟩ := h B hB
  filter_upwards [cubic_transfer hs (by omega : 0 < B) hW hsub,
    eventually_gt_atTop (0 : ℕ)] with k hk hk₀
  have hlarge : b ≤ (B : ℝ) := hj.trans (by exact_mod_cast (Nat.le_add_right j 2))
  apply hlarge.trans
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast hk₀),
    Real.rpow_natCast]
  exact_mod_cast hk

end SC138
