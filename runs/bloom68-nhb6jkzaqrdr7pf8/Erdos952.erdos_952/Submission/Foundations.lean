import FormalConjecturesUtil

/-!
# Foundational Lemmas for Erdős Problem 952 (Gaussian Moat Problem)

This file establishes the foundational algebraic, number-theoretic, and geometric lemmas
for walks on Gaussian primes (`GaussianInt := Zsqrtd (-1)`):
1. Norm and unit properties in `GaussianInt`.
2. The Universal Linear Divisor Lemma (`not_prime_of_linear_dvd`): for any coprime `(A, B)`
   with `1 < A^2 + B^2 < u^2 + y^2`, if `(A^2 + B^2) ∣ (B * u - A * y)`, then `⟨u, y⟩` is not prime.
3. Explicit Polynomial CRT Translation Step (`crt_translate_step`) and Periodic Composite Translates.
4. First-Octant Folding Lemma (`first_octant_folding`).
5. Discrete Intermediate Value / Exit Lemma (`discrete_ivt`).
-/

namespace Erdos952

open Zsqrtd

lemma norm_eq_sq_add_sq (z : GaussianInt) : z.norm = z.re * z.re + z.im * z.im := by
  simp [Zsqrtd.norm]

lemma norm_mk (u y : ℤ) : (⟨u, y⟩ : GaussianInt).norm = u * u + y * y := by
  simp [Zsqrtd.norm]

lemma norm_nonneg' (z : GaussianInt) : 0 ≤ z.norm :=
  Zsqrtd.norm_nonneg (by decide) z

lemma not_isUnit_of_norm_gt_one {z : GaussianInt} (h : 1 < z.norm) : ¬ IsUnit z := by
  intro hu
  have h1 := Zsqrtd.norm_eq_one_iff.mpr hu
  have h2 := norm_nonneg' z
  omega

/-- **Universal Linear Divisor Lemma**:
For any coprime integers `A, B` (`r * A + s * B = 1`) and any `(u, y) ∈ ℤ²`,
if `A^2 + B^2` divides `B * u - A * y` and `1 < A^2 + B^2 < u^2 + y^2`,
then `⟨u, y⟩ : GaussianInt` is not prime. -/
lemma not_prime_of_linear_dvd {A B r s u y k : ℤ}
    (hbez : r * A + s * B = 1)
    (hdvd : B * u - A * y = k * (A * A + B * B))
    (hAB : 1 < A * A + B * B)
    (hnorm : A * A + B * B < u * u + y * y) :
    ¬ Prime (⟨u, y⟩ : GaussianInt) := by
  intro hp
  set a : GaussianInt := ⟨A, B⟩
  set w : GaussianInt := ⟨r * u + s * y + k * (s * A - r * B), -k * (s * B + r * A)⟩
  have hmul : (⟨u, y⟩ : GaussianInt) = a * w := by
    ext
    · dsimp [a, w]; linear_combination -u * hbez + s * hdvd
    · dsimp [a, w]; linear_combination -y * hbez - r * hdvd
  have ha_norm : a.norm = A * A + B * B := by simp [Zsqrtd.norm, a]
  have hz_norm : (⟨u, y⟩ : GaussianInt).norm = u * u + y * y := by simp [Zsqrtd.norm]
  have hnorm_mul : u * u + y * y = (A * A + B * B) * w.norm := by
    rw [← hz_norm, ← ha_norm, hmul, Zsqrtd.norm_mul]
  rcases hp.irreducible.isUnit_or_isUnit hmul with ha | hw
  · have h1 := Zsqrtd.norm_eq_one_iff.mpr ha
    omega
  · have h1 := Zsqrtd.norm_eq_one_iff.mpr hw
    have hw_nonneg : 0 ≤ w.norm := norm_nonneg' w
    have hw_one : w.norm = 1 := by omega
    nlinarith

/-- Special case of `not_prime_of_linear_dvd` with `A = P, B = 1` (`r = 0, s = 1`):
whenever `P^2 + 1` divides `u - P * y` and `1 < P^2 + 1 < u^2 + y^2`, `⟨u, y⟩` is not prime. -/
lemma not_prime_of_P_dvd {P u y k : ℤ}
    (hdvd : u - P * y = k * (P * P + 1))
    (hP : 0 < P)
    (hnorm : P * P + 1 < u * u + y * y) :
    ¬ Prime (⟨u, y⟩ : GaussianInt) := by
  apply not_prime_of_linear_dvd (A := P) (B := 1) (r := 0) (s := 1) (k := k)
  · ring
  · linear_combination hdvd
  · nlinarith
  · exact hnorm

/-- **Explicit Polynomial CRT Translation Step**:
Given a direction `(a, b)`, previous modulus `Q`, target offset `(u0, y0)`, and previous shift `z_prev`,
constructs `P = Q * (a^2 + b^2)`, `M = P^2 + 1`, and `z_next` such that:
1. `Q ∣ z_next - z_prev` (preserving all previous congruences modulo `Q`),
2. `M ∣ (u0 + a * z_next) - P * (y0 + b * z_next)`,
3. `Q * M` is the new modulus. -/
lemma crt_translate_step (a b Q u0 y0 z_prev : ℤ) :
    let P := Q * (a * a + b * b)
    let M := P * P + 1
    let c := P * Q * (a + P * b) * (u0 - P * y0)
    let z_next := z_prev * M + c * (1 - M)
    let u := u0 + a * z_next
    let y := y0 + b * z_next
    let k := (u0 - P * y0) * (1 - P * Q * b * b) + (a - P * b) * (z_prev - c)
    (Q ∣ z_next - z_prev) ∧ (u - P * y = k * M) := by
  intro P M c z_next u y k
  refine ⟨⟨Q * (a * a + b * b) ^ 2 * (z_prev - c), ?_⟩, ?_⟩
  · dsimp [z_next, M, P]; ring
  · dsimp [u, y, z_next, c, k, M, P]; ring

lemma crt_translate_list (a b : ℤ) (hab : 0 < a * a + b * b) (pts : List (ℤ × ℤ)) :
    ∃ (Q : ℤ) (z0 : ℤ), 0 < Q ∧
      ∀ p ∈ pts, ∃ (P : ℤ), 0 < P ∧ P * P + 1 ≤ Q ∧
        ∀ k : ℤ, let z := z0 + k * Q
          (P * P + 1) ∣ (p.1 + a * z) - P * (p.2 + b * z) := by
  induction pts with
  | nil =>
    refine ⟨1, 0, by omega, ?_⟩
    intro p hp
    contradiction
  | cons hd tl ih =>
    rcases ih with ⟨Q, z_prev, hQ_pos, htl⟩
    let P := Q * (a * a + b * b)
    let M := P * P + 1
    let c := P * Q * (a + P * b) * (hd.1 - P * hd.2)
    let z_next := z_prev * M + c * (1 - M)
    have hP_pos : 0 < P := mul_pos hQ_pos hab
    have hM_pos : 1 < M := by dsimp [M]; nlinarith
    have hstep := crt_translate_step a b Q hd.1 hd.2 z_prev
    dsimp only at hstep
    rcases hstep with ⟨hQ_dvd, hhd_eq⟩
    refine ⟨Q * M, z_next, mul_pos hQ_pos (by omega), ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp_tl
    · refine ⟨P, hP_pos, ?_, ?_⟩
      · have : 1 * M ≤ Q * M := mul_le_mul_of_nonneg_right hQ_pos (by omega)
        linarith
      · intro k
        dsimp
        have h1 : (p.1 + a * (z_next + k * (Q * M))) - P * (p.2 + b * (z_next + k * (Q * M))) =
            ((p.1 + a * z_next) - P * (p.2 + b * z_next)) + (a - P * b) * k * Q * M := by ring
        rw [h1, hhd_eq]
        refine ⟨(p.1 - P * p.2) * (1 - P * Q * b * b) + (a - P * b) * (z_prev - c) + (a - P * b) * k * Q, ?_⟩
        ring
    · rcases htl p hp_tl with ⟨P', hP'_pos, hP'_le, hP'_dvd⟩
      refine ⟨P', hP'_pos, ?_, ?_⟩
      · have : Q * 1 ≤ Q * M := mul_le_mul_of_nonneg_left (by omega) (by omega)
        linarith
      · intro k
        rcases hQ_dvd with ⟨d, hd_eq⟩
        have hz : z_next + k * (Q * M) = z_prev + (d + k * M) * Q := by
          linear_combination hd_eq
        change (P' * P' + 1) ∣ (p.1 + a * (z_next + k * (Q * M))) - P' * (p.2 + b * (z_next + k * (Q * M)))
        rw [hz]
        exact hP'_dvd (d + k * M)

/-- For any direction `(a, b) ≠ (0, 0)` and any `Finset (ℤ × ℤ)` of offsets `F`,
there exist `Q > 0` and `z0 : ℤ` such that for every `k : ℤ`, writing `z = z0 + k * Q`,
every point `(u0, y0) ∈ F` with `(u0 + a * z)^2 + (y0 + b * z)^2 > Q` translates to
a non-prime Gaussian integer `⟨u0 + a * z, y0 + b * z⟩`. -/
theorem exists_periodic_composite_finset (a b : ℤ) (hab : 0 < a * a + b * b) (F : Finset (ℤ × ℤ)) :
    ∃ (Q : ℤ) (z0 : ℤ), 0 < Q ∧
      ∀ (k : ℤ) (u0 y0 : ℤ), (u0, y0) ∈ F →
        Q < (u0 + a * (z0 + k * Q)) * (u0 + a * (z0 + k * Q)) +
            (y0 + b * (z0 + k * Q)) * (y0 + b * (z0 + k * Q)) →
        ¬ Prime (⟨u0 + a * (z0 + k * Q), y0 + b * (z0 + k * Q)⟩ : GaussianInt) := by
  rcases crt_translate_list a b hab F.toList with ⟨Q, z0, hQ_pos, hlist⟩
  refine ⟨Q, z0, hQ_pos, ?_⟩
  intro k u0 y0 hp hnorm
  have hp_list : (u0, y0) ∈ F.toList := Finset.mem_toList.mpr hp
  rcases hlist (u0, y0) hp_list with ⟨P, hP_pos, hP_le, hdvd⟩
  rcases hdvd k with ⟨m, hm⟩
  exact not_prime_of_P_dvd (k := m) (by linear_combination hm) hP_pos (by linarith)

lemma trapped_between_walls {z : ℕ → ℤ} {N0 : ℕ} {Z1 Z2 L : ℤ}
    (h0 : Z1 < z N0 ∧ z N0 < Z2)
    (hstep : ∀ n ≥ N0, |z (n + 1) - z n| ≤ L)
    (hwall1 : ∀ n ≥ N0, ¬ (Z1 - L ≤ z n ∧ z n ≤ Z1))
    (hwall2 : ∀ n ≥ N0, ¬ (Z2 ≤ z n ∧ z n ≤ Z2 + L))
    (m : ℕ) : Z1 < z (N0 + m) ∧ z (N0 + m) < Z2 := by
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    have hs := hstep (N0 + m) (by omega)
    have hw1 := hwall1 (N0 + m + 1) (by omega)
    have hw2 := hwall2 (N0 + m + 1) (by omega)
    rw [abs_le] at hs
    rw [← add_assoc]
    omega

lemma finite_box_visits {x : ℕ → GaussianInt} (hinj : Function.Injective x) (R : ℤ) :
    {n : ℕ | |(x n).re| ≤ R ∧ |(x n).im| ≤ R}.Finite := by
  let B : Finset (ℤ × ℤ) := Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R
  have hsub : Set.MapsTo (fun n => ((x n).re, (x n).im)) {n : ℕ | |(x n).re| ≤ R ∧ |(x n).im| ≤ R} B := by
    intro n hn
    rcases hn with ⟨h1, h2⟩
    simp only [B, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hinj_pair : Function.Injective (fun n => ((x n).re, (x n).im)) := by
    intro a b hab
    apply hinj
    ext
    · exact (Prod.ext_iff.mp hab).1
    · exact (Prod.ext_iff.mp hab).2
  exact B.finite_toSet.of_injOn hsub hinj_pair.injOn

lemma eventually_norm_gt {x : ℕ → GaussianInt} (hinj : Function.Injective x) (R : ℤ) :
    ∃ N1 : ℕ, ∀ n ≥ N1, R < (x n).norm := by
  have hfin : {n : ℕ | (x n).norm ≤ R}.Finite := by
    apply (finite_box_visits hinj (|R| + 1)).subset
    intro n hn
    have hnorm : (x n).re * (x n).re + (x n).im * (x n).im ≤ R := by
      simpa [norm_eq_sq_add_sq] using hn
    refine ⟨abs_le.mpr ⟨by nlinarith [abs_nonneg R, le_abs_self R], by nlinarith [abs_nonneg R, le_abs_self R]⟩,
            abs_le.mpr ⟨by nlinarith [abs_nonneg R, le_abs_self R], by nlinarith [abs_nonneg R, le_abs_self R]⟩⟩
  refine ⟨hfin.toFinset.sup id + 1, ?_⟩
  intro n hn
  by_contra hle
  have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr (show (x n).norm ≤ R by linarith)
  have hsup : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
  omega

lemma lagrange_identity (a b u y : ℤ) :
    (a * a + b * b) * (u * u + y * y) = (a * u + b * y) ^ 2 + (b * u - a * y) ^ 2 := by
  ring

lemma abs_le_of_sq_le_sq {x R : ℤ} (hR : 0 ≤ R) (h : x * x ≤ R * R) : |x| ≤ R :=
  abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma abs_re_im_le_of_lagrange {a b u y Z W R : ℤ}
    (hab : 0 < a * a + b * b)
    (hz : |a * u + b * y| ≤ Z)
    (hw : |b * u - a * y| ≤ W)
    (hR : Z + W ≤ R) :
    |u| ≤ R ∧ |y| ≤ R := by
  have hlag := lagrange_identity a b u y
  have h1 : 1 * (u * u + y * y) ≤ (a * a + b * b) * (u * u + y * y) :=
    mul_le_mul_of_nonneg_right hab (by nlinarith)
  have hZ : 0 ≤ Z := le_trans (abs_nonneg _) hz
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw
  rcases abs_le.mp hz with ⟨hzl, hzr⟩
  rcases abs_le.mp hw with ⟨hwl, hwr⟩
  have hR_nonneg : 0 ≤ R := by linarith
  have hu_sq : u * u ≤ R * R := by nlinarith
  have hy_sq : y * y ≤ R * R := by nlinarith
  exact ⟨abs_le_of_sq_le_sq hR_nonneg hu_sq, abs_le_of_sq_le_sq hR_nonneg hy_sq⟩

/-- **The Strip Trapping Theorem**:
For any non-zero `(a, b) ∈ ℤ²` and any strip width `H : ℤ`, no tail of an infinite injective
walk of Gaussian primes with bounded step norm `< C` can remain inside `|b * u_n - a * y_n| ≤ H`. -/
theorem strip_trapping {x : ℕ → GaussianInt} {C : ℤ}
    (hinj : Function.Injective x)
    (hwalk : ∀ n, Prime (x n) ∧ (x (n + 1) - x n).norm < C)
    (a b : ℤ) (hab : 0 < a * a + b * b) (H : ℤ) (N0 : ℕ) :
    ∃ n ≥ N0, H < |b * (x n).re - a * (x n).im| := by
  by_contra hstay
  have hstay' : ∀ n ≥ N0, |b * (x n).re - a * (x n).im| ≤ |H| := by
    intro n hn
    have h1 : ¬ (H < |b * (x n).re - a * (x n).im|) := fun h => hstay ⟨n, hn, h⟩
    exact (not_lt.mp h1).trans (le_abs_self H)
  let D := a * a + b * b
  let L := D * |C| + 1
  have hL_pos : 0 < L := by dsimp [L, D]; nlinarith [abs_nonneg C]
  let z : ℕ → ℤ := fun n => a * (x n).re + b * (x n).im
  have hz_step : ∀ n, |z (n + 1) - z n| ≤ L := by
    intro n
    have hstep_norm := (hwalk n).2
    have hnorm_sub : (x (n + 1) - x n).norm =
        ((x (n + 1)).re - (x n).re) * ((x (n + 1)).re - (x n).re) +
        ((x (n + 1)).im - (x n).im) * ((x (n + 1)).im - (x n).im) := by
      rw [norm_eq_sq_add_sq]; simp
    have hlag := lagrange_identity a b ((x (n + 1)).re - (x n).re) ((x (n + 1)).im - (x n).im)
    have hdz : z (n + 1) - z n = a * ((x (n + 1)).re - (x n).re) + b * ((x (n + 1)).im - (x n).im) := by
      dsimp [z]; ring
    have hsq : (z (n + 1) - z n) * (z (n + 1) - z n) ≤ L * L := by
      have hnonneg : 0 ≤ (b * ((x (n + 1)).re - (x n).re) - a * ((x (n + 1)).im - (x n).im)) ^ 2 := sq_nonneg _
      have hC_le : (x (n + 1) - x n).norm ≤ |C| := le_of_lt (lt_of_lt_of_le hstep_norm (le_abs_self C))
      dsimp [L, D]
      nlinarith
    exact abs_le_of_sq_le_sq (by linarith) hsq
  let RF := |H| + L + D
  have hF_exists : ∃ F : Finset (ℤ × ℤ), ∀ u0 y0 : ℤ, (|u0| ≤ RF ∧ |y0| ≤ RF) → (u0, y0) ∈ F := by
    refine ⟨Finset.Icc (-RF) RF ×ˢ Finset.Icc (-RF) RF, ?_⟩
    intro u0 y0 ⟨h1, h2⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  rcases hF_exists with ⟨F, hF_mem⟩
  rcases exists_periodic_composite_finset a b hab F with ⟨Q, z0, hQ_pos, hcomp⟩
  rcases eventually_norm_gt hinj Q with ⟨N1', hN1'⟩
  let N1 := max N0 N1'
  have hwall : ∀ k : ℤ, ∀ n ≥ N1, ¬ (|z n - D * (z0 + k * Q)| ≤ L) := by
    intro k n hn hle
    let u0 := (x n).re - a * (z0 + k * Q)
    let y0 := (x n).im - b * (z0 + k * Q)
    have h1 : a * u0 + b * y0 = z n - D * (z0 + k * Q) := by dsimp [u0, y0, z, D]; ring
    have h2 : b * u0 - a * y0 = b * (x n).re - a * (x n).im := by dsimp [u0, y0]; ring
    have hw_le := hstay' n (le_trans (le_max_left N0 N1') hn)
    have hmem : (u0, y0) ∈ F := by
      apply hF_mem
      have hz_le : |a * u0 + b * y0| ≤ L := by rw [h1]; exact hle
      have hw_le' : |b * u0 - a * y0| ≤ |H| := by rw [h2]; exact hw_le
      exact abs_re_im_le_of_lagrange hab hz_le hw_le' (by dsimp [RF]; linarith)
    have hre : u0 + a * (z0 + k * Q) = (x n).re := by dsimp [u0]; ring
    have him : y0 + b * (z0 + k * Q) = (x n).im := by dsimp [y0]; ring
    have hnorm_gt : Q < (u0 + a * (z0 + k * Q)) * (u0 + a * (z0 + k * Q)) +
        (y0 + b * (z0 + k * Q)) * (y0 + b * (z0 + k * Q)) := by
      rw [hre, him, ← norm_eq_sq_add_sq]
      exact hN1' n (le_trans (le_max_right N0 N1') hn)
    have hnot_prime := hcomp k u0 y0 hmem hnorm_gt
    have hx_eq : (⟨u0 + a * (z0 + k * Q), y0 + b * (z0 + k * Q)⟩ : GaussianInt) = x n := by
      ext
      · exact hre
      · exact him
    rw [hx_eq] at hnot_prime
    exact hnot_prime (hwalk n).1
  have hD_pos : 1 ≤ D := hab
  let K_bound := |z N1| + |z0| + 1
  let k1 : ℤ := -K_bound
  let k2 : ℤ := K_bound
  let Z1 := D * (z0 + k1 * Q)
  let Z2 := D * (z0 + k2 * Q)
  have hZ1_lt : Z1 < z N1 := by
    dsimp [Z1, k1, K_bound]
    have hQ1 : |z N1| + |z0| + 1 ≤ (|z N1| + |z0| + 1) * Q :=
      le_mul_of_one_le_right (by positivity) hQ_pos
    have hneg : z0 + -(|z N1| + |z0| + 1) * Q ≤ -|z N1| - 1 := by
      linarith [le_abs_self z0]
    have hmul : D * (z0 + -(|z N1| + |z0| + 1) * Q) ≤ 1 * (z0 + -(|z N1| + |z0| + 1) * Q) :=
      mul_le_mul_of_nonpos_right hD_pos (by linarith [abs_nonneg (z N1)])
    linarith [neg_abs_le (z N1)]
  have hZ2_gt : z N1 < Z2 := by
    dsimp [Z2, k2, K_bound]
    have hQ1 : |z N1| + |z0| + 1 ≤ (|z N1| + |z0| + 1) * Q :=
      le_mul_of_one_le_right (by positivity) hQ_pos
    have hpos : |z N1| + 1 ≤ z0 + (|z N1| + |z0| + 1) * Q := by
      linarith [neg_abs_le z0]
    have hmul : 1 * (z0 + (|z N1| + |z0| + 1) * Q) ≤ D * (z0 + (|z N1| + |z0| + 1) * Q) :=
      mul_le_mul_of_nonneg_right hD_pos (by linarith [abs_nonneg (z N1)])
    linarith [le_abs_self (z N1)]
  have htrap : ∀ m : ℕ, Z1 < z (N1 + m) ∧ z (N1 + m) < Z2 := by
    apply trapped_between_walls ⟨hZ1_lt, hZ2_gt⟩
    · intro n _; exact hz_step n
    · intro n hn ⟨h1, h2⟩
      apply hwall k1 n hn
      rw [abs_le]; refine ⟨by linarith, by linarith⟩
    · intro n hn ⟨h1, h2⟩
      apply hwall k2 n hn
      rw [abs_le]; refine ⟨by linarith, by linarith⟩
  let R_final := |Z1| + |Z2| + |H| + 1
  have hfin_box := finite_box_visits hinj R_final
  have hinf_sub : Set.Infinite {n : ℕ | |(x n).re| ≤ R_final ∧ |(x n).im| ≤ R_final} := by
    apply Set.Infinite.mono (s := Set.range (fun m : ℕ => N1 + m))
    · rintro n ⟨m, rfl⟩
      rcases htrap m with ⟨hz1, hz2⟩
      have hw := hstay' (N1 + m) (by omega)
      have hz_abs : |z (N1 + m)| ≤ |Z1| + |Z2| := by
        rw [abs_le]
        refine ⟨by linarith [neg_abs_le Z1, abs_nonneg Z2],
                by linarith [le_abs_self Z2, abs_nonneg Z1]⟩
      exact abs_re_im_le_of_lagrange hab hz_abs hw (by dsimp [R_final]; linarith)
    · exact Set.infinite_range_of_injective (fun m1 m2 h => by omega)
  exact hinf_sub hfin_box

lemma exists_mem_Ico_of_step_le {f : ℕ → ℤ} {L : ℤ} (hL : 0 < L)
    (hf : ∀ n, |f (n + 1) - f n| ≤ L) {a b : ℕ} (hab : a ≤ b) {t : ℤ}
    (hta : f a ≤ t) (htb : t ≤ f b) : ∃ c, a ≤ c ∧ c ≤ b ∧ t ≤ f c ∧ f c < t + L := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_refl a, le_refl a, by omega, by omega⟩
  | succ b hb ih =>
    by_cases h : t ≤ f b
    · obtain ⟨c, hac, hcb, htc1, htc2⟩ := ih h
      exact ⟨c, hac, by omega, htc1, htc2⟩
    · have hstep := abs_le.mp (hf b)
      exact ⟨b + 1, by omega, le_refl _, htb, by omega⟩

lemma exists_crossing_of_step_le {f : ℕ → ℤ} {L : ℤ}
    (hf : ∀ n, |f (n + 1) - f n| ≤ L) {a b : ℕ} (hab : a ≤ b) {t : ℤ}
    (hta : f a ≤ t) (htb : t < f b) :
    ∃ c, a ≤ c ∧ c < b ∧ t - L < f c ∧ f c ≤ t ∧ t < f (c + 1) ∧ f (c + 1) ≤ t + L := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hb ih =>
    by_cases h : t < f b
    · obtain ⟨c, hac, hcb, h1, h2, h3, h4⟩ := ih h
      exact ⟨c, hac, by omega, h1, h2, h3, h4⟩
    · have hstep := abs_le.mp (hf b)
      exact ⟨b, hb, by omega, by omega, by omega, htb, by omega⟩

lemma prime_star_iff (z : GaussianInt) : Prime (star z) ↔ Prime z :=
  MulEquiv.prime_iff (starRingAut : GaussianInt ≃+* GaussianInt).toMulEquiv

lemma prime_abs_re_im {z : GaussianInt} (hp : Prime z) :
    Prime (⟨|z.re|, |z.im|⟩ : GaussianInt) ∧ Prime (⟨|z.im|, |z.re|⟩ : GaussianInt) := by
  have hu1 : IsUnit (⟨-1, 0⟩ : GaussianInt) := Zsqrtd.norm_eq_one_iff.mp (by decide)
  have hu2 : IsUnit (⟨0, 1⟩ : GaussianInt) := Zsqrtd.norm_eq_one_iff.mp (by decide)
  have hu3 : IsUnit (⟨0, -1⟩ : GaussianInt) := Zsqrtd.norm_eq_one_iff.mp (by decide)
  have h_neg : Prime (-z) := Associated.prime ⟨hu1.unit, by ext <;> simp⟩ hp
  have h_i : Prime (⟨0, 1⟩ * z) := Associated.prime ⟨hu2.unit, by rw [mul_comm]; rfl⟩ hp
  have h_ni : Prime (⟨0, -1⟩ * z) := Associated.prime ⟨hu3.unit, by rw [mul_comm]; rfl⟩ hp
  have h_conj : Prime (star z) := (prime_star_iff z).mpr hp
  have h_conj_neg : Prime (-star z) := Associated.prime ⟨hu1.unit, by ext <;> simp⟩ h_conj
  have h_conj_i : Prime (⟨0, 1⟩ * star z) := Associated.prime ⟨hu2.unit, by rw [mul_comm]; rfl⟩ h_conj
  have h_conj_ni : Prime (⟨0, -1⟩ * star z) := Associated.prime ⟨hu3.unit, by rw [mul_comm]; rfl⟩ h_conj
  rcases le_total 0 z.re with hre | hre <;> rcases le_total 0 z.im with him | him
  · rw [abs_of_nonneg hre, abs_of_nonneg him]
    refine ⟨hp, ?_⟩
    convert h_conj_i using 1; ext <;> simp
  · rw [abs_of_nonneg hre, abs_of_nonpos him]
    refine ⟨?_, ?_⟩
    · convert h_conj using 1; ext <;> simp
    · convert h_i using 1; ext <;> simp
  · rw [abs_of_nonpos hre, abs_of_nonneg him]
    refine ⟨?_, ?_⟩
    · convert h_conj_neg using 1; ext <;> simp
    · convert h_ni using 1; ext <;> simp
  · rw [abs_of_nonpos hre, abs_of_nonpos him]
    refine ⟨?_, ?_⟩
    · convert h_neg using 1; ext <;> simp
    · convert h_conj_ni using 1; ext <;> simp

/-- Fold a Gaussian integer into the first octant `0 ≤ im ≤ re`. -/
def foldOctant (z : GaussianInt) : GaussianInt :=
  ⟨max |z.re| |z.im|, min |z.re| |z.im|⟩

lemma foldOctant_im_nonneg (z : GaussianInt) : 0 ≤ (foldOctant z).im := by
  dsimp [foldOctant]
  exact le_min (abs_nonneg _) (abs_nonneg _)

lemma foldOctant_im_le_re (z : GaussianInt) : (foldOctant z).im ≤ (foldOctant z).re := by
  dsimp [foldOctant]
  exact min_le_max

lemma foldOctant_norm (z : GaussianInt) : (foldOctant z).norm = z.norm := by
  simp only [foldOctant, norm_eq_sq_add_sq]
  rcases le_total |z.re| |z.im| with h | h
  · rw [max_eq_right h, min_eq_left h]
    have h1 : |z.re| * |z.re| = z.re * z.re := by rw [← sq, ← sq, sq_abs]
    have h2 : |z.im| * |z.im| = z.im * z.im := by rw [← sq, ← sq, sq_abs]
    linarith
  · rw [max_eq_left h, min_eq_right h]
    have h1 : |z.re| * |z.re| = z.re * z.re := by rw [← sq, ← sq, sq_abs]
    have h2 : |z.im| * |z.im| = z.im * z.im := by rw [← sq, ← sq, sq_abs]
    linarith

lemma foldOctant_prime {z : GaussianInt} (hp : Prime z) : Prime (foldOctant z) := by
  dsimp [foldOctant]
  rcases le_total |z.re| |z.im| with h | h
  · rw [max_eq_right h, min_eq_left h]
    exact (prime_abs_re_im hp).2
  · rw [max_eq_left h, min_eq_right h]
    exact (prime_abs_re_im hp).1

lemma foldOctant_step_norm_le (z w : GaussianInt) :
    (foldOctant z - foldOctant w).norm ≤ (z - w).norm := by
  simp only [foldOctant, norm_eq_sq_add_sq, Zsqrtd.re_sub, Zsqrtd.im_sub]
  have hre : |z.re| * |w.re| ≥ z.re * w.re := by
    rw [← abs_mul]; exact le_abs_self _
  have him : |z.im| * |w.im| ≥ z.im * w.im := by
    rw [← abs_mul]; exact le_abs_self _
  have h1 : |z.re| * |z.re| = z.re * z.re := by rw [← sq, ← sq, sq_abs]
  have h2 : |z.im| * |z.im| = z.im * z.im := by rw [← sq, ← sq, sq_abs]
  have h3 : |w.re| * |w.re| = w.re * w.re := by rw [← sq, ← sq, sq_abs]
  have h4 : |w.im| * |w.im| = w.im * w.im := by rw [← sq, ← sq, sq_abs]
  rcases le_total |z.re| |z.im| with hz | hz <;> rcases le_total |w.re| |w.im| with hw | hw
  · rw [max_eq_right hz, min_eq_left hz, max_eq_right hw, min_eq_left hw]
    nlinarith
  · rw [max_eq_right hz, min_eq_left hz, max_eq_left hw, min_eq_right hw]
    nlinarith
  · rw [max_eq_left hz, min_eq_right hz, max_eq_right hw, min_eq_left hw]
    nlinarith
  · rw [max_eq_left hz, min_eq_right hz, max_eq_left hw, min_eq_right hw]
    nlinarith

/-- If `m` with `m^2 > 1` divides both `u ≠ 0` and `y ≠ 0`, then `⟨u, y⟩` is not prime. -/
lemma not_prime_of_common_dvd_off_axis {u y m a b : ℤ}
    (hu : u = m * a) (hy : y = m * b) (ha : a ≠ 0) (hb : b ≠ 0) (hm : 1 < m * m) :
    ¬ Prime (⟨u, y⟩ : GaussianInt) := by
  have hfac : (⟨u, y⟩ : GaussianInt) = ⟨m, 0⟩ * ⟨a, b⟩ := by
    ext <;> simp [hu, hy]
  have ha2 : 1 ≤ a * a := by
    rcases lt_trichotomy a 0 with h | rfl | h
    · nlinarith
    · contradiction
    · nlinarith
  have hb2 : 1 ≤ b * b := by
    rcases lt_trichotomy b 0 with h | rfl | h
    · nlinarith
    · contradiction
    · nlinarith
  have h1 : ¬ IsUnit (⟨m, 0⟩ : GaussianInt) := by
    apply not_isUnit_of_norm_gt_one
    rw [norm_mk]; omega
  have h2 : ¬ IsUnit (⟨a, b⟩ : GaussianInt) := by
    apply not_isUnit_of_norm_gt_one
    rw [norm_mk]; omega
  intro hp
  rcases hp.irreducible.isUnit_or_isUnit hfac with hu1 | hu2
  · exact h1 hu1
  · exact h2 hu2

/-- **Off-Axis Norm Compositeness Theorem**:
If `u ≠ 0` and `y ≠ 0` and `u^2 + y^2 = d * m` with `1 < d` and `1 < m`,
then `⟨u, y⟩` is not prime in `GaussianInt`. -/
lemma not_prime_of_dvd_norm_off_axis {u y d m : ℤ}
    (hu : u ≠ 0) (hy : y ≠ 0) (hd : 1 < d) (hm : 1 < m)
    (hnorm : u * u + y * y = d * m) :
    ¬ Prime (⟨u, y⟩ : GaussianInt) := by
  intro hp
  have hdvd : (⟨u, y⟩ : GaussianInt) ∣ ⟨d, 0⟩ * ⟨m, 0⟩ := by
    refine ⟨⟨u, -y⟩, ?_⟩
    ext
    · simp [hnorm]
    · simp; ring
  rcases hp.dvd_or_dvd hdvd with ⟨w, hw⟩ | ⟨w, hw⟩
  · have hre : d = u * w.re - y * w.im := by
      have := congr_arg Zsqrtd.re hw; dsimp at this; linarith
    have him : 0 = u * w.im + y * w.re := by
      have := congr_arg Zsqrtd.im hw; dsimp at this; linarith
    have hdu : d * (u - m * w.re) = 0 := by
      linear_combination u * hre + y * him + w.re * hnorm
    have hdy : d * (y - m * (-w.im)) = 0 := by
      linear_combination y * hre - u * him - w.im * hnorm
    have hu_eq : u = m * w.re := by nlinarith
    have hy_eq : y = m * (-w.im) := by nlinarith
    have hw_re : w.re ≠ 0 := by intro h; apply hu; nlinarith
    have hw_im : -w.im ≠ 0 := by intro h; apply hy; nlinarith
    exact not_prime_of_common_dvd_off_axis hu_eq hy_eq hw_re hw_im (by nlinarith) hp
  · have hre : m = u * w.re - y * w.im := by
      have := congr_arg Zsqrtd.re hw; dsimp at this; linarith
    have him : 0 = u * w.im + y * w.re := by
      have := congr_arg Zsqrtd.im hw; dsimp at this; linarith
    have hmu : m * (u - d * w.re) = 0 := by
      linear_combination u * hre + y * him + w.re * hnorm
    have hmy : m * (y - d * (-w.im)) = 0 := by
      linear_combination y * hre - u * him - w.im * hnorm
    have hu_eq : u = d * w.re := by nlinarith
    have hy_eq : y = d * (-w.im) := by nlinarith
    have hw_re : w.re ≠ 0 := by intro h; apply hu; nlinarith
    have hw_im : -w.im ≠ 0 := by intro h; apply hy; nlinarith
    exact not_prime_of_common_dvd_off_axis hu_eq hy_eq hw_re hw_im (by nlinarith) hp

/-- **First-Quadrant Non-Zero Multiple Exclusion**:
If `u > 0, y ≥ 0`, `A > 0, B ≥ 0`, `r * A + s * B = 1`, `A^2 + B^2 > 1`, and
`B * u - A * y = k * (A^2 + B^2)` with `k ≠ 0`, then `⟨u, y⟩` is never prime (without any norm hypothesis). -/
lemma not_prime_of_linear_dvd_first_quadrant {A B r s u y k : ℤ}
    (hbez : r * A + s * B = 1)
    (hdvd : B * u - A * y = k * (A * A + B * B))
    (hAB : 1 < A * A + B * B)
    (hA : 0 < A) (hB : 0 ≤ B) (hu : 0 < u) (hy : 0 ≤ y) (hk : k ≠ 0) :
    ¬ Prime (⟨u, y⟩ : GaussianInt) := by
  have hk2 : 1 ≤ k * k := by
    rcases lt_trichotomy k 0 with h | rfl | h
    · nlinarith
    · contradiction
    · nlinarith
  have hlag := lagrange_identity A B u y
  have hpos : 1 ≤ A * u + B * y := by nlinarith
  have hpos2 : 1 ≤ (A * u + B * y) ^ 2 := by nlinarith
  have hw2 : (A * A + B * B) ^ 2 ≤ (B * u - A * y) ^ 2 := by
    rw [hdvd]
    nlinarith
  have hnorm : A * A + B * B < u * u + y * y := by nlinarith
  exact not_prime_of_linear_dvd hbez hdvd hAB hnorm

/-- **Universal GCD Linear Form Exclusion**:
If `r * A + s * B = 1` and `d > 1` divides both `A^2 + B^2` and `B * u - A * y`,
then for any off-axis `(u, y)` (`u ≠ 0, y ≠ 0`) with `u^2 + y^2 > d`, `⟨u, y⟩` is not prime. -/
lemma not_prime_of_common_dvd_linear {A B r s u y d q1 q2 : ℤ}
    (hbez : r * A + s * B = 1)
    (hAB : A * A + B * B = d * q1)
    (hw : B * u - A * y = d * q2)
    (hu : u ≠ 0) (hy : y ≠ 0)
    (hd : 1 < d)
    (hnorm : d < u * u + y * y) :
    ¬ Prime (⟨u, y⟩ : GaussianInt) := by
  let z := r * u + s * y
  let m := q1 * z * z + q2 * (2 * (s * A - r * B) * z + (r * r + s * s) * (B * u - A * y))
  have hnorm_eq : u * u + y * y = d * m := by
    dsimp [m, z]
    linear_combination
      -(r * A + s * B + 1) * (u * u + y * y) * hbez +
      (r * u + s * y) ^ 2 * hAB +
      (2 * (s * A - r * B) * (r * u + s * y) + (r * r + s * s) * (B * u - A * y)) * hw
  have hm : 1 < m := by nlinarith
  exact not_prime_of_dvd_norm_off_axis hu hy hd hm hnorm_eq

/-- **Conjugate Divisor Exclusion for `P^2 + 1`**:
If `d > 1` divides `P^2 + 1` and `u - P * y` (or `u + P * y`), then for any off-axis `(u, y)`
with `u^2 + y^2 > d`, `⟨u, y⟩` is not prime. -/
lemma not_prime_of_dvd_P_sq_add_one {P u y d q1 q2 : ℤ}
    (hP : P * P + 1 = d * q1)
    (hdvd : u - P * y = d * q2)
    (hu : u ≠ 0) (hy : y ≠ 0)
    (hd : 1 < d)
    (hnorm : d < u * u + y * y) :
    ¬ Prime (⟨u, y⟩ : GaussianInt) := by
  let m := q1 * y * y + q2 * (u + P * y)
  have hnorm_eq : u * u + y * y = d * m := by
    dsimp [m]
    linear_combination y * y * hP + (u + P * y) * hdvd
  have hm : 1 < m := by nlinarith
  exact not_prime_of_dvd_norm_off_axis hu hy hd hm hnorm_eq

/-- **2D Kernel Vector Step Identity**:
For `P = Q * (a^2 + b^2)` and `M = P^2 + 1`, the vector `(b + S * a, -a + S * b)` with
`S = P * Q * (a + P * b) * (b + P * a)` lies in the kernel of `u - P * y (mod M)` and
changes `(a * u + b * y, b * u - a * y)` by `(D * S, D)`. -/
lemma kernel_vector_step (a b Q : ℤ) :
    let D := a * a + b * b
    let P := Q * D
    let M := P * P + 1
    let S := P * Q * (a + P * b) * (b + P * a)
    let du := b + S * a
    let dy := -a + S * b
    (du - P * dy = (b + P * a) * (1 - P * Q * b * b) * M) ∧
    (a * du + b * dy = D * S) ∧
    (b * du - a * dy = D) := by
  intro D P M S du dy
  refine ⟨by dsimp [du, dy, S, M, P, D]; ring,
          by dsimp [du, dy, D]; ring,
          by dsimp [du, dy, D]; ring⟩

lemma crt_translate_list_2d (a b : ℤ) (hab : 0 < a * a + b * b) (pts : List (ℤ × ℤ)) :
    ∃ (Q : ℤ) (z0 : ℤ) (S0 : ℤ), 0 < Q ∧
      ∀ p ∈ pts, ∃ (P : ℤ), 0 < P ∧ P * P + 1 ≤ Q ∧
        ∀ k l : ℤ,
          let z := z0 + l * S0 + k * Q
          let u := p.1 + a * z + b * l
          let y := p.2 + b * z - a * l
          (P * P + 1) ∣ u - P * y := by
  induction pts with
  | nil =>
    refine ⟨1, 0, 0, by omega, ?_⟩
    intro p hp; contradiction
  | cons hd tl ih =>
    rcases ih with ⟨Q, z_prev, S_prev, hQ_pos, htl⟩
    let D := a * a + b * b
    let P := Q * D
    let M := P * P + 1
    let c := P * Q * (a + P * b) * (hd.1 - P * hd.2)
    let z_next := z_prev * M + c * (1 - M)
    let S := P * Q * (a + P * b) * (b + P * a)
    let S_next := S_prev * M + S * (1 - M)
    have hP_pos : 0 < P := mul_pos hQ_pos hab
    have hM_pos : 1 < M := by dsimp [M]; nlinarith
    have hstep := crt_translate_step a b Q hd.1 hd.2 z_prev
    dsimp only at hstep
    rcases hstep with ⟨hQ_dvd, hhd_eq⟩
    have hkstep := kernel_vector_step a b Q
    dsimp only at hkstep
    rcases hkstep with ⟨hker_eq, _, _⟩
    have hS_dvd : Q ∣ S_next - S_prev := ⟨Q * D ^ 2 * (S_prev - S), by dsimp [S_next, M, P, D]; ring⟩
    refine ⟨Q * M, z_next, S_next, mul_pos hQ_pos (by omega), ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp_tl
    · refine ⟨P, hP_pos, ?_, ?_⟩
      · have : 1 * M ≤ Q * M := mul_le_mul_of_nonneg_right hQ_pos (by omega)
        linarith
      · intro k l
        dsimp
        have hdecomp :
            (p.1 + a * (z_next + l * S_next + k * (Q * M)) + b * l) -
            P * (p.2 + b * (z_next + l * S_next + k * (Q * M)) - a * l) =
            ((p.1 + a * z_next) - P * (p.2 + b * z_next)) +
            l * ((b + S * a) - P * (-a + S * b)) +
            (a - P * b) * (l * (S_prev - S) + k * Q) * M := by
          dsimp [S_next]; ring
        rw [hdecomp, hhd_eq, hker_eq]
        refine ⟨(p.1 - P * p.2) * (1 - P * Q * b * b) + (a - P * b) * (z_prev - c) +
                l * ((b + P * a) * (1 - P * Q * b * b)) +
                (a - P * b) * (l * (S_prev - S) + k * Q), ?_⟩
        ring
    · rcases htl p hp_tl with ⟨P', hP'_pos, hP'_le, hP'_dvd⟩
      refine ⟨P', hP'_pos, ?_, ?_⟩
      · have : Q * 1 ≤ Q * M := mul_le_mul_of_nonneg_left (by omega) (by omega)
        linarith
      · intro k l
        rcases hQ_dvd with ⟨dz, hdz⟩
        rcases hS_dvd with ⟨dS, hdS⟩
        have hz : z_next + l * S_next + k * (Q * M) =
            z_prev + l * S_prev + (dz + l * dS + k * M) * Q := by
          linear_combination hdz + l * hdS
        change (P' * P' + 1) ∣
          (p.1 + a * (z_next + l * S_next + k * (Q * M)) + b * l) -
          P' * (p.2 + b * (z_next + l * S_next + k * (Q * M)) - a * l)
        rw [hz]
        exact hP'_dvd (dz + l * dS + k * M) l

theorem exists_2d_periodic_composite_finset (a b : ℤ) (hab : 0 < a * a + b * b) (F : Finset (ℤ × ℤ)) :
    ∃ (Q : ℤ) (z0 : ℤ) (S0 : ℤ), 0 < Q ∧
      ∀ (k l : ℤ) (u0 y0 : ℤ), (u0, y0) ∈ F →
        let z := z0 + l * S0 + k * Q
        let u := u0 + a * z + b * l
        let y := y0 + b * z - a * l
        Q < u * u + y * y →
        ¬ Prime (⟨u, y⟩ : GaussianInt) := by
  rcases crt_translate_list_2d a b hab F.toList with ⟨Q, z0, S0, hQ_pos, hlist⟩
  refine ⟨Q, z0, S0, hQ_pos, ?_⟩
  intro k l u0 y0 hp
  dsimp only
  intro hnorm
  have hp_list : (u0, y0) ∈ F.toList := Finset.mem_toList.mpr hp
  rcases hlist (u0, y0) hp_list with ⟨P, hP_pos, hP_le, hdvd⟩
  rcases hdvd k l with ⟨m, hm⟩
  exact not_prime_of_P_dvd (k := m) (by linear_combination hm) hP_pos (by linarith)

/-- **First-Octant Lipschitz Barrier Theorem**:
In the first octant `0 ≤ y n ≤ u n`, if `f : ℤ → ℤ` has Lipschitz constant `S` (`|f y' - f y| ≤ S * K`
whenever `|y' - y| ≤ K`), drops below the diagonal at `Y_star` (`f y ≤ y - L_f - 1` for `y ≥ Y_star`
where `L_f = (1 + S) * K`), and `u N0 < f (y N0)`, and the walk avoids `[f (y n), f (y n) + L_f]`
for `0 ≤ y n < Y_star`, then `u n < f (y n)` and `0 ≤ y n < Y_star` for all `n ≥ N0`. -/
lemma first_octant_lipschitz_barrier {u y : ℕ → ℤ} {f : ℤ → ℤ} {N0 : ℕ} {K S Y_star : ℤ}
    (hoct : ∀ n ≥ N0, 0 ≤ y n ∧ y n ≤ u n)
    (hu_step : ∀ n ≥ N0, |u (n + 1) - u n| ≤ K)
    (hy_step : ∀ n ≥ N0, |y (n + 1) - y n| ≤ K)
    (hf_lip : ∀ a b : ℤ, |a - b| ≤ K → |f a - f b| ≤ S * K)
    (hdiag : ∀ w ≥ Y_star, f w ≤ w - (K + S * K) - 1)
    (h0 : u N0 < f (y N0))
    (hwall : ∀ n ≥ N0, 0 ≤ y n → y n < Y_star → ¬ (f (y n) ≤ u n ∧ u n ≤ f (y n) + (K + S * K)))
    (m : ℕ) : u (N0 + m) < f (y (N0 + m)) ∧ 0 ≤ y (N0 + m) ∧ y (N0 + m) < Y_star := by
  induction m with
  | zero =>
    have ho := hoct N0 (le_refl N0)
    have hy_lt : y N0 < Y_star := by
      by_contra hge
      have hd := hdiag (y N0) (by omega)
      have hKS : 0 ≤ K + S * K := by
        have h1 := abs_nonneg (u (N0 + 1) - u N0)
        have h2 := hu_step N0 (le_refl N0)
        have h3 := hf_lip (y (N0 + 1)) (y N0) (hy_step N0 (le_refl N0))
        have h4 := abs_nonneg (f (y (N0 + 1)) - f (y N0))
        omega
      omega
    exact ⟨ by simpa using h0, by simpa using ho.1, by simpa using hy_lt⟩
  | succ m ih =>
    rcases ih with ⟨hu_lt, hy_nonneg, hy_lt⟩
    have hn : N0 ≤ N0 + m := by omega
    have hn1 : N0 ≤ N0 + (m + 1) := by omega
    have ho1 := hoct (N0 + (m + 1)) hn1
    have hus := abs_le.mp (hu_step (N0 + m) hn)
    have hys := hy_step (N0 + m) hn
    have hfs := abs_le.mp (hf_lip (y (N0 + (m + 1))) (y (N0 + m)) hys)
    have hu1_le : u (N0 + (m + 1)) ≤ f (y (N0 + (m + 1))) + (K + S * K) := by
      rw [← add_assoc] at *; omega
    have hy1_lt : y (N0 + (m + 1)) < Y_star := by
      by_contra hge
      have hd := hdiag (y (N0 + (m + 1))) (by omega)
      omega
    have hw := hwall (N0 + (m + 1)) hn1 ho1.1 hy1_lt
    exact ⟨by omega, ho1.1, hy1_lt⟩

/-- **Unconditional First-Quadrant Exclusion Lemma**:
In the region `u ≥ 1, y ≥ 2`, for ANY `P ≥ 1` (with NO external bound `P^2 + 1 < u^2 + y^2`),
`u - P * y = k * (P^2 + 1)` automatically implies `P^2 + 1 < u^2 + y^2` and `¬ Prime ⟨u, y⟩`. -/
lemma not_prime_of_P_dvd_first_quadrant {u y P k : ℤ}
    (hu : 1 ≤ u) (hy : 2 ≤ y) (hP : 1 ≤ P)
    (heq : u - P * y = k * (P * P + 1)) :
    ¬ Prime (⟨u, y⟩ : GaussianInt) := by
  by_cases hk : k = 0
  · subst hk
    have hu_ge : 2 * P ≤ u := by nlinarith
    have hnorm : P * P + 1 < u * u + y * y := by nlinarith
    exact not_prime_of_P_dvd heq (by omega) hnorm
  · have hbez : 0 * P + 1 * 1 = (1 : ℤ) := by ring
    have hdvd : 1 * u - P * y = k * (P * P + 1 * 1) := by linear_combination heq
    exact not_prime_of_linear_dvd_first_quadrant hbez hdvd (by nlinarith)
      (by omega) (by omega) (by omega) (by omega) hk

/-- **Unconditional First-Octant Positive Linear Exclusion**:
For any coprime `0 < B < A` (`r * A + s * B = 1`) and any `(u, y)` in the first octant `0 ≤ y ≤ u`
with `1 ≤ u`, `(A^2 + B^2) ∣ (B * u + A * y)` unconditionally implies `¬ Prime ⟨u, y⟩` (even for `k = 0` or `y = 0`). -/
lemma not_prime_of_add_linear_dvd_first_octant {A B r s u y k : ℤ}
    (hbez : r * A + s * B = 1)
    (hdvd : B * u + A * y = k * (A * A + B * B))
    (hB : 0 < B) (hBA : B < A) (hu : 1 ≤ u) (hy0 : 0 ≤ y) (hyu : y ≤ u) :
    ¬ Prime (⟨u, y⟩ : GaussianInt) := by
  have hpos : 0 < B * u + A * y := by nlinarith
  have hAB : 1 < A * A + B * B := by nlinarith
  have hk_pos : 1 ≤ k := by nlinarith
  have hk2 : 1 ≤ k * k := by nlinarith
  have hdiff : 1 ≤ A * u - B * y := by nlinarith
  have hdiff2 : 1 ≤ (A * u - B * y) ^ 2 := by nlinarith
  have hlag := lagrange_identity A (-B) u y
  have hw2 : (A * A + B * B) ^ 2 ≤ (B * u + A * y) ^ 2 := by
    rw [hdvd]; nlinarith
  have hnorm : A * A + (-B) * (-B) < u * u + y * y := by nlinarith
  have hbez' : r * A + (-s) * (-B) = 1 := by linear_combination hbez
  have hdvd' : (-B) * u - A * y = (-k) * (A * A + (-B) * (-B)) := by
    linear_combination -hdvd
  exact not_prime_of_linear_dvd hbez' hdvd' (by nlinarith) hnorm

/-- **Level-Set Barrier Induction Lemma**:
If `Φ : ℤ × ℤ → ℤ` changes by at most `L` along each step `(u n, y n) → (u (n + 1), y (n + 1))`
for `n ≥ N0`, starts with `Φ (u N0, y N0) < 0`, and avoids `[0, L - 1]` for all `n ≥ N0`,
then `Φ (u n, y n) < 0` for all `n ≥ N0`. -/
lemma level_set_barrier {u y : ℕ → ℤ} {Φ : ℤ × ℤ → ℤ} {N0 : ℕ} {L : ℤ}
    (hstep : ∀ n ≥ N0, Φ (u (n + 1), y (n + 1)) - Φ (u n, y n) ≤ L)
    (h0 : Φ (u N0, y N0) < 0)
    (hwall : ∀ n ≥ N0, ¬ (0 ≤ Φ (u n, y n) ∧ Φ (u n, y n) < L))
    (m : ℕ) : Φ (u (N0 + m), y (N0 + m)) < 0 := by
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    have hn : N0 ≤ N0 + m := by omega
    have hn1 : N0 ≤ N0 + (m + 1) := by omega
    have hs := hstep (N0 + m) hn
    have hw := hwall (N0 + m + 1) (by omega)
    rw [← add_assoc]
    omega

/-- **Local Strip Trapping Theorem**:
For any non-zero `(a, b) ∈ ℤ²` and any strip half-width `H : ℤ`, there exist a threshold `N1 : ℕ`
and a bound `Z_max : ℤ` (`0 < Z_max`) such that for ANY starting index `n0 ≥ N1` and any duration `m : ℕ`,
if the walk remains within `± H` of `b * (x n0).re - a * (x n0).im` throughout `[n0, n0 + m]`,
then its longitudinal coordinate `z n = a * (x n).re + b * (x n).im` changes by less than `Z_max`. -/
theorem local_strip_trapping {x : ℕ → GaussianInt} {C : ℤ}
    (hinj : Function.Injective x)
    (hwalk : ∀ n, Prime (x n) ∧ (x (n + 1) - x n).norm < C)
    (a b : ℤ) (hab : 0 < a * a + b * b) (H : ℤ) :
    ∃ (N1 : ℕ) (Z_max : ℤ), 0 < Z_max ∧
      ∀ (n0 : ℕ), N1 ≤ n0 → ∀ (m : ℕ),
        (∀ j ≤ m, |(b * (x (n0 + j)).re - a * (x (n0 + j)).im) - (b * (x n0).re - a * (x n0).im)| ≤ H) →
        |(a * (x (n0 + m)).re + b * (x (n0 + m)).im) - (a * (x n0).re + b * (x n0).im)| < Z_max := by
  let D := a * a + b * b
  let L := D * |C| + 1
  have hL_pos : 0 < L := by dsimp [L, D]; nlinarith [abs_nonneg C]
  let z : ℕ → ℤ := fun n => a * (x n).re + b * (x n).im
  let w : ℕ → ℤ := fun n => b * (x n).re - a * (x n).im
  have hz_step : ∀ n, |z (n + 1) - z n| ≤ L := by
    intro n
    have hstep_norm := (hwalk n).2
    have hnorm_sub : (x (n + 1) - x n).norm =
        ((x (n + 1)).re - (x n).re) * ((x (n + 1)).re - (x n).re) +
        ((x (n + 1)).im - (x n).im) * ((x (n + 1)).im - (x n).im) := by
      rw [norm_eq_sq_add_sq]; simp
    have hlag := lagrange_identity a b ((x (n + 1)).re - (x n).re) ((x (n + 1)).im - (x n).im)
    have hdz : z (n + 1) - z n = a * ((x (n + 1)).re - (x n).re) + b * ((x (n + 1)).im - (x n).im) := by
      dsimp [z]; ring
    have hsq : (z (n + 1) - z n) * (z (n + 1) - z n) ≤ L * L := by
      have hnonneg : 0 ≤ (b * ((x (n + 1)).re - (x n).re) - a * ((x (n + 1)).im - (x n).im)) ^ 2 := sq_nonneg _
      have hC_le : (x (n + 1) - x n).norm ≤ |C| := le_of_lt (lt_of_lt_of_le hstep_norm (le_abs_self C))
      dsimp [L, D]
      nlinarith
    exact abs_le_of_sq_le_sq (by linarith) hsq
  let RF := |H| + L + 2 * D
  let F : Finset (ℤ × ℤ) := Finset.Icc (-RF) RF ×ˢ Finset.Icc (-RF) RF
  have hF_mem : ∀ u0 y0 : ℤ, (|u0| ≤ RF ∧ |y0| ≤ RF) → (u0, y0) ∈ F := by
    intro u0 y0 ⟨h1, h2⟩
    simp only [F, Finset.mem_product, Finset.mem_Icc]
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  rcases exists_2d_periodic_composite_finset a b hab F with ⟨Q, z0, S0, hQ_pos, hcomp⟩
  rcases eventually_norm_gt hinj Q with ⟨N1, hN1⟩
  have hDQ_pos : 0 < D * Q := mul_pos hab hQ_pos
  refine ⟨N1, 3 * (D * Q), by omega, ?_⟩
  intro n0 hn0 m hstay
  change ∀ j ≤ m, |w (n0 + j) - w n0| ≤ H at hstay
  let l := (w n0) / D
  have hD_pos : 0 < D := hab
  have hdiv_w := Int.mul_ediv_add_emod (w n0) D
  have hmod_w0 := Int.emod_nonneg (w n0) (by omega : D ≠ 0)
  have hmod_w1 := Int.emod_lt_of_pos (w n0) hD_pos
  have hwall : ∀ k : ℤ, ∀ j ≤ m, ¬ (|z (n0 + j) - D * (z0 + l * S0 + k * Q)| ≤ L) := by
    intro k j hj hle
    let z_shift := z0 + l * S0 + k * Q
    let u0 := (x (n0 + j)).re - a * z_shift - b * l
    let y0 := (x (n0 + j)).im - b * z_shift + a * l
    have h1 : a * u0 + b * y0 = z (n0 + j) - D * z_shift := by dsimp [u0, y0, z, D]; ring
    have h2 : b * u0 - a * y0 = w (n0 + j) - D * l := by dsimp [u0, y0, w, D]; ring
    have hw_j := abs_le.mp ((hstay j hj).trans (le_abs_self H))
    have hw_le' : |b * u0 - a * y0| ≤ |H| + D := by
      rw [h2, abs_le]
      change D * l + (w n0) % D = w n0 at hdiv_w
      refine ⟨by omega, by omega⟩
    have hmem : (u0, y0) ∈ F := by
      apply hF_mem
      have hz_le : |a * u0 + b * y0| ≤ L := by rw [h1]; exact hle
      exact abs_re_im_le_of_lagrange hab hz_le hw_le' (by dsimp [RF]; linarith)
    have hre : u0 + a * z_shift + b * l = (x (n0 + j)).re := by dsimp [u0]; ring
    have him : y0 + b * z_shift - a * l = (x (n0 + j)).im := by dsimp [y0]; ring
    have hnorm_gt : Q < (u0 + a * z_shift + b * l) * (u0 + a * z_shift + b * l) +
        (y0 + b * z_shift - a * l) * (y0 + b * z_shift - a * l) := by
      rw [hre, him, ← norm_eq_sq_add_sq]
      exact hN1 (n0 + j) (by omega)
    have hnot_prime := hcomp k l u0 y0 hmem hnorm_gt
    have hx_eq : (⟨u0 + a * z_shift + b * l, y0 + b * z_shift - a * l⟩ : GaussianInt) = x (n0 + j) := by
      ext
      · exact hre
      · exact him
    rw [hx_eq] at hnot_prime
    exact hnot_prime (hwalk (n0 + j)).1
  let X := z n0 - D * (z0 + l * S0)
  let q := X / (D * Q)
  have hdiv_z := Int.mul_ediv_add_emod X (D * Q)
  have hmod_z0 := Int.emod_nonneg X (by omega : D * Q ≠ 0)
  have hmod_z1 := Int.emod_lt_of_pos X hDQ_pos
  change (D * Q) * q + X % (D * Q) = X at hdiv_z
  let k1 := q - 1
  let k2 := q + 2
  let Z1 := D * (z0 + l * S0 + k1 * Q)
  let Z2 := D * (z0 + l * S0 + k2 * Q)
  have hZ1_eq : Z1 = D * (z0 + l * S0) + (D * Q) * q - D * Q := by dsimp [Z1, k1]; ring
  have hZ2_eq : Z2 = D * (z0 + l * S0) + (D * Q) * q + 2 * (D * Q) := by dsimp [Z2, k2]; ring
  have hX_eq : X = z n0 - D * (z0 + l * S0) := rfl
  have hZ1_lt : Z1 < z n0 := by linarith
  have hZ2_gt : z n0 < Z2 := by linarith
  have htrap : ∀ j ≤ m, Z1 < z (n0 + j) ∧ z (n0 + j) < Z2 := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using ⟨hZ1_lt, hZ2_gt⟩
    | succ j ih =>
      intro hj1
      rcases ih (by omega) with ⟨hj_gt, hj_lt⟩
      have hstep := abs_le.mp (hz_step (n0 + j))
      have hw1 := hwall k1 (j + 1) hj1
      have hw2 := hwall k2 (j + 1) hj1
      rw [← add_assoc] at hw1 hw2 ⊢
      have hnot1 : ¬ (z (n0 + j + 1) ≤ Z1 + L) := by
        intro hle; apply hw1; rw [abs_le]; refine ⟨by omega, by omega⟩
      have hnot2 : ¬ (Z2 - L ≤ z (n0 + j + 1)) := by
        intro hge; apply hw2; rw [abs_le]; refine ⟨by omega, by omega⟩
      omega
  rcases htrap m (le_refl m) with ⟨hm1, hm2⟩
  rw [abs_lt]
  change - (3 * (D * Q)) < z (n0 + m) - z n0 ∧ z (n0 + m) - z n0 < 3 * (D * Q)
  refine ⟨by omega, by omega⟩

/-- **Universal Norm Coprimality Theorem**:
For ANY integer `M ≥ 1` and ANY Gaussian prime `z = ⟨u, y⟩` with `M * M < z.norm`
(including on the real and imaginary axes `u = 0` or `y = 0`!),
`Nat.Coprime z.norm.natAbs M.natAbs` holds (`gcd(u^2 + y^2, M) = 1`). -/
theorem coprime_norm_of_prime {z : GaussianInt} {M : ℤ}
    (hM : 1 ≤ M) (hnorm : M * M < z.norm) (hp : Prime z) :
    Nat.Coprime z.norm.natAbs M.natAbs := by
  by_contra hnot
  set g := Nat.gcd z.norm.natAbs M.natAbs
  have hg_ne_one : g ≠ 1 := hnot
  have hM_pos : 0 < M.natAbs := Int.natAbs_pos.mpr (by omega)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hM_pos
  have hg_gt_one : 1 < g := by omega
  set p := g.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd_g : p ∣ g := Nat.minFac_dvd g
  have hp_dvd_norm_nat : p ∣ z.norm.natAbs := dvd_trans hp_dvd_g (Nat.gcd_dvd_left _ _)
  have hp_dvd_M_nat : p ∣ M.natAbs := dvd_trans hp_dvd_g (Nat.gcd_dvd_right _ _)
  have hp_le_M : (p : ℤ) ≤ M := by
    have h1 : p ≤ M.natAbs := Nat.le_of_dvd hM_pos hp_dvd_M_nat
    omega
  have hp_gt_one : (1 : ℤ) < p := by exact_mod_cast hp_prime.one_lt
  have hp_dvd_norm : (p : ℤ) ∣ z.norm := by
    exact Int.ofNat_dvd_left.mpr hp_dvd_norm_nat
  rw [norm_eq_sq_add_sq] at hp_dvd_norm hnorm
  by_cases hu : z.re = 0
  · rw [hu] at hp_dvd_norm hnorm
    have hy2 : (p : ℤ) ∣ z.im ^ 2 := by
      convert hp_dvd_norm using 1; ring
    have hy_dvd_nat : p ∣ z.im.natAbs ^ 2 := by
      rw [← Int.natAbs_pow]
      exact Int.ofNat_dvd_left.mp hy2
    have hp_dvd_im_nat : p ∣ z.im.natAbs := hp_prime.dvd_of_dvd_pow hy_dvd_nat
    rcases Int.ofNat_dvd_left.mpr hp_dvd_im_nat with ⟨m, hm⟩
    have hm2 : 1 < m * m := by
      have : M * M < (p * m) * (p * m) := by rw [← hm]; linarith
      have : (p : ℤ) * p ≤ M * M := mul_le_mul hp_le_M hp_le_M (by omega) (by omega)
      nlinarith
    have hfac : z = ⟨p, 0⟩ * ⟨0, m⟩ := by
      ext
      · simp [hu]
      · simp [hm]
    have h1 : ¬ IsUnit (⟨p, 0⟩ : GaussianInt) := by
      apply not_isUnit_of_norm_gt_one; rw [norm_mk]; nlinarith
    have h2 : ¬ IsUnit (⟨0, m⟩ : GaussianInt) := by
      apply not_isUnit_of_norm_gt_one; rw [norm_mk]; omega
    rcases hp.irreducible.isUnit_or_isUnit hfac with hu1 | hu2
    · exact h1 hu1
    · exact h2 hu2
  · by_cases hy : z.im = 0
    · rw [hy] at hp_dvd_norm hnorm
      have hu2 : (p : ℤ) ∣ z.re ^ 2 := by
        convert hp_dvd_norm using 1; ring
      have hu_dvd_nat : p ∣ z.re.natAbs ^ 2 := by
        rw [← Int.natAbs_pow]
        exact Int.ofNat_dvd_left.mp hu2
      have hp_dvd_re_nat : p ∣ z.re.natAbs := hp_prime.dvd_of_dvd_pow hu_dvd_nat
      rcases Int.ofNat_dvd_left.mpr hp_dvd_re_nat with ⟨m, hm⟩
      have hm2 : 1 < m * m := by
        have : M * M < (p * m) * (p * m) := by rw [← hm]; linarith
        have : (p : ℤ) * p ≤ M * M := mul_le_mul hp_le_M hp_le_M (by omega) (by omega)
        nlinarith
      have hfac : z = ⟨p, 0⟩ * ⟨m, 0⟩ := by
        ext
        · simp [hm]
        · simp [hy]
      have h1 : ¬ IsUnit (⟨p, 0⟩ : GaussianInt) := by
        apply not_isUnit_of_norm_gt_one; rw [norm_mk]; nlinarith
      have h2 : ¬ IsUnit (⟨m, 0⟩ : GaussianInt) := by
        apply not_isUnit_of_norm_gt_one; rw [norm_mk]; omega
      rcases hp.irreducible.isUnit_or_isUnit hfac with hu1 | hu2
      · exact h1 hu1
      · exact h2 hu2
    · rcases hp_dvd_norm with ⟨m, hm⟩
      have hm_gt_one : 1 < m := by
        have : (p : ℤ) * 1 ≤ M * M := by nlinarith
        nlinarith
      have hnot_p := not_prime_of_dvd_norm_off_axis hu hy hp_gt_one hm_gt_one hm
      exact hnot_p hp

/-- **Linear-in-`a` Universal Strip Trapping Theorem**:
For ANY strip half-width `H0 : ℤ`, there exist a uniform threshold `N1 : ℕ` and a uniform period
constant `Q : ℤ` (`0 < Q`, both **completely independent of the slope `(a, b)`**!) such that
for ANY coprime `(a, b)` (`r * a + s * b = 1`) with `Q ≤ a` and `|b| ≤ a`, no walk segment starting
at `n0 ≥ N1` can remain within `|b * Δu - a * Δy| ≤ a * |H0|` while moving horizontally by `3 * a * Q`. -/
theorem linear_in_a_strip_trapping {x : ℕ → GaussianInt} {C : ℤ}
    (hinj : Function.Injective x)
    (hwalk : ∀ n, Prime (x n) ∧ (x (n + 1) - x n).norm < C)
    (H0 : ℤ) :
    ∃ (N1 : ℕ) (Q : ℤ), 0 < Q ∧
      ∀ (a b r s : ℤ), r * a + s * b = 1 → Q ≤ a → |b| ≤ a →
      ∀ (n0 : ℕ), N1 ≤ n0 → ∀ (m : ℕ),
        (∀ j ≤ m, |(b * (x (n0 + j)).re - a * (x (n0 + j)).im) - (b * (x n0).re - a * (x n0).im)| ≤ a * |H0|) →
        |(x (n0 + m)).re - (x n0).re| < 3 * (a * Q) := by
  let K := |C| + 1
  have hK_pos : 0 < K := by dsimp [K]; linarith [abs_nonneg C]
  have hu_step : ∀ n, |(x (n + 1)).re - (x n).re| ≤ K := by
    intro n
    have hstep_norm := (hwalk n).2
    have hnorm_sub : (x (n + 1) - x n).norm =
        ((x (n + 1)).re - (x n).re) * ((x (n + 1)).re - (x n).re) +
        ((x (n + 1)).im - (x n).im) * ((x (n + 1)).im - (x n).im) := by
      rw [norm_eq_sq_add_sq]; simp
    have hsq : ((x (n + 1)).re - (x n).re) * ((x (n + 1)).re - (x n).re) ≤ K * K := by
      have hC_le : (x (n + 1) - x n).norm ≤ |C| := le_of_lt (lt_of_lt_of_le hstep_norm (le_abs_self C))
      have h_im_sq : 0 ≤ ((x (n + 1)).im - (x n).im) * ((x (n + 1)).im - (x n).im) := mul_self_nonneg _
      dsimp [K]
      nlinarith [abs_nonneg C]
    exact abs_le_of_sq_le_sq (by linarith) hsq
  let Ry := |H0| + K + 2
  let F : Finset (ℤ × ℤ) := Finset.Icc (-K) K ×ˢ Finset.Icc (-Ry) Ry
  have hF_mem : ∀ u0 y0 : ℤ, (|u0| ≤ K ∧ |y0| ≤ Ry) → (u0, y0) ∈ F := by
    intro u0 y0 ⟨h1, h2⟩
    simp only [F, Finset.mem_product, Finset.mem_Icc]
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  rcases exists_2d_periodic_composite_finset 1 0 (by omega) F with ⟨Q, z0, S0, hQ_pos, hcomp⟩
  rcases eventually_norm_gt hinj Q with ⟨N1, hN1⟩
  refine ⟨N1, Q, hQ_pos, ?_⟩
  intro a b r s hbez haQ hba n0 hn0 m hstay
  have ha_pos : 0 < a := lt_of_lt_of_le hQ_pos haQ
  have haQ_pos : 0 < a * Q := mul_pos ha_pos hQ_pos
  let w : ℕ → ℤ := fun n => b * (x n).re - a * (x n).im
  change ∀ j ≤ m, |w (n0 + j) - w n0| ≤ a * |H0| at hstay
  let g : ℤ := Int.gcd (a + b * S0) Q
  have hg_dvd_Q : g ∣ Q := Int.gcd_dvd_right (a + b * S0) Q
  have hg_pos : 0 < g := by
    have h_ne : g ≠ 0 := by
      intro h0
      apply ne_of_gt hQ_pos
      exact eq_zero_of_zero_dvd (h0 ▸ hg_dvd_Q)
    have h_nonneg : 0 ≤ g := Int.natCast_nonneg _
    omega
  have hg_le_Q : g ≤ Q := Int.le_of_dvd hQ_pos hg_dvd_Q
  have hg_le_a : g ≤ a := le_trans hg_le_Q haQ
  let u1 := Int.gcdA (a + b * S0) Q
  let v1 := Int.gcdB (a + b * S0) Q
  have hbez_g : g = (a + b * S0) * u1 + Q * v1 := Int.gcd_eq_gcd_ab (a + b * S0) Q
  let y1 := u1 + v1 * r * Q
  let k1 := v1 * (r * S0 - s)
  have hyk1 : (a + b * S0) * y1 - (b * Q) * k1 = g := by
    dsimp [y1, k1]
    linear_combination -hbez_g + Q * v1 * hbez
  let c := b * z0 - w n0
  let qc := c / g
  have hdiv_c := Int.mul_ediv_add_emod c g
  have hmod_c0 := Int.emod_nonneg c (by omega : g ≠ 0)
  have hmod_c1 := Int.emod_lt_of_pos c hg_pos
  change g * qc + c % g = c at hdiv_c
  let y_star := qc * y1
  let k_star := qc * k1
  let u_star := z0 - y_star * S0 + k_star * Q
  have h_base : b * u_star - a * y_star - w n0 = c % g := by
    have h1 : (a + b * S0) * y_star - (b * Q) * k_star = g * qc := by
      dsimp [y_star, k_star]
      linear_combination qc * hyk1
    have h2 : b * u_star - a * y_star - w n0 = c - ((a + b * S0) * y_star - (b * Q) * k_star) := by
      dsimp [u_star, c]; ring
    omega
  have hwall : ∀ M_idx : ℤ, ∀ j ≤ m, ¬ (|(x (n0 + j)).re - (u_star + M_idx * (a * Q))| ≤ K) := by
    intro M_idx j hj hle
    let yM := y_star + M_idx * (b * Q)
    let lM := -yM
    let kM := k_star + M_idx * (a + b * S0)
    let z_shift := z0 + lM * S0 + kM * Q
    have hz_eq : z_shift = u_star + M_idx * (a * Q) := by
      dsimp [z_shift, lM, yM, kM, u_star]; ring
    let u0 := (x (n0 + j)).re - z_shift
    let y0 := (x (n0 + j)).im - yM
    have hu0_le : |u0| ≤ K := by dsimp [u0]; rw [hz_eq]; exact hle
    have hay0_eq : a * y0 = b * u0 + (b * u_star - a * y_star - w n0) - (w (n0 + j) - w n0) := by
      dsimp [u0, y0, z_shift, lM, yM, kM, u_star, w]; ring
    have hbu0 : |b * u0| ≤ a * K := by
      rw [abs_mul]
      exact mul_le_mul hba hu0_le (abs_nonneg u0) (by omega)
    have h_rem_le : |b * u_star - a * y_star - w n0| ≤ a := by
      rw [h_base, abs_of_nonneg hmod_c0]
      omega
    have hw_j := hstay j hj
    have hay0_le : |a * y0| ≤ a * Ry := by
      rw [hay0_eq]
      have h1 := abs_le.mp hbu0
      have h2 := abs_le.mp h_rem_le
      have h3 := abs_le.mp hw_j
      rw [abs_le]
      dsimp [Ry]
      refine ⟨by linarith, by linarith⟩
    have hy0_le : |y0| ≤ Ry := by
      rw [abs_mul, abs_of_pos ha_pos] at hay0_le
      exact le_of_mul_le_mul_left hay0_le ha_pos
    have hmem : (u0, y0) ∈ F := hF_mem u0 y0 ⟨hu0_le, hy0_le⟩
    have hre : u0 + 1 * z_shift + 0 * lM = (x (n0 + j)).re := by dsimp [u0]; ring
    have him : y0 + 0 * z_shift - 1 * lM = (x (n0 + j)).im := by dsimp [y0, lM]; ring
    have hnorm_gt : Q < (u0 + 1 * z_shift + 0 * lM) * (u0 + 1 * z_shift + 0 * lM) +
        (y0 + 0 * z_shift - 1 * lM) * (y0 + 0 * z_shift - 1 * lM) := by
      rw [hre, him, ← norm_eq_sq_add_sq]
      exact hN1 (n0 + j) (by omega)
    have hnot_prime := hcomp kM lM u0 y0 hmem hnorm_gt
    have hx_eq : (⟨u0 + 1 * z_shift + 0 * lM, y0 + 0 * z_shift - 1 * lM⟩ : GaussianInt) = x (n0 + j) := by
      ext
      · exact hre
      · exact him
    rw [hx_eq] at hnot_prime
    exact hnot_prime (hwalk (n0 + j)).1
  let X := (x n0).re - u_star
  let q := X / (a * Q)
  have hdiv_u := Int.mul_ediv_add_emod X (a * Q)
  have hmod_u0 := Int.emod_nonneg X (by omega : a * Q ≠ 0)
  have hmod_u1 := Int.emod_lt_of_pos X haQ_pos
  change (a * Q) * q + X % (a * Q) = X at hdiv_u
  let M1 := q - 1
  let M2 := q + 2
  let U1 := u_star + M1 * (a * Q)
  let U2 := u_star + M2 * (a * Q)
  have hU1_eq : U1 = u_star + (a * Q) * q - a * Q := by dsimp [U1, M1]; ring
  have hU2_eq : U2 = u_star + (a * Q) * q + 2 * (a * Q) := by dsimp [U2, M2]; ring
  have hX_eq : X = (x n0).re - u_star := rfl
  have hU1_lt : U1 < (x n0).re := by linarith
  have hU2_gt : (x n0).re < U2 := by linarith
  have htrap : ∀ j ≤ m, U1 < (x (n0 + j)).re ∧ (x (n0 + j)).re < U2 := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using ⟨hU1_lt, hU2_gt⟩
    | succ j ih =>
      intro hj1
      rcases ih (by omega) with ⟨hj_gt, hj_lt⟩
      have hstep := abs_le.mp (hu_step (n0 + j))
      have hw1 := hwall M1 (j + 1) hj1
      have hw2 := hwall M2 (j + 1) hj1
      rw [← add_assoc] at hw1 hw2 ⊢
      have hnot1 : ¬ ((x (n0 + j + 1)).re ≤ U1 + K) := by
        intro hle; apply hw1; rw [abs_le]; refine ⟨by omega, by omega⟩
      have hnot2 : ¬ (U2 - K ≤ (x (n0 + j + 1)).re) := by
        intro hge; apply hw2; rw [abs_le]; refine ⟨by omega, by omega⟩
      omega
  rcases htrap m (le_refl m) with ⟨hm1, hm2⟩
  rw [abs_lt]
  refine ⟨by linarith, by linarith⟩

/-- **Off-Axis Coordinate Coprimality Lemma**:
Every off-axis Gaussian prime `⟨u, y⟩` (`u ≠ 0, y ≠ 0`) is a primitive lattice point:
`Nat.Coprime u.natAbs y.natAbs` (`Int.gcd u y = 1`). -/
lemma coprime_re_im_of_prime_off_axis {u y : ℤ}
    (hu : u ≠ 0) (hy : y ≠ 0) (hp : Prime (⟨u, y⟩ : GaussianInt)) :
    Nat.Coprime u.natAbs y.natAbs := by
  by_contra hnot
  set g : ℤ := (Int.gcd u y : ℤ)
  have hg_ne_one : Int.gcd u y ≠ 1 := hnot
  have hu_pos : 0 < u.natAbs := Int.natAbs_pos.mpr hu
  have hg_pos_nat : 0 < Int.gcd u y := Nat.gcd_pos_of_pos_left _ hu_pos
  have hg_gt_one : 1 < g := by omega
  have hdvd_u : g ∣ u := Int.gcd_dvd_left u y
  have hdvd_y : g ∣ y := Int.gcd_dvd_right u y
  rcases hdvd_u with ⟨a, ha⟩
  rcases hdvd_y with ⟨b, hb⟩
  have ha_ne : a ≠ 0 := by intro h0; apply hu; rw [ha, h0, mul_zero]
  have hb_ne : b ≠ 0 := by intro h0; apply hy; rw [hb, h0, mul_zero]
  have hg2 : 1 < g * g := by nlinarith
  exact not_prime_of_common_dvd_off_axis ha hb ha_ne hb_ne hg2 hp

/-- **First-Quadrant Ray Injectivity Theorem**:
At most one Gaussian prime lies on any open ray from the origin in the first quadrant:
if `1 ≤ u1, 1 ≤ y1, 1 ≤ u2, 1 ≤ y2`, `Prime ⟨u1, y1⟩`, `Prime ⟨u2, y2⟩`, and `u1 * y2 = y1 * u2`,
then `u1 = u2 ∧ y1 = y2`. -/
theorem first_quadrant_prime_ray_injective {u1 y1 u2 y2 : ℤ}
    (hu1 : 1 ≤ u1) (hy1 : 1 ≤ y1) (hu2 : 1 ≤ u2) (hy2 : 1 ≤ y2)
    (hp1 : Prime (⟨u1, y1⟩ : GaussianInt)) (hp2 : Prime (⟨u2, y2⟩ : GaussianInt))
    (hray : u1 * y2 = y1 * u2) :
    u1 = u2 ∧ y1 = y2 := by
  have hcop1 := coprime_re_im_of_prime_off_axis (by omega) (by omega) hp1
  have hcop2 := coprime_re_im_of_prime_off_axis (by omega) (by omega) hp2
  have hray_nat : u1.natAbs * y2.natAbs = y1.natAbs * u2.natAbs := by
    zify
    rw [abs_of_pos (by omega), abs_of_pos (by omega), abs_of_pos (by omega), abs_of_pos (by omega)]
    exact hray
  have hdvd12 : u1.natAbs ∣ u2.natAbs := by
    apply hcop1.dvd_of_dvd_mul_left
    exact ⟨y2.natAbs, by linarith⟩
  have hdvd21 : u2.natAbs ∣ u1.natAbs := by
    apply hcop2.dvd_of_dvd_mul_left
    exact ⟨y1.natAbs, by linarith⟩
  have hu_eq_nat : u1.natAbs = u2.natAbs := Nat.dvd_antisymm hdvd12 hdvd21
  have hu_eq : u1 = u2 := by omega
  have hy_eq : y1 = y2 := by nlinarith
  exact ⟨hu_eq, hy_eq⟩

/-- **Off-Axis Prime Norm Theorem**:
Every off-axis Gaussian prime `z = ⟨u, y⟩` (`u ≠ 0, y ≠ 0`) has rational prime norm:
`Nat.Prime (⟨u, y⟩ : GaussianInt).norm.natAbs`. -/
theorem norm_natPrime_of_prime_off_axis {u y : ℤ}
    (hu : u ≠ 0) (hy : y ≠ 0) (hp : Prime (⟨u, y⟩ : GaussianInt)) :
    Nat.Prime (⟨u, y⟩ : GaussianInt).norm.natAbs := by
  set n := (⟨u, y⟩ : GaussianInt).norm.natAbs
  have hnorm_eq : (⟨u, y⟩ : GaussianInt).norm = u * u + y * y := norm_mk u y
  have hu2 : 1 ≤ u * u := by
    rcases lt_trichotomy u 0 with h | rfl | h
    · nlinarith
    · contradiction
    · nlinarith
  have hy2 : 1 ≤ y * y := by
    rcases lt_trichotomy y 0 with h | rfl | h
    · nlinarith
    · contradiction
    · nlinarith
  have hn_ge_two : 2 ≤ n := by
    have : 2 ≤ (⟨u, y⟩ : GaussianInt).norm := by linarith
    omega
  by_contra hnot_prime
  set p := n.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  rcases hp_dvd with ⟨m, hm⟩
  have hp_gt_one : 1 < p := hp_prime.one_lt
  have hm_gt_one : 1 < m := by
    by_contra hm_le
    interval_cases m
    · omega
    · rw [mul_one] at hm
      rw [hm] at hnot_prime
      exact hnot_prime hp_prime
  have hnorm_prod : u * u + y * y = (p : ℤ) * (m : ℤ) := by
    have h1 : ((n : ℕ) : ℤ) = (p : ℤ) * (m : ℤ) := by exact_mod_cast hm
    have h2 : ((n : ℕ) : ℤ) = u * u + y * y := by
      dsimp [n]
      rw [Int.natAbs_of_nonneg (by linarith), hnorm_eq]
    linarith
  exact not_prime_of_dvd_norm_off_axis hu hy (by exact_mod_cast hp_gt_one) (by exact_mod_cast hm_gt_one) hnorm_prod hp

/-- **1-to-1 Norm Theorem for First-Octant Gaussian Primes**:
In the first octant `1 ≤ y ≤ u`, the Gaussian norm `z.norm = u^2 + y^2` is strictly 1-to-1
on Gaussian primes: if `Prime ⟨u1, y1⟩`, `Prime ⟨u2, y2⟩`, and `u1^2 + y1^2 = u2^2 + y2^2`,
then `u1 = u2 ∧ y1 = y2`. -/
theorem first_octant_prime_eq_of_norm_eq {u1 y1 u2 y2 : ℤ}
    (hy1 : 1 ≤ y1) (hu1 : y1 ≤ u1) (hy2 : 1 ≤ y2) (hu2 : y2 ≤ u2)
    (hp1 : Prime (⟨u1, y1⟩ : GaussianInt)) (hp2 : Prime (⟨u2, y2⟩ : GaussianInt))
    (hnorm : (⟨u1, y1⟩ : GaussianInt).norm = (⟨u2, y2⟩ : GaussianInt).norm) :
    u1 = u2 ∧ y1 = y2 := by
  rw [norm_mk, norm_mk] at hnorm
  have hcop1 := coprime_re_im_of_prime_off_axis (by omega) (by omega) hp1
  by_cases hdiag1 : y1 = u1
  · subst hdiag1
    have hu1_eq_one : y1 = 1 := by
      have : y1.natAbs = 1 := by simpa using hcop1
      omega
    subst hu1_eq_one
    exact ⟨by nlinarith, by nlinarith⟩
  · have hyu1_lt : y1 < u1 := by omega
    have hbez1 : Int.gcdA u1 y1 * u1 + Int.gcdB u1 y1 * y1 = 1 := by
      have h1 := Int.gcd_eq_gcd_ab u1 y1
      have h2 : (Int.gcd u1 y1 : ℤ) = 1 := by exact_mod_cast hcop1
      linarith
    set p_nat := (⟨u1, y1⟩ : GaussianInt).norm.natAbs
    have hp_prime : Nat.Prime p_nat := norm_natPrime_of_prime_off_axis (by omega) (by omega) hp1
    set p : ℤ := u1 * u1 + y1 * y1
    have hp_eq : (p_nat : ℤ) = p := by
      dsimp [p_nat, p]
      rw [norm_mk, Int.natAbs_of_nonneg (by nlinarith)]
    have hdiff_prod : (y1 * u2 - u1 * y2) * (y1 * u2 + u1 * y2) = p * (y1 * y1 - y2 * y2) := by
      dsimp [p]
      linear_combination -(y1 * y1) * hnorm
    have hdvd_nat : p_nat ∣ (y1 * u2 - u1 * y2).natAbs * (y1 * u2 + u1 * y2).natAbs := by
      rw [← Int.natAbs_mul]
      apply Int.ofNat_dvd_left.mp
      rw [hp_eq, hdiff_prod]
      exact ⟨y1 * y1 - y2 * y2, rfl⟩
    rcases hp_prime.dvd_mul.mp hdvd_nat with hdvd_minus | hdvd_plus
    · rcases Int.ofNat_dvd_left.mpr hdvd_minus with ⟨k, hk⟩
      rw [hp_eq] at hk
      by_cases hk0 : k = 0
      · subst hk0
        have hray : u1 * y2 = y1 * u2 := by linarith
        exact first_quadrant_prime_ray_injective (by omega) hy1 (by omega) hy2 hp1 hp2 hray
      · exfalso
        have hk' : y1 * u2 - u1 * y2 = k * (u1 * u1 + y1 * y1) := by dsimp [p] at hk; linarith
        exact not_prime_of_linear_dvd_first_quadrant hbez1 hk' (by nlinarith)
          (by omega) (by omega) (by omega) (by omega) hk0 hp2
    · rcases Int.ofNat_dvd_left.mpr hdvd_plus with ⟨k, hk⟩
      rw [hp_eq] at hk
      exfalso
      have hk' : y1 * u2 + u1 * y2 = k * (u1 * u1 + y1 * y1) := by dsimp [p] at hk; linarith
      exact not_prime_of_add_linear_dvd_first_octant hbez1 hk' hy1 hyu1_lt (by omega) (by omega) hu2 hp2

/-- **Euclidean Ball Modulo-`M` Injectivity Theorem**:
If `M ∣ (S0^2 + 1)` (`S0 * S0 + 1 = q0 * M`), then no two distinct points `(u1, y1) ≠ (u2, y2)`
within squared Euclidean distance `< M` can be congruent under `u + S0 * y (mod M)`. -/
theorem euclidean_ball_mod_injective {u1 y1 u2 y2 S0 M q0 k : ℤ}
    (hS0 : S0 * S0 + 1 = q0 * M)
    (hmod : (u2 - u1) + S0 * (y2 - y1) = k * M)
    (hdist : (u2 - u1) * (u2 - u1) + (y2 - y1) * (y2 - y1) < M) :
    u1 = u2 ∧ y1 = y2 := by
  let m := k * ((u2 - u1) - S0 * (y2 - y1)) + q0 * (y2 - y1) * (y2 - y1)
  have hnorm_eq : (u2 - u1) * (u2 - u1) + (y2 - y1) * (y2 - y1) = m * M := by
    dsimp [m]
    linear_combination ((u2 - u1) - S0 * (y2 - y1)) * hmod + (y2 - y1) * (y2 - y1) * hS0
  have hnonneg : 0 ≤ (u2 - u1) * (u2 - u1) + (y2 - y1) * (y2 - y1) := by
    nlinarith [mul_self_nonneg (u2 - u1), mul_self_nonneg (y2 - y1)]
  have hM_pos : 0 < M := by linarith
  have hm_nonneg : 0 ≤ m := by nlinarith
  have hm_lt_one : m < 1 := by nlinarith
  have hm_zero : m = 0 := by omega
  have hzero : (u2 - u1) * (u2 - u1) + (y2 - y1) * (y2 - y1) = 0 := by
    rw [hnorm_eq, hm_zero, zero_mul]
  exact ⟨by nlinarith [mul_self_nonneg (u2 - u1), mul_self_nonneg (y2 - y1)],
         by nlinarith [mul_self_nonneg (u2 - u1), mul_self_nonneg (y2 - y1)]⟩

/-- **Universal Tilted-Line Modulo-`M` Injectivity Theorem**:
For any coprime `(a, b)` (`r * a + s * b = 1`, `a > 0`) and any `S0, M` (`M > 0`) with
`gcd(a + b * S0, M) = 1` (`u_bez * (a + b * S0) + v_bez * M = 1`), the map
`(u, y) ↦ (b * u - a * y, (u + S0 * y) mod M)` is strictly injective on any strip of horizontal width `< a * M`. -/
theorem tilted_line_mod_injective {u1 y1 u2 y2 a b r s S0 M u_bez v_bez k : ℤ}
    (ha : 0 < a) (hM : 0 < M)
    (hbez_ab : r * a + s * b = 1)
    (hbez_M : u_bez * (a + b * S0) + v_bez * M = 1)
    (hline : b * u1 - a * y1 = b * u2 - a * y2)
    (hmod : (u2 - u1) + S0 * (y2 - y1) = k * M)
    (hwidth : |u2 - u1| < a * M) :
    u1 = u2 ∧ y1 = y2 := by
  let t := r * (u2 - u1) + s * (y2 - y1)
  have hat : u2 - u1 = a * t := by
    dsimp [t]
    linear_combination -(u2 - u1) * hbez_ab - s * hline
  have hbt : y2 - y1 = b * t := by
    dsimp [t]
    linear_combination -(y2 - y1) * hbez_ab + r * hline
  let m := u_bez * k + v_bez * t
  have htm : t = m * M := by
    dsimp [m]
    linear_combination -t * hbez_M + u_bez * hmod - u_bez * hat - u_bez * S0 * hbt
  have h_abs := abs_lt.mp hwidth
  have ht_lt : -M < t ∧ t < M := by
    refine ⟨by nlinarith, by nlinarith⟩
  have hm_zero : m = 0 := by nlinarith
  have ht_zero : t = 0 := by rw [htm, hm_zero, zero_mul]
  rw [ht_zero, mul_zero] at hat hbt
  exact ⟨by linarith, by linarith⟩

/-- **Explicit Square Root of `-1` Modulo `A^2 + B^2`**:
For any coprime integers `A, B` (`r * A + s * B = 1`), `S = r * B - s * A` satisfies
`S^2 + 1 = (r^2 + s^2) * (A^2 + B^2)` and `B * (u + S * y) - (B * u - A * y) = r * (A^2 + B^2) * y`. -/
lemma sq_add_one_of_bezout {A B r s : ℤ} (hbez : r * A + s * B = 1) :
    let S := r * B - s * A
    let M := A * A + B * B
    (S * S + 1 = (r * r + s * s) * M) ∧
    (∀ u y : ℤ, B * u - A * y = B * (u + S * y) - r * M * y) ∧
    (∀ u y : ℤ, B * u + A * y = B * (u - S * y) + r * M * y) := by
  intro S M
  refine ⟨?_, ?_, ?_⟩
  · dsimp [S, M]
    linear_combination -(r * A + s * B + 1) * hbez
  · intro u y
    dsimp [S, M]
    linear_combination A * y * hbez
  · intro u y
    dsimp [S, M]
    linear_combination -A * y * hbez

/-- **CRT Combination of Square Roots of `-1`**:
If `M1 ∣ (S1^2 + 1)`, `M2 ∣ (S2^2 + 1)`, and `u * M1 + v * M2 = 1`, then
`S0 = S1 * v * M2 + S2 * u * M1` satisfies `(M1 * M2) ∣ (S0^2 + 1)`. -/
lemma crt_sq_add_one {S1 M1 q1 S2 M2 q2 u v : ℤ}
    (h1 : S1 * S1 + 1 = q1 * M1)
    (h2 : S2 * S2 + 1 = q2 * M2)
    (hbez : u * M1 + v * M2 = 1) :
    let S0 := S1 * v * M2 + S2 * u * M1
    let q0 := q1 * v * v * M2 + q2 * u * u * M1 + 2 * u * v * (S1 * S2 + 1)
    S0 * S0 + 1 = q0 * (M1 * M2) := by
  intro S0 q0
  dsimp [S0, q0]
  linear_combination v * v * M2 * M2 * h1 + u * u * M1 * M1 * h2 - (u * M1 + v * M2 + 1) * hbez

/-- **Unconditional First-Octant Exclusion via `u - S_{A,B} * y`**:
For any coprime `0 < B < A` (`r * A + s * B = 1`), putting `S = r * B - s * A`, if
`(A^2 + B^2) ∣ (u - S * y)` for `(u, y)` in the first octant `0 ≤ y ≤ u, 1 ≤ u`,
then `⟨u, y⟩` is unconditionally composite. -/
lemma not_prime_of_S_AB_dvd_first_octant {A B r s u y k : ℤ}
    (hbez : r * A + s * B = 1)
    (hdvd : u - (r * B - s * A) * y = k * (A * A + B * B))
    (hB : 0 < B) (hBA : B < A) (hu : 1 ≤ u) (hy0 : 0 ≤ y) (hyu : y ≤ u) :
    ¬ Prime (⟨u, y⟩ : GaussianInt) := by
  have h_id := (sq_add_one_of_bezout hbez).2.2 u y
  have hdvd_add : B * u + A * y = (B * k + r * y) * (A * A + B * B) := by
    linear_combination h_id + B * hdvd
  exact not_prime_of_add_linear_dvd_first_octant hbez hdvd_add hB hBA hu hy0 hyu

/-- **Rank-2 Modulo-`M` Non-Collinear Return Theorem**:
For any integer `M > 0`, any non-zero direction `(a, b) ∈ ℤ²`, and any tail index `N0 : ℕ`,
there exist `n1, n2 ≥ N0` such that `x n2 - x n1` is a multiple of `M` in both coordinates
and is not collinear with `(a, b)` (`b * Δu - a * Δy ≠ 0`). -/
theorem exists_mod_period_not_collinear {x : ℕ → GaussianInt} {C : ℤ}
    (hinj : Function.Injective x)
    (hwalk : ∀ n, Prime (x n) ∧ (x (n + 1) - x n).norm < C)
    (M : ℤ) (hM : 0 < M)
    (a b : ℤ) (hab : 0 < a * a + b * b) (N0 : ℕ) :
    ∃ n1 ≥ N0, ∃ n2 ≥ N0,
      M ∣ ((x n2).re - (x n1).re) ∧
      M ∣ ((x n2).im - (x n1).im) ∧
      b * ((x n2).re - (x n1).re) - a * ((x n2).im - (x n1).im) ≠ 0 := by
  classical
  by_contra hcol
  push Not at hcol
  let B : Finset (ℤ × ℤ) := Finset.Ico 0 M ×ˢ Finset.Ico 0 M
  let w_res : ℤ × ℤ → ℤ := fun p =>
    if h : ∃ m ≥ N0, (x m).re % M = p.1 ∧ (x m).im % M = p.2 then
      |b * (x (Classical.choose h)).re - a * (x (Classical.choose h)).im|
    else 0
  have hw_nonneg : ∀ p : ℤ × ℤ, 0 ≤ w_res p := by
    intro p; dsimp [w_res]; split_ifs <;> positivity
  let H : ℤ := ∑ p ∈ B, w_res p
  rcases strip_trapping hinj hwalk a b hab H N0 with ⟨n, hn, hgt⟩
  let p0 : ℤ × ℤ := ((x n).re % M, (x n).im % M)
  have hp0_mem : p0 ∈ B := by
    simp only [p0, B, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hM⟩,
           ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hM⟩⟩
  have hex : ∃ m ≥ N0, (x m).re % M = p0.1 ∧ (x m).im % M = p0.2 := ⟨n, hn, rfl, rfl⟩
  let m0 := Classical.choose hex
  have hm0_spec := Classical.choose_spec hex
  have hdvd_re : M ∣ ((x n).re - (x m0).re) := by
    have hmod : (x n).re % M = (x m0).re % M := hm0_spec.2.1.symm
    exact Int.ModEq.dvd hmod.symm
  have hdvd_im : M ∣ ((x n).im - (x m0).im) := by
    have hmod : (x n).im % M = (x m0).im % M := hm0_spec.2.2.symm
    exact Int.ModEq.dvd hmod.symm
  have h_eq := hcol m0 hm0_spec.1 n hn hdvd_re hdvd_im
  have hw_eq : |b * (x n).re - a * (x n).im| = w_res p0 := by
    dsimp [w_res]
    rw [dif_pos hex]
    have : b * (x n).re - a * (x n).im = b * (x m0).re - a * (x m0).im := by linarith
    rw [this]
  have hw_le_H : w_res p0 ≤ H :=
    Finset.single_le_sum (fun p _ => hw_nonneg p) hp0_mem
  linarith

/-- **One-Sided Discrete Connected Range Bound**:
If `0 < L`, `|f (n + 1) - f n| ≤ L` for all `n`, and `j ≤ m`,
then `f (n0 + j) - f n0` is strictly bounded by `L` times the number of distinct values
taken by `f (n0 + i)` for `i ≤ m`. -/
lemma sub_lt_card_mul_of_step_le {f : ℕ → ℤ} {L : ℤ} (hL : 0 < L)
    (hf : ∀ n, |f (n + 1) - f n| ≤ L) {n0 m j : ℕ} (hj : j ≤ m) :
    f (n0 + j) - f n0 < (((Finset.Iic m).image (fun i => f (n0 + i))).card : ℤ) * L := by
  classical
  let S : Finset ℤ := (Finset.Iic m).image (fun i => f (n0 + i))
  change f (n0 + j) - f n0 < (S.card : ℤ) * L
  by_contra hge
  push Not at hge
  have hex : ∀ k : ℕ, k < S.card + 1 →
      ∃ c, n0 ≤ c ∧ c ≤ n0 + j ∧ f n0 + (k : ℤ) * L ≤ f c ∧ f c < f n0 + (k : ℤ) * L + L := by
    intro k hk
    have hk_le : (k : ℤ) ≤ (S.card : ℤ) := by omega
    have hmul_le : (k : ℤ) * L ≤ (S.card : ℤ) * L := mul_le_mul_of_nonneg_right hk_le (by omega)
    have hta : f n0 ≤ f n0 + (k : ℤ) * L := by
      have : 0 ≤ (k : ℤ) * L := by positivity
      linarith
    have htb : f n0 + (k : ℤ) * L ≤ f (n0 + j) := by linarith
    exact exists_mem_Ico_of_step_le hL hf (Nat.le_add_right n0 j) hta htb
  let g : ℕ → ℤ := fun k =>
    if hk : k < S.card + 1 then f (Classical.choose (hex k hk)) else 0
  have hg_spec : ∀ k : ℕ, (hk : k < S.card + 1) →
      g k ∈ S ∧ f n0 + (k : ℤ) * L ≤ g k ∧ g k < f n0 + ((k : ℤ) + 1) * L := by
    intro k hk
    have hgk : g k = f (Classical.choose (hex k hk)) := dif_pos hk
    have hspec := Classical.choose_spec (hex k hk)
    rcases hspec with ⟨hc1, hc2, hc3, hc4⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hgk]
      simp only [S, Finset.mem_image, Finset.mem_Iic]
      refine ⟨Classical.choose (hex k hk) - n0, by omega, ?_⟩
      congr 1
      omega
    · rw [hgk]; exact hc3
    · rw [hgk]; linarith
  have hsub : (Finset.range (S.card + 1)).image g ⊆ S := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨k, hk_mem, rfl⟩
    exact (hg_spec k (Finset.mem_range.mp hk_mem)).1
  have hinj : Set.InjOn g (Finset.range (S.card + 1)) := by
    intro k1 hk1 k2 hk2 heq
    have hk1' : k1 < S.card + 1 := Finset.mem_range.mp hk1
    have hk2' : k2 < S.card + 1 := Finset.mem_range.mp hk2
    have h1 := hg_spec k1 hk1'
    have h2 := hg_spec k2 hk2'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle_k : (k1 : ℤ) + 1 ≤ (k2 : ℤ) := by omega
      have hmul : ((k1 : ℤ) + 1) * L ≤ (k2 : ℤ) * L := mul_le_mul_of_nonneg_right hle_k (by omega)
      linarith
    · have hle_k : (k2 : ℤ) + 1 ≤ (k1 : ℤ) := by omega
      have hmul : ((k2 : ℤ) + 1) * L ≤ (k1 : ℤ) * L := mul_le_mul_of_nonneg_right hle_k (by omega)
      linarith
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard_le
  omega

/-- **Two-Sided Discrete Connected Range Bound**:
If `0 < L`, `|f (n + 1) - f n| ≤ L` for all `n`, and `j ≤ m`, then `|f (n0 + j) - f n0|`
is strictly bounded by `L` times the number of distinct values taken by `f (n0 + i)` for `i ≤ m`. -/
lemma abs_sub_lt_card_mul_of_step_le {f : ℕ → ℤ} {L : ℤ} (hL : 0 < L)
    (hf : ∀ n, |f (n + 1) - f n| ≤ L) {n0 m j : ℕ} (hj : j ≤ m) :
    |f (n0 + j) - f n0| < (((Finset.Iic m).image (fun i => f (n0 + i))).card : ℤ) * L := by
  rcases le_total (f n0) (f (n0 + j)) with hle | hle
  · rw [abs_of_nonneg (by linarith)]
    exact sub_lt_card_mul_of_step_le hL hf hj
  · rw [abs_of_nonpos (by linarith), neg_sub]
    let f' : ℕ → ℤ := fun n => -f n
    have hf' : ∀ n, |f' (n + 1) - f' n| ≤ L := by
      intro n
      dsimp [f']
      have : -f (n + 1) - -f n = -(f (n + 1) - f n) := by ring
      rw [this, abs_neg]
      exact hf n
    have hlt := sub_lt_card_mul_of_step_le hL hf' hj (n0 := n0)
    have hcard_eq : ((Finset.Iic m).image (fun i => f' (n0 + i))).card =
        ((Finset.Iic m).image (fun i => f (n0 + i))).card := by
      have himg : (Finset.Iic m).image (fun i => f' (n0 + i)) =
          ((Finset.Iic m).image (fun i => f (n0 + i))).image (fun v => -v) := by
        ext v
        simp [f']
      rw [himg]
      exact Finset.card_image_of_injective _ neg_injective
    rw [hcard_eq] at hlt
    dsimp [f'] at hlt
    linarith

/-- **Local Transverse Range Cardinality Growth Theorem**:
For any non-zero `(a, b) ∈ ℤ²` and any target cardinality `N : ℕ`, there exist `N1 : ℕ` and
`Z_max : ℤ` (`0 < Z_max`) such that for any `n0 ≥ N1` and `m : ℕ`, if the longitudinal coordinate
`a * u + b * y` changes by at least `Z_max` over `[n0, n0 + m]`, then the transverse coordinate
`b * u - a * y` takes strictly more than `N` distinct values on `[n0, n0 + m]`. -/
theorem local_range_card_gt {x : ℕ → GaussianInt} {C : ℤ}
    (hinj : Function.Injective x)
    (hwalk : ∀ n, Prime (x n) ∧ (x (n + 1) - x n).norm < C)
    (a b : ℤ) (hab : 0 < a * a + b * b) (N : ℕ) :
    ∃ (N1 : ℕ) (Z_max : ℤ), 0 < Z_max ∧
      ∀ (n0 : ℕ), N1 ≤ n0 → ∀ (m : ℕ),
        Z_max ≤ |(a * (x (n0 + m)).re + b * (x (n0 + m)).im) - (a * (x n0).re + b * (x n0).im)| →
        N < ((Finset.Iic m).image (fun j => b * (x (n0 + j)).re - a * (x (n0 + j)).im)).card := by
  let D := a * a + b * b
  let L := D * |C| + 1
  have hL_pos : 0 < L := by dsimp [L, D]; nlinarith [abs_nonneg C]
  let w : ℕ → ℤ := fun n => b * (x n).re - a * (x n).im
  have hw_step : ∀ n, |w (n + 1) - w n| ≤ L := by
    intro n
    have hstep_norm := (hwalk n).2
    have hnorm_sub : (x (n + 1) - x n).norm =
        ((x (n + 1)).re - (x n).re) * ((x (n + 1)).re - (x n).re) +
        ((x (n + 1)).im - (x n).im) * ((x (n + 1)).im - (x n).im) := by
      rw [norm_eq_sq_add_sq]; simp
    have hlag := lagrange_identity a b ((x (n + 1)).re - (x n).re) ((x (n + 1)).im - (x n).im)
    have hdw : w (n + 1) - w n = b * ((x (n + 1)).re - (x n).re) - a * ((x (n + 1)).im - (x n).im) := by
      dsimp [w]; ring
    have hsq : (w (n + 1) - w n) * (w (n + 1) - w n) ≤ L * L := by
      have hnonneg : 0 ≤ (a * ((x (n + 1)).re - (x n).re) + b * ((x (n + 1)).im - (x n).im)) ^ 2 := sq_nonneg _
      have hC_le : (x (n + 1) - x n).norm ≤ |C| := le_of_lt (lt_of_lt_of_le hstep_norm (le_abs_self C))
      dsimp [L, D]
      nlinarith
    exact abs_le_of_sq_le_sq (by linarith) hsq
  rcases local_strip_trapping hinj hwalk a b hab ((N : ℤ) * L) with ⟨N1, Z_max, hZ_pos, htrap⟩
  refine ⟨N1, Z_max, hZ_pos, ?_⟩
  intro n0 hn0 m hZ_le
  by_contra hcard_le
  push Not at hcard_le
  have hstay : ∀ j ≤ m, |w (n0 + j) - w n0| ≤ (N : ℤ) * L := by
    intro j hj
    have hlt := abs_sub_lt_card_mul_of_step_le hL_pos hw_step hj (n0 := n0)
    have hcard_z : (((Finset.Iic m).image (fun i => w (n0 + i))).card : ℤ) ≤ (N : ℤ) := by
      exact_mod_cast hcard_le
    have hmul : (((Finset.Iic m).image (fun i => w (n0 + i))).card : ℤ) * L ≤ (N : ℤ) * L :=
      mul_le_mul_of_nonneg_right hcard_z (by omega)
    linarith
  have hlt_Z := htrap n0 hn0 m hstay
  linarith

/-- **Slope-Independent Linear-in-`a` Range Cardinality Growth Theorem**:
For ANY target cardinality `N : ℕ`, there exist a uniform threshold `N1 : ℕ` and a uniform period
constant `Q : ℤ` (`0 < Q`, both **completely independent of `(a, b)`**!) such that for ANY coprime
`(a, b)` (`r * a + s * b = 1`) with `Q ≤ a` and `|b| ≤ a`, over any window `[n0, n0 + m]` (`n0 ≥ N1`)
of horizontal displacement `|(x (n0 + m)).re - (x n0).re| ≥ 3 * (a * Q)`, the transverse coordinate
`b * u - a * y` takes strictly more than `N` distinct values on `[n0, n0 + m]`. -/
theorem linear_in_a_range_card_gt {x : ℕ → GaussianInt} {C : ℤ}
    (hinj : Function.Injective x)
    (hwalk : ∀ n, Prime (x n) ∧ (x (n + 1) - x n).norm < C)
    (N : ℕ) :
    ∃ (N1 : ℕ) (Q : ℤ), 0 < Q ∧
      ∀ (a b r s : ℤ), r * a + s * b = 1 → Q ≤ a → |b| ≤ a →
      ∀ (n0 : ℕ), N1 ≤ n0 → ∀ (m : ℕ),
        3 * (a * Q) ≤ |(x (n0 + m)).re - (x n0).re| →
        N < ((Finset.Iic m).image (fun j => b * (x (n0 + j)).re - a * (x (n0 + j)).im)).card := by
  let K := |C| + 1
  have hK_pos : 0 < K := by dsimp [K]; linarith [abs_nonneg C]
  have hre_step : ∀ n, |(x (n + 1)).re - (x n).re| ≤ K := by
    intro n
    have hstep_norm := (hwalk n).2
    have hnorm_sub : (x (n + 1) - x n).norm =
        ((x (n + 1)).re - (x n).re) * ((x (n + 1)).re - (x n).re) +
        ((x (n + 1)).im - (x n).im) * ((x (n + 1)).im - (x n).im) := by
      rw [norm_eq_sq_add_sq]; simp
    have hsq : ((x (n + 1)).re - (x n).re) * ((x (n + 1)).re - (x n).re) ≤ K * K := by
      have hC_le : (x (n + 1) - x n).norm ≤ |C| := le_of_lt (lt_of_lt_of_le hstep_norm (le_abs_self C))
      have h_im_sq : 0 ≤ ((x (n + 1)).im - (x n).im) * ((x (n + 1)).im - (x n).im) := mul_self_nonneg _
      dsimp [K]; nlinarith [abs_nonneg C]
    exact abs_le_of_sq_le_sq (by linarith) hsq
  have him_step : ∀ n, |(x (n + 1)).im - (x n).im| ≤ K := by
    intro n
    have hstep_norm := (hwalk n).2
    have hnorm_sub : (x (n + 1) - x n).norm =
        ((x (n + 1)).re - (x n).re) * ((x (n + 1)).re - (x n).re) +
        ((x (n + 1)).im - (x n).im) * ((x (n + 1)).im - (x n).im) := by
      rw [norm_eq_sq_add_sq]; simp
    have hsq : ((x (n + 1)).im - (x n).im) * ((x (n + 1)).im - (x n).im) ≤ K * K := by
      have hC_le : (x (n + 1) - x n).norm ≤ |C| := le_of_lt (lt_of_lt_of_le hstep_norm (le_abs_self C))
      have h_re_sq : 0 ≤ ((x (n + 1)).re - (x n).re) * ((x (n + 1)).re - (x n).re) := mul_self_nonneg _
      dsimp [K]; nlinarith [abs_nonneg C]
    exact abs_le_of_sq_le_sq (by linarith) hsq
  let H0 : ℤ := (N : ℤ) * (2 * K)
  rcases linear_in_a_strip_trapping hinj hwalk H0 with ⟨N1, Q, hQ_pos, htrap⟩
  refine ⟨N1, Q, hQ_pos, ?_⟩
  intro a b r s hbez haQ hba n0 hn0 m hdisp
  have ha_pos : 0 < a := lt_of_lt_of_le hQ_pos haQ
  let w : ℕ → ℤ := fun n => b * (x n).re - a * (x n).im
  let La : ℤ := a * (2 * K)
  have hLa_pos : 0 < La := by dsimp [La]; positivity
  have hw_step : ∀ n, |w (n + 1) - w n| ≤ La := by
    intro n
    have hdw : w (n + 1) - w n = b * ((x (n + 1)).re - (x n).re) - a * ((x (n + 1)).im - (x n).im) := by
      dsimp [w]; ring
    have h1 := abs_le.mp (hre_step n)
    have h2 := abs_le.mp (him_step n)
    have h3 := abs_le.mp hba
    rw [hdw, abs_le]
    refine ⟨?_, ?_⟩
    · dsimp [La]; nlinarith
    · dsimp [La]; nlinarith
  by_contra hcard_le
  push Not at hcard_le
  have hstay : ∀ j ≤ m, |w (n0 + j) - w n0| ≤ a * |H0| := by
    intro j hj
    have hlt := abs_sub_lt_card_mul_of_step_le hLa_pos hw_step hj (n0 := n0)
    have hcard_z : (((Finset.Iic m).image (fun i => w (n0 + i))).card : ℤ) ≤ (N : ℤ) := by
      exact_mod_cast hcard_le
    have hmul : (((Finset.Iic m).image (fun i => w (n0 + i))).card : ℤ) * La ≤ (N : ℤ) * La :=
      mul_le_mul_of_nonneg_right hcard_z (by omega)
    have heq : (N : ℤ) * La = a * H0 := by dsimp [La, H0]; ring
    have hle_abs : a * H0 ≤ a * |H0| := mul_le_mul_of_nonneg_left (le_abs_self H0) (by omega)
    linarith
  have hlt_disp := htrap a b r s hbez haQ hba n0 hn0 m hstay
  linarith

/-- **Fiber Collision Pigeonhole Lemma**:
If `ϕ : ℕ → β` maps `S : Finset ℕ` into `B : Finset β` and `B.card < (S.image w).card`,
then there exist `j1, j2 ∈ S` in the same `ϕ`-fiber (`ϕ j1 = ϕ j2`) with distinct `w`-values (`w j1 ≠ w j2`). -/
lemma exists_eq_of_image_card_gt {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset ℕ} {w : ℕ → α} {ϕ : ℕ → β} {B : Finset β}
    (hB : ∀ j ∈ S, ϕ j ∈ B) (hcard : B.card < (S.image w).card) :
    ∃ j1 ∈ S, ∃ j2 ∈ S, ϕ j1 = ϕ j2 ∧ w j1 ≠ w j2 := by
  classical
  by_contra hno
  push Not at hno
  let idx : α → ℕ := fun v =>
    if hv : v ∈ S.image w then Classical.choose (Finset.mem_image.mp hv) else 0
  have hidx_spec : ∀ v : α, (hv : v ∈ S.image w) → idx v ∈ S ∧ w (idx v) = v := by
    intro v hv
    have h_eq : idx v = Classical.choose (Finset.mem_image.mp hv) := dif_pos hv
    rw [h_eq]
    exact Classical.choose_spec (Finset.mem_image.mp hv)
  let g : α → β := fun v => ϕ (idx v)
  have hsub : (S.image w).image g ⊆ B := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
    exact hB (idx v) (hidx_spec v hv).1
  have hinj : Set.InjOn g (S.image w) := by
    intro v1 hv1 v2 hv2 heq
    have h1 := hidx_spec v1 hv1
    have h2 := hidx_spec v2 hv2
    have hw_eq := hno (idx v1) h1.1 (idx v2) h2.1 heq
    rw [← h1.2, ← h2.2, hw_eq]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hle
  omega

/-- **Bounded-Excursion Rank-2 Modulo-`M` Non-Collinear Return Theorem**:
For any `M > 0` and any non-zero `(a, b) ∈ ℤ²`, there exist `N1 : ℕ` and `Z_max : ℤ` (`0 < Z_max`)
such that over any window `[n0, n0 + m]` (`n0 ≥ N1`) where `a * u + b * y` changes by at least `Z_max`,
there exist `j1, j2 ≤ m` whose difference `x (n0 + j2) - x (n0 + j1)` is a multiple of `M` in both
coordinates and is not collinear with `(a, b)` (`b * Δu - a * Δy ≠ 0`). -/
theorem local_exists_mod_period_not_collinear {x : ℕ → GaussianInt} {C : ℤ}
    (hinj : Function.Injective x)
    (hwalk : ∀ n, Prime (x n) ∧ (x (n + 1) - x n).norm < C)
    (M : ℤ) (hM : 0 < M)
    (a b : ℤ) (hab : 0 < a * a + b * b) :
    ∃ (N1 : ℕ) (Z_max : ℤ), 0 < Z_max ∧
      ∀ (n0 : ℕ), N1 ≤ n0 → ∀ (m : ℕ),
        Z_max ≤ |(a * (x (n0 + m)).re + b * (x (n0 + m)).im) - (a * (x n0).re + b * (x n0).im)| →
        ∃ j1 ≤ m, ∃ j2 ≤ m,
          M ∣ ((x (n0 + j2)).re - (x (n0 + j1)).re) ∧
          M ∣ ((x (n0 + j2)).im - (x (n0 + j1)).im) ∧
          b * ((x (n0 + j2)).re - (x (n0 + j1)).re) - a * ((x (n0 + j2)).im - (x (n0 + j1)).im) ≠ 0 := by
  let B : Finset (ℤ × ℤ) := Finset.Ico 0 M ×ˢ Finset.Ico 0 M
  rcases local_range_card_gt hinj hwalk a b hab B.card with ⟨N1, Z_max, hZ_pos, hcard⟩
  refine ⟨N1, Z_max, hZ_pos, ?_⟩
  intro n0 hn0 m hZ_le
  have hgt := hcard n0 hn0 m hZ_le
  let ϕ : ℕ → ℤ × ℤ := fun j => ((x (n0 + j)).re % M, (x (n0 + j)).im % M)
  have hB : ∀ j ∈ Finset.Iic m, ϕ j ∈ B := by
    intro j _
    simp only [ϕ, B, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hM⟩,
           ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hM⟩⟩
  rcases exists_eq_of_image_card_gt hB hgt with ⟨j1, hj1, j2, hj2, hϕ_eq, hw_ne⟩
  rw [Finset.mem_Iic] at hj1 hj2
  have hre_mod : (x (n0 + j2)).re % M = (x (n0 + j1)).re % M := (Prod.ext_iff.mp hϕ_eq).1.symm
  have him_mod : (x (n0 + j2)).im % M = (x (n0 + j1)).im % M := (Prod.ext_iff.mp hϕ_eq).2.symm
  refine ⟨j1, hj1, j2, hj2, Int.ModEq.dvd hre_mod.symm, Int.ModEq.dvd him_mod.symm, ?_⟩
  intro hzero
  apply hw_ne
  linarith

/-- **Slope-Independent Linear-in-`a` Modulo-`M` Non-Collinear Return Theorem**:
For ANY `M > 0`, there exist a uniform threshold `N1 : ℕ` and a uniform period constant `Q : ℤ` (`0 < Q`,
**independent of `(a, b)`**!) such that for ANY coprime `(a, b)` (`r * a + s * b = 1`) with `Q ≤ a` and `|b| ≤ a`,
over any window `[n0, n0 + m]` (`n0 ≥ N1`) of horizontal displacement `|(x (n0 + m)).re - (x n0).re| ≥ 3 * (a * Q)`,
there exist `j1, j2 ≤ m` whose difference `x (n0 + j2) - x (n0 + j1)` is a multiple of `M` in both
coordinates and satisfies `b * Δu - a * Δy ≠ 0`. -/
theorem linear_in_a_exists_mod_period_not_collinear {x : ℕ → GaussianInt} {C : ℤ}
    (hinj : Function.Injective x)
    (hwalk : ∀ n, Prime (x n) ∧ (x (n + 1) - x n).norm < C)
    (M : ℤ) (hM : 0 < M) :
    ∃ (N1 : ℕ) (Q : ℤ), 0 < Q ∧
      ∀ (a b r s : ℤ), r * a + s * b = 1 → Q ≤ a → |b| ≤ a →
      ∀ (n0 : ℕ), N1 ≤ n0 → ∀ (m : ℕ),
        3 * (a * Q) ≤ |(x (n0 + m)).re - (x n0).re| →
        ∃ j1 ≤ m, ∃ j2 ≤ m,
          M ∣ ((x (n0 + j2)).re - (x (n0 + j1)).re) ∧
          M ∣ ((x (n0 + j2)).im - (x (n0 + j1)).im) ∧
          b * ((x (n0 + j2)).re - (x (n0 + j1)).re) - a * ((x (n0 + j2)).im - (x (n0 + j1)).im) ≠ 0 := by
  let B : Finset (ℤ × ℤ) := Finset.Ico 0 M ×ˢ Finset.Ico 0 M
  rcases linear_in_a_range_card_gt hinj hwalk B.card with ⟨N1, Q, hQ_pos, hcard⟩
  refine ⟨N1, Q, hQ_pos, ?_⟩
  intro a b r s hbez haQ hba n0 hn0 m hdisp
  have hgt := hcard a b r s hbez haQ hba n0 hn0 m hdisp
  let ϕ : ℕ → ℤ × ℤ := fun j => ((x (n0 + j)).re % M, (x (n0 + j)).im % M)
  have hB : ∀ j ∈ Finset.Iic m, ϕ j ∈ B := by
    intro j _
    simp only [ϕ, B, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hM⟩,
           ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hM⟩⟩
  rcases exists_eq_of_image_card_gt hB hgt with ⟨j1, hj1, j2, hj2, hϕ_eq, hw_ne⟩
  rw [Finset.mem_Iic] at hj1 hj2
  have hre_mod : (x (n0 + j2)).re % M = (x (n0 + j1)).re % M := (Prod.ext_iff.mp hϕ_eq).1.symm
  have him_mod : (x (n0 + j2)).im % M = (x (n0 + j1)).im % M := (Prod.ext_iff.mp hϕ_eq).2.symm
  refine ⟨j1, hj1, j2, hj2, Int.ModEq.dvd hre_mod.symm, Int.ModEq.dvd him_mod.symm, ?_⟩
  intro hzero
  apply hw_ne
  linarith

/-- **Dual-Sign Box Modulo-`M` Injectivity Theorem**:
If `M ∣ (S0^2 + 1)` (`S0 * S0 + 1 = q0 * M`), then the pair `((u + S0 * y) mod M, (u - S0 * y) mod M)`
is strictly injective on any box where `2 * |u2 - u1| < M` and `2 * |y2 - y1| < M`
(diameter `< M / 2`, linear in `M`, completely independent of slope and curvature). -/
theorem dual_sign_box_mod_injective {u1 y1 u2 y2 S0 M q0 k1 k2 : ℤ}
    (hS0 : S0 * S0 + 1 = q0 * M)
    (hmod_plus : (u2 - u1) + S0 * (y2 - y1) = k1 * M)
    (hmod_minus : (u2 - u1) - S0 * (y2 - y1) = k2 * M)
    (hu_width : 2 * |u2 - u1| < M)
    (hy_width : 2 * |y2 - y1| < M) :
    u1 = u2 ∧ y1 = y2 := by
  have h2u : 2 * (u2 - u1) = (k1 + k2) * M := by
    linear_combination hmod_plus + hmod_minus
  let m_y := 2 * q0 * (y2 - y1) - S0 * (k1 - k2)
  have h2y : 2 * (y2 - y1) = m_y * M := by
    dsimp [m_y]
    linear_combination 2 * (y2 - y1) * hS0 - S0 * hmod_plus + S0 * hmod_minus
  have hu_le1 := le_abs_self (u2 - u1)
  have hu_le2 := neg_le_abs (u2 - u1)
  have hy_le1 := le_abs_self (y2 - y1)
  have hy_le2 := neg_le_abs (y2 - y1)
  have hM_pos : 0 < M := by linarith [abs_nonneg (u2 - u1)]
  have hk_zero : k1 + k2 = 0 := by nlinarith
  have hmy_zero : m_y = 0 := by nlinarith
  have hu_zero : 2 * (u2 - u1) = 0 := by rw [h2u, hk_zero, zero_mul]
  have hy_zero : 2 * (y2 - y1) = 0 := by rw [h2y, hmy_zero, zero_mul]
  exact ⟨by omega, by omega⟩

/-- **Coprime Chord Injectivity Lemma**:
For any coprime `(a, b)` (`r * a + s * b = 1`, `a > 0`), the linear form `(u, y) ↦ b * u - a * y`
is strictly injective on any region of horizontal width `|u2 - u1| < a`. -/
lemma coprime_chord_injective {u1 y1 u2 y2 a b r s : ℤ}
    (ha : 0 < a) (hbez : r * a + s * b = 1)
    (hline : b * u1 - a * y1 = b * u2 - a * y2)
    (hwidth : |u2 - u1| < a) :
    u1 = u2 ∧ y1 = y2 := by
  let t := r * (u2 - u1) + s * (y2 - y1)
  have hat : u2 - u1 = a * t := by
    dsimp [t]
    linear_combination -(u2 - u1) * hbez - s * hline
  have hbt : y2 - y1 = b * t := by
    dsimp [t]
    linear_combination -(y2 - y1) * hbez + r * hline
  have h_abs := abs_lt.mp hwidth
  have ht_zero : t = 0 := by nlinarith
  rw [ht_zero, mul_zero] at hat hbt
  exact ⟨by omega, by omega⟩

/-- **Longitudinal Divisibility Identity for `A^2 + B^2`**:
Whenever `r * A + s * B = 1`, putting `M = A^2 + B^2` and `S0 = r * B - s * A`, any vector `(du, dy)`
satisfying `M ∣ (B * du - A * dy)` (or equivalently `M ∣ (du + S0 * dy)`) also satisfies `M ∣ (A * du + B * dy)`. -/
lemma longitudinal_dvd_of_linear_dvd {A B r s du dy k : ℤ}
    (hbez : r * A + s * B = 1)
    (hdvd : B * du - A * dy = k * (A * A + B * B)) :
    let S0 := r * B - s * A
    A * du + B * dy = (r * du + s * dy - S0 * k) * (A * A + B * B) := by
  intro S0
  dsimp [S0]
  linear_combination -(A * du + B * dy) * hbez - (r * B - s * A) * hdvd

/-- **Unit-Residue Preservation under `u + S0 * y (mod M)`**:
If `M ∣ (S0^2 + 1)` (`S0 * S0 + 1 = q0 * M`) and `gcd(u^2 + y^2, M) = 1`, then
`(u + S0 * y) % M` is coprime to `M`. -/
lemma coprime_emod_of_sq_add_one_dvd {u y S0 M q0 : ℤ}
    (hS0 : S0 * S0 + 1 = q0 * M)
    (hcop : Nat.Coprime (u * u + y * y).natAbs M.natAbs) :
    Nat.Coprime ((u + S0 * y) % M).natAbs M.natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  rcases Nat.exists_prime_and_dvd hne with ⟨p, hp_prime, hp_dvd_g⟩
  have hp_dvd_r : (p : ℤ) ∣ (u + S0 * y) % M :=
    Int.ofNat_dvd_left.mpr (dvd_trans hp_dvd_g (Nat.gcd_dvd_left _ _))
  have hp_dvd_M : (p : ℤ) ∣ M :=
    Int.ofNat_dvd_left.mpr (dvd_trans hp_dvd_g (Nat.gcd_dvd_right _ _))
  rcases hp_dvd_r with ⟨kr, hkr⟩
  rcases hp_dvd_M with ⟨kM, hkM⟩
  have hdiv := Int.mul_ediv_add_emod (u + S0 * y) M
  have h_id : u * u + y * y = (u + S0 * y) * (u - S0 * y) + q0 * y * y * M := by
    linear_combination (y * y) * hS0
  have hp_dvd_norm : (p : ℤ) ∣ (u * u + y * y) := by
    refine ⟨(kM * ((u + S0 * y) / M) + kr) * (u - S0 * y) + q0 * y * y * kM, ?_⟩
    linear_combination h_id - (u - S0 * y) * hdiv + ((u + S0 * y) / M) * (u - S0 * y) * hkM +
      (u - S0 * y) * hkr + q0 * y * y * hkM
  have hp_dvd_norm_nat : p ∣ (u * u + y * y).natAbs := Int.ofNat_dvd_left.mp hp_dvd_norm
  have hp_dvd_M_nat : p ∣ M.natAbs := dvd_trans hp_dvd_g (Nat.gcd_dvd_right _ _)
  have hp_dvd_one : p ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hp_dvd_norm_nat hp_dvd_M_nat
  exact hp_prime.not_dvd_one hp_dvd_one

/-- **Exact 1D-to-1D Tilted-Line Unit-Group Fiber Bound**:
On any walk window `[n0, n0 + m]` of horizontal width `< a * M` where `M ∣ (S0^2 + 1)`,
`gcd(a + b * S0, M) = 1`, and every point has norm coprime to `M`, the number of walk steps `m + 1`
is bounded by the number of distinct transverse lines `b * u - a * y` visited times the number of
unit residues modulo `M` (with zero boundary error). -/
theorem steps_le_line_range_mul_units {x : ℕ → GaussianInt}
    (hinj : Function.Injective x)
    {a b r s S0 M q0 u_bez v_bez : ℤ}
    (ha : 0 < a) (hM : 0 < M)
    (hbez_ab : r * a + s * b = 1)
    (hS0 : S0 * S0 + 1 = q0 * M)
    (hbez_M : u_bez * (a + b * S0) + v_bez * M = 1)
    {n0 m : ℕ}
    (hcop : ∀ j ≤ m, Nat.Coprime (x (n0 + j)).norm.natAbs M.natAbs)
    (hwidth : ∀ j1 ≤ m, ∀ j2 ≤ m, |(x (n0 + j2)).re - (x (n0 + j1)).re| < a * M) :
    m + 1 ≤ ((Finset.Iic m).image (fun j => b * (x (n0 + j)).re - a * (x (n0 + j)).im)).card *
      ((Finset.Ico 0 M).filter (fun res => Nat.Coprime res.natAbs M.natAbs)).card := by
  classical
  let S : Finset ℕ := Finset.Iic m
  let w : ℕ → ℤ := fun j => b * (x (n0 + j)).re - a * (x (n0 + j)).im
  let r_mod : ℕ → ℤ := fun j => ((x (n0 + j)).re + S0 * (x (n0 + j)).im) % M
  let W_img : Finset ℤ := S.image w
  let U_M : Finset ℤ := (Finset.Ico 0 M).filter (fun res => Nat.Coprime res.natAbs M.natAbs)
  let Ψ : ℕ → ℤ × ℤ := fun j => (w j, r_mod j)
  have hsub : S.image Ψ ⊆ W_img ×ˢ U_M := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    have hj_le : j ≤ m := Finset.mem_Iic.mp hj
    simp only [Ψ, W_img, U_M, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨Finset.mem_image_of_mem w hj, ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hM⟩, ?_⟩⟩
    have hnorm_eq : (x (n0 + j)).norm = (x (n0 + j)).re * (x (n0 + j)).re + (x (n0 + j)).im * (x (n0 + j)).im :=
      norm_eq_sq_add_sq (x (n0 + j))
    have hcop_j := hcop j hj_le
    rw [hnorm_eq] at hcop_j
    exact coprime_emod_of_sq_add_one_dvd hS0 hcop_j
  have hinj_Ψ : Set.InjOn Ψ S := by
    intro j1 hj1 j2 hj2 heq
    have hj1_le : j1 ≤ m := Finset.mem_Iic.mp hj1
    have hj2_le : j2 ≤ m := Finset.mem_Iic.mp hj2
    have hw_eq : w j1 = w j2 := (Prod.ext_iff.mp heq).1
    have hr_eq : r_mod j1 = r_mod j2 := (Prod.ext_iff.mp heq).2
    have hdvd : M ∣ (((x (n0 + j2)).re + S0 * (x (n0 + j2)).im) - ((x (n0 + j1)).re + S0 * (x (n0 + j1)).im)) :=
      Int.ModEq.dvd hr_eq
    rcases hdvd with ⟨k, hk⟩
    have hmod : ((x (n0 + j2)).re - (x (n0 + j1)).re) + S0 * ((x (n0 + j2)).im - (x (n0 + j1)).im) = k * M := by
      linear_combination hk
    have h_uv := tilted_line_mod_injective ha hM hbez_ab hbez_M hw_eq hmod (hwidth j1 hj1_le j2 hj2_le)
    have hx_eq : x (n0 + j1) = x (n0 + j2) := by
      ext
      · exact h_uv.1
      · exact h_uv.2
    have hn_eq := hinj hx_eq
    omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj_Ψ, Finset.card_product, Nat.card_Iic] at hle
  exact hle

/-- **Euclidean Ball Unit-Group Cardinality Bound**:
On any walk window `[n0, n0 + m]` of squared Euclidean diameter `< M` where `M ∣ (S0^2 + 1)`
and every point has norm coprime to `M`, the number of walk steps `m + 1` is at most the number of
unit residues modulo `M` (with zero boundary error). -/
theorem ball_steps_le_units {x : ℕ → GaussianInt}
    (hinj : Function.Injective x)
    {S0 M q0 : ℤ}
    (hM : 0 < M)
    (hS0 : S0 * S0 + 1 = q0 * M)
    {n0 m : ℕ}
    (hcop : ∀ j ≤ m, Nat.Coprime (x (n0 + j)).norm.natAbs M.natAbs)
    (hdist : ∀ j1 ≤ m, ∀ j2 ≤ m, (x (n0 + j2) - x (n0 + j1)).norm < M) :
    m + 1 ≤ ((Finset.Ico 0 M).filter (fun res => Nat.Coprime res.natAbs M.natAbs)).card := by
  classical
  let S : Finset ℕ := Finset.Iic m
  let r_mod : ℕ → ℤ := fun j => ((x (n0 + j)).re + S0 * (x (n0 + j)).im) % M
  let U_M : Finset ℤ := (Finset.Ico 0 M).filter (fun res => Nat.Coprime res.natAbs M.natAbs)
  have hsub : S.image r_mod ⊆ U_M := by
    intro res hres
    rcases Finset.mem_image.mp hres with ⟨j, hj, rfl⟩
    have hj_le : j ≤ m := Finset.mem_Iic.mp hj
    simp only [r_mod, U_M, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hM⟩, ?_⟩
    have hnorm_eq : (x (n0 + j)).norm = (x (n0 + j)).re * (x (n0 + j)).re + (x (n0 + j)).im * (x (n0 + j)).im :=
      norm_eq_sq_add_sq (x (n0 + j))
    have hcop_j := hcop j hj_le
    rw [hnorm_eq] at hcop_j
    exact coprime_emod_of_sq_add_one_dvd hS0 hcop_j
  have hinj_r : Set.InjOn r_mod S := by
    intro j1 hj1 j2 hj2 hr_eq
    have hj1_le : j1 ≤ m := Finset.mem_Iic.mp hj1
    have hj2_le : j2 ≤ m := Finset.mem_Iic.mp hj2
    have hdvd : M ∣ (((x (n0 + j2)).re + S0 * (x (n0 + j2)).im) - ((x (n0 + j1)).re + S0 * (x (n0 + j1)).im)) :=
      Int.ModEq.dvd hr_eq
    rcases hdvd with ⟨k, hk⟩
    have hmod : ((x (n0 + j2)).re - (x (n0 + j1)).re) + S0 * ((x (n0 + j2)).im - (x (n0 + j1)).im) = k * M := by
      linear_combination hk
    have h_d := hdist j1 hj1_le j2 hj2_le
    have hnorm_sub : (x (n0 + j2) - x (n0 + j1)).norm =
        ((x (n0 + j2)).re - (x (n0 + j1)).re) * ((x (n0 + j2)).re - (x (n0 + j1)).re) +
        ((x (n0 + j2)).im - (x (n0 + j1)).im) * ((x (n0 + j2)).im - (x (n0 + j1)).im) := by
      rw [norm_eq_sq_add_sq]; simp
    rw [hnorm_sub] at h_d
    have h_uv := euclidean_ball_mod_injective hS0 hmod h_d
    have hx_eq : x (n0 + j1) = x (n0 + j2) := by
      ext
      · exact h_uv.1
      · exact h_uv.2
    have hn_eq := hinj hx_eq
    omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj_r, Nat.card_Iic] at hle
  exact hle

/-- **Dual-Sign Box Unit-Group Square Cardinality Bound**:
On any walk window `[n0, n0 + m]` of box diameter `< M / 2` (`2 * |Δu| < M` and `2 * |Δy| < M`)
where `M ∣ (S0^2 + 1)` and every point has norm coprime to `M`, the number of walk steps `m + 1`
is at most the square of the number of unit residues modulo `M` (with zero boundary error). -/
theorem box_steps_le_units_sq {x : ℕ → GaussianInt}
    (hinj : Function.Injective x)
    {S0 M q0 : ℤ}
    (hM : 0 < M)
    (hS0 : S0 * S0 + 1 = q0 * M)
    {n0 m : ℕ}
    (hcop : ∀ j ≤ m, Nat.Coprime (x (n0 + j)).norm.natAbs M.natAbs)
    (hwidth : ∀ j1 ≤ m, ∀ j2 ≤ m,
      2 * |(x (n0 + j2)).re - (x (n0 + j1)).re| < M ∧
      2 * |(x (n0 + j2)).im - (x (n0 + j1)).im| < M) :
    m + 1 ≤ ((Finset.Ico 0 M).filter (fun res => Nat.Coprime res.natAbs M.natAbs)).card *
      ((Finset.Ico 0 M).filter (fun res => Nat.Coprime res.natAbs M.natAbs)).card := by
  classical
  let S : Finset ℕ := Finset.Iic m
  let r_plus : ℕ → ℤ := fun j => ((x (n0 + j)).re + S0 * (x (n0 + j)).im) % M
  let r_minus : ℕ → ℤ := fun j => ((x (n0 + j)).re - S0 * (x (n0 + j)).im) % M
  let U_M : Finset ℤ := (Finset.Ico 0 M).filter (fun res => Nat.Coprime res.natAbs M.natAbs)
  let Ψ : ℕ → ℤ × ℤ := fun j => (r_plus j, r_minus j)
  have hS0_neg : (-S0) * (-S0) + 1 = q0 * M := by linear_combination hS0
  have hsub : S.image Ψ ⊆ U_M ×ˢ U_M := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    have hj_le : j ≤ m := Finset.mem_Iic.mp hj
    have hnorm_eq : (x (n0 + j)).norm = (x (n0 + j)).re * (x (n0 + j)).re + (x (n0 + j)).im * (x (n0 + j)).im :=
      norm_eq_sq_add_sq (x (n0 + j))
    have hcop_j := hcop j hj_le
    rw [hnorm_eq] at hcop_j
    simp only [Ψ, r_plus, r_minus, U_M, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hM⟩, coprime_emod_of_sq_add_one_dvd hS0 hcop_j⟩,
            ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hM⟩, ?_⟩⟩
    have h_sub_eq : (x (n0 + j)).re - S0 * (x (n0 + j)).im = (x (n0 + j)).re + (-S0) * (x (n0 + j)).im := by ring
    rw [h_sub_eq]
    exact coprime_emod_of_sq_add_one_dvd hS0_neg hcop_j
  have hinj_Ψ : Set.InjOn Ψ S := by
    intro j1 hj1 j2 hj2 heq
    have hj1_le : j1 ≤ m := Finset.mem_Iic.mp hj1
    have hj2_le : j2 ≤ m := Finset.mem_Iic.mp hj2
    have hp_eq : r_plus j1 = r_plus j2 := (Prod.ext_iff.mp heq).1
    have hm_eq : r_minus j1 = r_minus j2 := (Prod.ext_iff.mp heq).2
    rcases Int.ModEq.dvd hp_eq with ⟨k1, hk1⟩
    rcases Int.ModEq.dvd hm_eq with ⟨k2, hk2⟩
    have hmod_p : ((x (n0 + j2)).re - (x (n0 + j1)).re) + S0 * ((x (n0 + j2)).im - (x (n0 + j1)).im) = k1 * M := by
      linear_combination hk1
    have hmod_m : ((x (n0 + j2)).re - (x (n0 + j1)).re) - S0 * ((x (n0 + j2)).im - (x (n0 + j1)).im) = k2 * M := by
      linear_combination hk2
    rcases hwidth j1 hj1_le j2 hj2_le with ⟨hw_u, hw_y⟩
    have h_uv := dual_sign_box_mod_injective hS0 hmod_p hmod_m hw_u hw_y
    have hx_eq : x (n0 + j1) = x (n0 + j2) := by
      ext
      · exact h_uv.1
      · exact h_uv.2
    have hn_eq := hinj hx_eq
    omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj_Ψ, Finset.card_product, Nat.card_Iic] at hle
  exact hle

/-- **Step-Count Displacement Bound**:
If `0 < L` and `|f (n + 1) - f n| ≤ L` for all `n`, then for any `j ≤ m`,
`|f (n0 + j) - f n0| < (m + 1) * L`. -/
lemma abs_sub_lt_steps_mul_of_step_le {f : ℕ → ℤ} {L : ℤ} (hL : 0 < L)
    (hf : ∀ n, |f (n + 1) - f n| ≤ L) {n0 m j : ℕ} (hj : j ≤ m) :
    |f (n0 + j) - f n0| < ((m + 1 : ℕ) : ℤ) * L := by
  have hlt := abs_sub_lt_card_mul_of_step_le hL hf hj (n0 := n0)
  have hcard : ((Finset.Iic m).image (fun i => f (n0 + i))).card ≤ m + 1 := by
    calc ((Finset.Iic m).image (fun i => f (n0 + i))).card
      _ ≤ (Finset.Iic m).card := Finset.card_image_le
      _ = m + 1 := Nat.card_Iic m
  have hcard_z : (((Finset.Iic m).image (fun i => f (n0 + i))).card : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by
    exact_mod_cast hcard
  have hmul : (((Finset.Iic m).image (fun i => f (n0 + i))).card : ℤ) * L ≤ ((m + 1 : ℕ) : ℤ) * L :=
    mul_le_mul_of_nonneg_right hcard_z (by omega)
  linarith

/-- **Tilted-Line Unit-Group Displacement Bound**:
Under the hypotheses of `steps_le_line_range_mul_units`, for any `L > 0` bounding the 1-step
change of `f : ℕ → ℤ`, `|f (n0 + m) - f n0| < (W_img.card * U_M.card) * L`. -/
theorem disp_lt_line_range_mul_units {x : ℕ → GaussianInt}
    (hinj : Function.Injective x)
    {a b r s S0 M q0 u_bez v_bez : ℤ}
    (ha : 0 < a) (hM : 0 < M)
    (hbez_ab : r * a + s * b = 1)
    (hS0 : S0 * S0 + 1 = q0 * M)
    (hbez_M : u_bez * (a + b * S0) + v_bez * M = 1)
    {n0 m : ℕ}
    (hcop : ∀ j ≤ m, Nat.Coprime (x (n0 + j)).norm.natAbs M.natAbs)
    (hwidth : ∀ j1 ≤ m, ∀ j2 ≤ m, |(x (n0 + j2)).re - (x (n0 + j1)).re| < a * M)
    {f : ℕ → ℤ} {L : ℤ} (hL : 0 < L) (hf : ∀ n, |f (n + 1) - f n| ≤ L) :
    |f (n0 + m) - f n0| <
      ((((Finset.Iic m).image (fun j => b * (x (n0 + j)).re - a * (x (n0 + j)).im)).card *
        ((Finset.Ico 0 M).filter (fun res => Nat.Coprime res.natAbs M.natAbs)).card : ℕ) : ℤ) * L := by
  have hlt := abs_sub_lt_steps_mul_of_step_le hL hf (le_refl m) (n0 := n0)
  have hsteps := steps_le_line_range_mul_units hinj ha hM hbez_ab hS0 hbez_M hcop hwidth
  have hsteps_z : ((m + 1 : ℕ) : ℤ) ≤
      ((((Finset.Iic m).image (fun j => b * (x (n0 + j)).re - a * (x (n0 + j)).im)).card *
        ((Finset.Ico 0 M).filter (fun res => Nat.Coprime res.natAbs M.natAbs)).card : ℕ) : ℤ) := by
    exact_mod_cast hsteps
  have hmul := mul_le_mul_of_nonneg_right hsteps_z (by omega : 0 ≤ L)
  linarith

/-- **Coprime Chord Exact Step-Range Equality**:
For any coprime `(a, b)` (`r * a + s * b = 1`, `a > 0`), on any walk window `[n0, n0 + m]`
of horizontal width `< a`, the transverse coordinate `b * u - a * y` takes `m + 1` distinct values. -/
theorem coprime_chord_steps_eq_range {x : ℕ → GaussianInt}
    (hinj : Function.Injective x)
    {a b r s : ℤ}
    (ha : 0 < a)
    (hbez : r * a + s * b = 1)
    {n0 m : ℕ}
    (hwidth : ∀ j1 ≤ m, ∀ j2 ≤ m, |(x (n0 + j2)).re - (x (n0 + j1)).re| < a) :
    ((Finset.Iic m).image (fun j => b * (x (n0 + j)).re - a * (x (n0 + j)).im)).card = m + 1 := by
  classical
  let S : Finset ℕ := Finset.Iic m
  let w : ℕ → ℤ := fun j => b * (x (n0 + j)).re - a * (x (n0 + j)).im
  have hinj_w : Set.InjOn w S := by
    intro j1 hj1 j2 hj2 hw_eq
    have hj1_le : j1 ≤ m := Finset.mem_Iic.mp hj1
    have hj2_le : j2 ≤ m := Finset.mem_Iic.mp hj2
    have h_uv := coprime_chord_injective ha hbez hw_eq (hwidth j1 hj1_le j2 hj2_le)
    have hx_eq : x (n0 + j1) = x (n0 + j2) := by
      ext
      · exact h_uv.1
      · exact h_uv.2
    have hn_eq := hinj hx_eq
    omega
  rw [Finset.card_image_of_injOn hinj_w, Nat.card_Iic]

/-- **Transverse Linear Form Coprimality modulo `A^2 + B^2`**:
Whenever `r * A + s * B = 1`, `M = A * A + B * B`, and `gcd(u^2 + y^2, M) = 1`,
both `(B * u - A * y) % M` and `(B * u + A * y) % M` are coprime to `M`. -/
lemma coprime_linear_emod_of_bezout {A B r s u y : ℤ}
    (hbez : r * A + s * B = 1)
    (hcop : Nat.Coprime (u * u + y * y).natAbs (A * A + B * B).natAbs) :
    Nat.Coprime ((B * u - A * y) % (A * A + B * B)).natAbs (A * A + B * B).natAbs := by
  let M := A * A + B * B
  change Nat.Coprime ((B * u - A * y) % M).natAbs M.natAbs
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  rcases Nat.exists_prime_and_dvd hne with ⟨p, hp_prime, hp_dvd_g⟩
  have hp_dvd_r : (p : ℤ) ∣ (B * u - A * y) % M :=
    Int.ofNat_dvd_left.mpr (dvd_trans hp_dvd_g (Nat.gcd_dvd_left _ _))
  have hp_dvd_M : (p : ℤ) ∣ M :=
    Int.ofNat_dvd_left.mpr (dvd_trans hp_dvd_g (Nat.gcd_dvd_right _ _))
  rcases hp_dvd_r with ⟨kr, hkr⟩
  rcases hp_dvd_M with ⟨kM, hkM⟩
  have hdiv := Int.mul_ediv_add_emod (B * u - A * y) M
  let z := r * u + s * y
  let w := B * u - A * y
  have h_id : u * u + y * y = z * z * M + w * (2 * (s * A - r * B) * z + (r * r + s * s) * w) := by
    dsimp [z, w, M]
    linear_combination -(r * A + s * B + 1) * (u * u + y * y) * hbez
  have hp_dvd_w : (p : ℤ) ∣ w := by
    refine ⟨kM * (w / M) + kr, ?_⟩
    linear_combination -hdiv + (w / M) * hkM + hkr
  rcases hp_dvd_w with ⟨kw, hkw⟩
  have hp_dvd_norm : (p : ℤ) ∣ (u * u + y * y) := by
    refine ⟨z * z * kM + kw * (2 * (s * A - r * B) * z + (r * r + s * s) * w), ?_⟩
    linear_combination h_id + z * z * hkM + (2 * (s * A - r * B) * z + (r * r + s * s) * w) * hkw
  have hp_dvd_norm_nat : p ∣ (u * u + y * y).natAbs := Int.ofNat_dvd_left.mp hp_dvd_norm
  have hp_dvd_M_nat : p ∣ M.natAbs := dvd_trans hp_dvd_g (Nat.gcd_dvd_right _ _)
  have hp_dvd_one : p ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hp_dvd_norm_nat hp_dvd_M_nat
  exact hp_prime.not_dvd_one hp_dvd_one

/-- **Transverse Linear Form Coprimality for Any Divisor `M ∣ (A^2 + B^2)`**:
Whenever `r * A + s * B = 1`, `A * A + B * B = M * qM`, and `gcd(u^2 + y^2, M) = 1`,
`B * u - A * y` is coprime to `M` (and `(B * u - A * y) % M` is coprime to `M`). -/
lemma coprime_linear_of_dvd_sq_add_sq {A B r s u y M qM : ℤ}
    (hbez : r * A + s * B = 1)
    (hM : A * A + B * B = M * qM)
    (hcop : Nat.Coprime (u * u + y * y).natAbs M.natAbs) :
    Nat.Coprime (B * u - A * y).natAbs M.natAbs ∧
    Nat.Coprime ((B * u - A * y) % M).natAbs M.natAbs := by
  have h1 : Nat.Coprime (B * u - A * y).natAbs M.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    rcases Nat.exists_prime_and_dvd hne with ⟨p, hp_prime, hp_dvd_g⟩
    have hp_dvd_w : (p : ℤ) ∣ (B * u - A * y) :=
      Int.ofNat_dvd_left.mpr (dvd_trans hp_dvd_g (Nat.gcd_dvd_left _ _))
    have hp_dvd_M : (p : ℤ) ∣ M :=
      Int.ofNat_dvd_left.mpr (dvd_trans hp_dvd_g (Nat.gcd_dvd_right _ _))
    rcases hp_dvd_w with ⟨kw, hkw⟩
    rcases hp_dvd_M with ⟨kM, hkM⟩
    let z := r * u + s * y
    let w := B * u - A * y
    have h_id : u * u + y * y = z * z * M * qM + w * (2 * (s * A - r * B) * z + (r * r + s * s) * w) := by
      dsimp [z, w]
      linear_combination -(r * A + s * B + 1) * (u * u + y * y) * hbez + z * z * hM
    have hp_dvd_norm : (p : ℤ) ∣ (u * u + y * y) := by
      refine ⟨z * z * kM * qM + kw * (2 * (s * A - r * B) * z + (r * r + s * s) * w), ?_⟩
      linear_combination h_id + z * z * qM * hkM + (2 * (s * A - r * B) * z + (r * r + s * s) * w) * hkw
    have hp_dvd_norm_nat : p ∣ (u * u + y * y).natAbs := Int.ofNat_dvd_left.mp hp_dvd_norm
    have hp_dvd_M_nat : p ∣ M.natAbs := dvd_trans hp_dvd_g (Nat.gcd_dvd_right _ _)
    have hp_dvd_one : p ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hp_dvd_norm_nat hp_dvd_M_nat
    exact hp_prime.not_dvd_one hp_dvd_one
  refine ⟨h1, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  rcases Nat.exists_prime_and_dvd hne with ⟨p, hp_prime, hp_dvd_g⟩
  have hp_dvd_r : (p : ℤ) ∣ (B * u - A * y) % M :=
    Int.ofNat_dvd_left.mpr (dvd_trans hp_dvd_g (Nat.gcd_dvd_left _ _))
  have hp_dvd_M : (p : ℤ) ∣ M :=
    Int.ofNat_dvd_left.mpr (dvd_trans hp_dvd_g (Nat.gcd_dvd_right _ _))
  rcases hp_dvd_r with ⟨kr, hkr⟩
  rcases hp_dvd_M with ⟨kM, hkM⟩
  have hdiv := Int.mul_ediv_add_emod (B * u - A * y) M
  have hp_dvd_w : (p : ℤ) ∣ (B * u - A * y) := by
    refine ⟨kM * ((B * u - A * y) / M) + kr, ?_⟩
    linear_combination -hdiv + ((B * u - A * y) / M) * hkM + hkr
  have hp_dvd_w_nat : p ∣ (B * u - A * y).natAbs := Int.ofNat_dvd_left.mp hp_dvd_w
  have hp_dvd_M_nat : p ∣ M.natAbs := dvd_trans hp_dvd_g (Nat.gcd_dvd_right _ _)
  have hp_dvd_one : p ∣ 1 := by
    rw [← h1.gcd_eq_one]
    exact Nat.dvd_gcd hp_dvd_w_nat hp_dvd_M_nat
  exact hp_prime.not_dvd_one hp_dvd_one

/-- **Self-Certifying Chord-Modulus Coprimality Theorem**:
For ANY coprime `(A, B)` (`r * A + s * B = 1`) and any off-axis Gaussian prime `⟨u, y⟩`
with norm `u^2 + y^2 > A^2 + B^2`, `B * u - A * y` is strictly coprime to `A^2 + B^2`. -/
theorem coprime_linear_of_lt_norm {A B r s u y : ℤ}
    (hbez : r * A + s * B = 1)
    (hu : u ≠ 0) (hy : y ≠ 0)
    (hnorm : A * A + B * B < u * u + y * y)
    (hp : Prime (⟨u, y⟩ : GaussianInt)) :
    Nat.Coprime (B * u - A * y).natAbs (A * A + B * B).natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  rcases Nat.exists_prime_and_dvd hne with ⟨d, hd_prime, hd_dvd_g⟩
  have hd_dvd_w : (d : ℤ) ∣ (B * u - A * y) :=
    Int.ofNat_dvd_left.mpr (dvd_trans hd_dvd_g (Nat.gcd_dvd_left _ _))
  have hd_dvd_AB : (d : ℤ) ∣ (A * A + B * B) :=
    Int.ofNat_dvd_left.mpr (dvd_trans hd_dvd_g (Nat.gcd_dvd_right _ _))
  rcases hd_dvd_AB with ⟨q1, hq1⟩
  rcases hd_dvd_w with ⟨q2, hq2⟩
  have hAB_pos : 0 < A * A + B * B := by
    by_contra hle
    have hA0 : A = 0 := by nlinarith [mul_self_nonneg A, mul_self_nonneg B]
    have hB0 : B = 0 := by nlinarith [mul_self_nonneg A, mul_self_nonneg B]
    subst hA0 hB0
    linarith
  have hd_gt_one : 1 < (d : ℤ) := by exact_mod_cast hd_prime.one_lt
  have hd_le_AB : (d : ℤ) ≤ A * A + B * B :=
    Int.le_of_dvd hAB_pos ⟨q1, hq1⟩
  have hd_lt_norm : (d : ℤ) < u * u + y * y := lt_of_le_of_lt hd_le_AB hnorm
  exact not_prime_of_common_dvd_linear hbez hq1 hq2 hu hy hd_gt_one hd_lt_norm hp

/-- **Euclidean Quotient-Remainder Sieve Bound on `ℤ` Intervals**:
Any finite set `W : Finset ℤ` of integers in `[k0 * M, (k0 + Lw) * M)` whose remainders modulo `M`
are coprime to `M` has cardinality at most `Lw * U_M.card`. -/
lemma card_coprime_Ico_le_mul_units {W : Finset ℤ} {M k0 : ℤ} {Lw : ℕ}
    (hM : 0 < M)
    (h_int : ∀ w ∈ W, k0 * M ≤ w ∧ w < (k0 + (Lw : ℤ)) * M)
    (h_cop : ∀ w ∈ W, Nat.Coprime (w % M).natAbs M.natAbs) :
    W.card ≤ Lw * ((Finset.Ico 0 M).filter (fun res => Nat.Coprime res.natAbs M.natAbs)).card := by
  classical
  let Q_set : Finset ℤ := Finset.Ico k0 (k0 + (Lw : ℤ))
  let U_M : Finset ℤ := (Finset.Ico 0 M).filter (fun res => Nat.Coprime res.natAbs M.natAbs)
  let ϕ : ℤ → ℤ × ℤ := fun w => (w / M, w % M)
  have hsub : W.image ϕ ⊆ Q_set ×ˢ U_M := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    rcases h_int w hw with ⟨hw_lo, hw_hi⟩
    have hdiv := Int.mul_ediv_add_emod w M
    have hmod0 := Int.emod_nonneg w (by omega : M ≠ 0)
    have hmod1 := Int.emod_lt_of_pos w hM
    simp only [ϕ, Q_set, U_M, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨⟨hmod0, hmod1⟩, h_cop w hw⟩⟩
  have hinj_ϕ : Set.InjOn ϕ W := by
    intro w1 hw1 w2 hw2 heq
    have hq : w1 / M = w2 / M := (Prod.ext_iff.mp heq).1
    have hr : w1 % M = w2 % M := (Prod.ext_iff.mp heq).2
    have hdiv1 := Int.mul_ediv_add_emod w1 M
    have hdiv2 := Int.mul_ediv_add_emod w2 M
    rw [hq, hr] at hdiv1
    linarith
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj_ϕ, Finset.card_product] at hle
  have hQ_card : Q_set.card = Lw := by
    dsimp [Q_set]
    rw [Int.card_Ico]
    omega
  rw [hQ_card] at hle
  exact hle

/-- **Double-Sieved Tilted-Strip Step Bound (`M ∣ A^2 + B^2` and `M ∣ S0^2 + 1`)**:
When `A * A + B * B = M1 * qM1` (sifting transverse lines `B * u - A * y` modulo `M1`) and
`S0 * S0 + 1 = q0 * M2` with `gcd(A + B * S0, M2) = 1` (sifting along each line modulo `M2`),
any walk window `[n0, n0 + m]` of horizontal width `< A * M2` whose transverse values `B * u - A * y`
lie in `[k0 * M1, (k0 + Lw) * M1)` satisfies `m + 1 ≤ Lw * U_{M1}.card * U_{M2}.card`. -/
theorem steps_le_double_sieved_tilted_strip {x : ℕ → GaussianInt}
    (hinj : Function.Injective x)
    {A B r s M1 qM1 S0 M2 q0 u_bez v_bez k0 : ℤ} {Lw : ℕ}
    (hA : 0 < A) (hM1 : 0 < M1) (hM2 : 0 < M2)
    (hbez_AB : r * A + s * B = 1)
    (hM1_dvd : A * A + B * B = M1 * qM1)
    (hS0 : S0 * S0 + 1 = q0 * M2)
    (hbez_M2 : u_bez * (A + B * S0) + v_bez * M2 = 1)
    {n0 m : ℕ}
    (hcop1 : ∀ j ≤ m, Nat.Coprime (x (n0 + j)).norm.natAbs M1.natAbs)
    (hcop2 : ∀ j ≤ m, Nat.Coprime (x (n0 + j)).norm.natAbs M2.natAbs)
    (hwidth : ∀ j1 ≤ m, ∀ j2 ≤ m, |(x (n0 + j2)).re - (x (n0 + j1)).re| < A * M2)
    (h_int : ∀ j ≤ m, k0 * M1 ≤ B * (x (n0 + j)).re - A * (x (n0 + j)).im ∧
      B * (x (n0 + j)).re - A * (x (n0 + j)).im < (k0 + (Lw : ℤ)) * M1) :
    m + 1 ≤ Lw *
      ((Finset.Ico 0 M1).filter (fun res => Nat.Coprime res.natAbs M1.natAbs)).card *
      ((Finset.Ico 0 M2).filter (fun res => Nat.Coprime res.natAbs M2.natAbs)).card := by
  have h1 := steps_le_line_range_mul_units hinj hA hM2 hbez_AB hS0 hbez_M2 hcop2 hwidth
  let W_img := (Finset.Iic m).image (fun j => B * (x (n0 + j)).re - A * (x (n0 + j)).im)
  have hW_int : ∀ w ∈ W_img, k0 * M1 ≤ w ∧ w < (k0 + (Lw : ℤ)) * M1 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
    exact h_int j (Finset.mem_Iic.mp hj)
  have hW_cop : ∀ w ∈ W_img, Nat.Coprime (w % M1).natAbs M1.natAbs := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
    have hj_le : j ≤ m := Finset.mem_Iic.mp hj
    have hnorm_eq : (x (n0 + j)).norm = (x (n0 + j)).re * (x (n0 + j)).re + (x (n0 + j)).im * (x (n0 + j)).im :=
      norm_eq_sq_add_sq (x (n0 + j))
    have hcop_j := hcop1 j hj_le
    rw [hnorm_eq] at hcop_j
    exact (coprime_linear_of_dvd_sq_add_sq hbez_AB hM1_dvd hcop_j).2
  have h2 := card_coprime_Ico_le_mul_units hM1 hW_int hW_cop
  exact le_trans h1 (Nat.mul_le_mul_right _ h2)

/-- **Centered-Strip Double-Sieve Step Bound**:
For any `R_w ≥ 0`, if `|(B * u_j - A * y_j) - (B * u_0 - A * y_0)| ≤ R_w` for all `j ≤ m` on a window
of horizontal width `< A * M2`, then `m + 1 ≤ ((2 * R_w / M1).toNat + 2) * U_{M1}.card * U_{M2}.card`. -/
theorem steps_le_strip_double_sieve {x : ℕ → GaussianInt}
    (hinj : Function.Injective x)
    {A B r s M1 qM1 S0 M2 q0 u_bez v_bez R_w : ℤ}
    (hA : 0 < A) (hM1 : 0 < M1) (hM2 : 0 < M2) (hRw : 0 ≤ R_w)
    (hbez_AB : r * A + s * B = 1)
    (hM1_dvd : A * A + B * B = M1 * qM1)
    (hS0 : S0 * S0 + 1 = q0 * M2)
    (hbez_M2 : u_bez * (A + B * S0) + v_bez * M2 = 1)
    {n0 m : ℕ}
    (hcop1 : ∀ j ≤ m, Nat.Coprime (x (n0 + j)).norm.natAbs M1.natAbs)
    (hcop2 : ∀ j ≤ m, Nat.Coprime (x (n0 + j)).norm.natAbs M2.natAbs)
    (hwidth : ∀ j1 ≤ m, ∀ j2 ≤ m, |(x (n0 + j2)).re - (x (n0 + j1)).re| < A * M2)
    (hstay : ∀ j ≤ m,
      |(B * (x (n0 + j)).re - A * (x (n0 + j)).im) - (B * (x n0).re - A * (x n0).im)| ≤ R_w) :
    m + 1 ≤ ((2 * R_w / M1).toNat + 2) *
      ((Finset.Ico 0 M1).filter (fun res => Nat.Coprime res.natAbs M1.natAbs)).card *
      ((Finset.Ico 0 M2).filter (fun res => Nat.Coprime res.natAbs M2.natAbs)).card := by
  let w0 := B * (x n0).re - A * (x n0).im
  let k0 := (w0 - R_w) / M1
  let Lw : ℕ := (2 * R_w / M1).toNat + 2
  have hq_nonneg : 0 ≤ 2 * R_w / M1 := Int.ediv_nonneg (by omega) (by omega)
  have hLw_eq : (Lw : ℤ) = 2 * R_w / M1 + 2 := by
    dsimp [Lw]
    omega
  have h_int : ∀ j ≤ m, k0 * M1 ≤ B * (x (n0 + j)).re - A * (x (n0 + j)).im ∧
      B * (x (n0 + j)).re - A * (x (n0 + j)).im < (k0 + (Lw : ℤ)) * M1 := by
    intro j hj
    rcases abs_le.mp (hstay j hj) with ⟨hlo, hhi⟩
    have hdiv1 := Int.mul_ediv_add_emod (w0 - R_w) M1
    have hmod1_0 := Int.emod_nonneg (w0 - R_w) (by omega : M1 ≠ 0)
    have hmod1_1 := Int.emod_lt_of_pos (w0 - R_w) hM1
    have hdiv2 := Int.mul_ediv_add_emod (2 * R_w) M1
    have hmod2_0 := Int.emod_nonneg (2 * R_w) (by omega : M1 ≠ 0)
    have hmod2_1 := Int.emod_lt_of_pos (2 * R_w) hM1
    change M1 * k0 + (w0 - R_w) % M1 = w0 - R_w at hdiv1
    rw [hLw_eq]
    refine ⟨by nlinarith, by nlinarith⟩
  exact steps_le_double_sieved_tilted_strip hinj hA hM1 hM2 hbez_AB hM1_dvd hS0 hbez_M2
    hcop1 hcop2 hwidth h_int

/-- **Exact Integer Dyadic Midpoint-Chord Deviation Identity**:
For any sequence `f : ℕ → ℤ`, any starting index `n : ℕ`, and any half-width `L : ℕ`,
the doubled midpoint deviation `2 * f (n + L) - f n - f (n + 2 * L)` equals the difference
between the left half-displacement `2 * (f (n + L) - f n)` and the full displacement `f (n + 2 * L) - f n`,
and its negation equals the difference for the right half-displacement `2 * (f (n + 2 * L) - f (n + L))`. -/
lemma dyadic_midpoint_deviation_identity (f : ℕ → ℤ) (n L : ℕ) :
    (2 * (f (n + L) - f n) - (f (n + (L + L)) - f n) =
      2 * f (n + L) - f n - f (n + (L + L))) ∧
    (2 * (f (n + (L + L)) - f (n + L)) - (f (n + (L + L)) - f n) =
      -(2 * f (n + L) - f n - f (n + (L + L)))) := by
  refine ⟨by ring, by ring⟩

/-- **Dyadic Half-Interval Maximum Slope Step Lemma**:
For any sequence `f : ℕ → ℤ` and any interval `[n, n + 2 * L]`, there exists `n' ∈ {n, n + L}`
such that `2 * (f (n' + L) - f n') - (f (n + (L + L)) - f n) = |2 * f (n + L) - f n - f (n + (L + L))|`. -/
lemma exists_dyadic_half_max_slope (f : ℕ → ℤ) (n L : ℕ) :
    ∃ n', (n' = n ∨ n' = n + L) ∧
      2 * (f (n' + L) - f n') - (f (n + (L + L)) - f n) =
        |2 * f (n + L) - f n - f (n + (L + L))| := by
  have hid := dyadic_midpoint_deviation_identity f n L
  rcases le_total 0 (2 * f (n + L) - f n - f (n + (L + L))) with hnonneg | hnonpos
  · refine ⟨n, Or.inl rfl, ?_⟩
    rw [abs_of_nonneg hnonneg]
    exact hid.1
  · refine ⟨n + L, Or.inr rfl, ?_⟩
    rw [abs_of_nonpos hnonpos, add_assoc]
    exact hid.2

/-- **Multi-Scale Dyadic Slope Amplification Theorem**:
If across `R` dyadic scales `k < R`, every dyadic interval `[n, n + 2^(k+1) * m]` (`n ≥ n0`)
has midpoint deviation at least `2^k * H`, then there exists `n_star ≥ n0` such that
`2 * 2^R * (f (n_star + m) - f n_star) - 2 * (f (n0 + 2^R * m) - f n0) ≥ R * 2^R * H`. -/
theorem dyadic_slope_amplification (f : ℕ → ℤ) (m : ℕ) (H : ℤ) :
    ∀ (R : ℕ) (n0 : ℕ),
      (∀ k < R, ∀ n ≥ n0,
        (2 ^ k : ℤ) * H ≤ |2 * f (n + 2 ^ k * m) - f n - f (n + (2 ^ k * m + 2 ^ k * m))|) →
      ∃ n_star ≥ n0,
        (R : ℤ) * (2 ^ R : ℤ) * H ≤
          2 * (2 ^ R : ℤ) * (f (n_star + m) - f n_star) - 2 * (f (n0 + 2 ^ R * m) - f n0) := by
  intro R
  induction R with
  | zero =>
    intro n0 _
    refine ⟨n0, le_refl n0, ?_⟩
    simp
  | succ R ih =>
    intro n0 hdev
    let L := 2 ^ R * m
    rcases exists_dyadic_half_max_slope f n0 L with ⟨n1, hn1_cases, hn1_eq⟩
    have hn1_ge : n0 ≤ n1 := by
      rcases hn1_cases with rfl | rfl <;> omega
    have htop := hdev R (Nat.lt_succ_self R) n0 (le_refl n0)
    change (2 ^ R : ℤ) * H ≤ |2 * f (n0 + L) - f n0 - f (n0 + (L + L))| at htop
    have hstep1 : (2 ^ R : ℤ) * H ≤ 2 * (f (n1 + L) - f n1) - (f (n0 + (L + L)) - f n0) := by
      linarith
    have hdev_ih : ∀ k < R, ∀ n ≥ n1,
        (2 ^ k : ℤ) * H ≤ |2 * f (n + 2 ^ k * m) - f n - f (n + (2 ^ k * m + 2 ^ k * m))| := by
      intro k hk n hn
      exact hdev k (Nat.lt_succ_of_lt hk) n (le_trans hn1_ge hn)
    rcases ih n1 hdev_ih with ⟨n_star, hn_star_ge, h_ih⟩
    refine ⟨n_star, le_trans hn1_ge hn_star_ge, ?_⟩
    have hLL : n0 + 2 ^ (R + 1) * m = n0 + (L + L) := by
      dsimp [L]
      ring
    have hpow : (2 ^ (R + 1) : ℤ) = 2 * (2 ^ R : ℤ) := by
      rw [pow_succ']
    rw [hLL, hpow, Nat.cast_add, Nat.cast_one]
    change (R : ℤ) * (2 ^ R : ℤ) * H ≤
      2 * (2 ^ R : ℤ) * (f (n_star + m) - f n_star) - 2 * (f (n1 + L) - f n1) at h_ih
    linear_combination 2 * h_ih + 2 * hstep1

/-- **Bounded-Step Dyadic Midpoint Straightness Theorem**:
For any sequence `f : ℕ → ℤ` with 1-step bound `|f (n + 1) - f n| ≤ L` (`0 < L`),
if `4 * (m + 1) * L ≤ R * H`, then from any `n0 : ℕ` there exist a dyadic scale `k < R`
and an index `n ≥ n0` where the midpoint deviation is strictly less than `2^k * H`. -/
theorem exists_dyadic_scale_midpoint_deviation_lt {f : ℕ → ℤ} {L H : ℤ} {m R : ℕ}
    (hL : 0 < L)
    (hf : ∀ n, |f (n + 1) - f n| ≤ L)
    (hRH : 4 * ((m + 1 : ℕ) : ℤ) * L ≤ (R : ℤ) * H)
    (n0 : ℕ) :
    ∃ k < R, ∃ n ≥ n0,
      |2 * f (n + 2 ^ k * m) - f n - f (n + (2 ^ k * m + 2 ^ k * m))| < (2 ^ k : ℤ) * H := by
  by_contra hno
  push Not at hno
  rcases dyadic_slope_amplification f m H R n0 hno with ⟨n_star, _, h_amp⟩
  have h1 := abs_lt.mp (abs_sub_lt_steps_mul_of_step_le hL hf (le_refl m) (n0 := n_star))
  have h2 := abs_lt.mp (abs_sub_lt_steps_mul_of_step_le hL hf (le_refl (2 ^ R * m)) (n0 := n0))
  have hpow_pos : (0 : ℤ) < (2 ^ R : ℤ) := by positivity
  have hpow_ge_one : (1 : ℤ) ≤ (2 ^ R : ℤ) := by
    have : 1 ≤ 2 ^ R := Nat.one_le_pow R 2 (by omega)
    exact_mod_cast this
  have hm_cast : ((2 ^ R * m + 1 : ℕ) : ℤ) ≤ (2 ^ R : ℤ) * ((m + 1 : ℕ) : ℤ) := by
    push_cast
    nlinarith
  have h2_bound : -(2 ^ R : ℤ) * ((m + 1 : ℕ) : ℤ) * L < f (n0 + 2 ^ R * m) - f n0 := by
    have hmul : ((2 ^ R * m + 1 : ℕ) : ℤ) * L ≤ (2 ^ R : ℤ) * ((m + 1 : ℕ) : ℤ) * L :=
      mul_le_mul_of_nonneg_right hm_cast (by omega)
    linarith
  have h1_bound : (2 ^ R : ℤ) * (f (n_star + m) - f n_star) <
      (2 ^ R : ℤ) * (((m + 1 : ℕ) : ℤ) * L) :=
    mul_lt_mul_of_pos_left h1.2 hpow_pos
  have h_upper : 2 * (2 ^ R : ℤ) * (f (n_star + m) - f n_star) - 2 * (f (n0 + 2 ^ R * m) - f n0) <
      (2 ^ R : ℤ) * (4 * ((m + 1 : ℕ) : ℤ) * L) := by
    linarith
  have h_lower : (2 ^ R : ℤ) * (4 * ((m + 1 : ℕ) : ℤ) * L) ≤ (R : ℤ) * (2 ^ R : ℤ) * H := by
    have hmul := mul_le_mul_of_nonneg_left hRH (by linarith : (0 : ℤ) ≤ (2 ^ R : ℤ))
    linarith
  linarith

/-- **2D Gaussian Norm Parallelogram Law for Dyadic Midpoints**:
For any walk `x : ℕ → GaussianInt`, any index `n : ℕ`, and any half-width `L : ℕ`,
`2 * N(x(n+L) - x(n)) + 2 * N(x(n+2L) - x(n+L)) - N(x(n+2L) - x(n)) = N(2*x(n+L) - x(n) - x(n+2L))`. -/
lemma gaussian_parallelogram_identity (x : ℕ → GaussianInt) (n L : ℕ) :
    2 * (x (n + L) - x n).norm + 2 * (x (n + (L + L)) - x (n + L)).norm -
      (x (n + (L + L)) - x n).norm =
      ((x (n + L) - x n) - (x (n + (L + L)) - x (n + L))).norm := by
  repeat rw [norm_eq_sq_add_sq]
  simp
  ring

/-- **2D Dyadic Half-Interval Maximum Norm Step Lemma**:
For any `x : ℕ → GaussianInt` and any interval `[n, n + 2 * L]`, there exists `n' ∈ {n, n + L}`
such that `4 * N(x(n'+L) - x(n')) - N(x(n+2L) - x(n)) ≥ N((x(n+L) - x(n)) - (x(n+2L) - x(n+L)))`. -/
lemma exists_dyadic_half_max_norm (x : ℕ → GaussianInt) (n L : ℕ) :
    ∃ n', (n' = n ∨ n' = n + L) ∧
      ((x (n + L) - x n) - (x (n + (L + L)) - x (n + L))).norm ≤
        4 * (x (n' + L) - x n').norm - (x (n + (L + L)) - x n).norm := by
  have hid := gaussian_parallelogram_identity x n L
  rcases le_total (x (n + (L + L)) - x (n + L)).norm (x (n + L) - x n).norm with hle | hle
  · refine ⟨n, Or.inl rfl, ?_⟩
    linarith
  · refine ⟨n + L, Or.inr rfl, ?_⟩
    rw [add_assoc]
    linarith

/-- **Multi-Scale 2D Gaussian Norm Amplification Theorem**:
If across `R` dyadic scales `k < R`, every dyadic interval `[n, n + 2^(k+1) * m]` (`n ≥ n0`)
has 2D midpoint deviation norm at least `4^k * H`, then there exists `n_star ≥ n0` such that
`4^R * N(x(n_star + m) - x(n_star)) - N(x(n0 + 2^R * m) - x(n0)) ≥ R * 4^(R - 1) * H`
(stated with factor `4` as `4 * 4^R * N(...) - 4 * N(...) ≥ R * 4^R * H`). -/
theorem dyadic_norm_amplification (x : ℕ → GaussianInt) (m : ℕ) (H : ℤ) :
    ∀ (R : ℕ) (n0 : ℕ),
      (∀ k < R, ∀ n ≥ n0,
        (4 ^ k : ℤ) * H ≤
          ((x (n + 2 ^ k * m) - x n) - (x (n + (2 ^ k * m + 2 ^ k * m)) - x (n + 2 ^ k * m))).norm) →
      ∃ n_star ≥ n0,
        (R : ℤ) * (4 ^ R : ℤ) * H ≤
          4 * (4 ^ R : ℤ) * (x (n_star + m) - x n_star).norm -
            4 * (x (n0 + 2 ^ R * m) - x n0).norm := by
  intro R
  induction R with
  | zero =>
    intro n0 _
    refine ⟨n0, le_refl n0, ?_⟩
    simp
  | succ R ih =>
    intro n0 hdev
    let L := 2 ^ R * m
    rcases exists_dyadic_half_max_norm x n0 L with ⟨n1, hn1_cases, hn1_le⟩
    have hn1_ge : n0 ≤ n1 := by
      rcases hn1_cases with rfl | rfl <;> omega
    have htop := hdev R (Nat.lt_succ_self R) n0 (le_refl n0)
    change (4 ^ R : ℤ) * H ≤ ((x (n0 + L) - x n0) - (x (n0 + (L + L)) - x (n0 + L))).norm at htop
    have hstep1 : (4 ^ R : ℤ) * H ≤ 4 * (x (n1 + L) - x n1).norm - (x (n0 + (L + L)) - x n0).norm :=
      le_trans htop hn1_le
    have hdev_ih : ∀ k < R, ∀ n ≥ n1,
        (4 ^ k : ℤ) * H ≤
          ((x (n + 2 ^ k * m) - x n) - (x (n + (2 ^ k * m + 2 ^ k * m)) - x (n + 2 ^ k * m))).norm := by
      intro k hk n hn
      exact hdev k (Nat.lt_succ_of_lt hk) n (le_trans hn1_ge hn)
    rcases ih n1 hdev_ih with ⟨n_star, hn_star_ge, h_ih⟩
    refine ⟨n_star, le_trans hn1_ge hn_star_ge, ?_⟩
    have hLL : n0 + 2 ^ (R + 1) * m = n0 + (L + L) := by
      dsimp [L]
      ring
    have hpow : (4 ^ (R + 1) : ℤ) = 4 * (4 ^ R : ℤ) := by
      rw [pow_succ']
    rw [hLL, hpow, Nat.cast_add, Nat.cast_one]
    change (R : ℤ) * (4 ^ R : ℤ) * H ≤
      4 * (4 ^ R : ℤ) * (x (n_star + m) - x n_star).norm - 4 * (x (n1 + L) - x n1).norm at h_ih
    linear_combination 4 * h_ih + 4 * hstep1

/-- **2D Bounded-Step Dyadic Midpoint Straightness Theorem**:
For any walk `x : ℕ → GaussianInt` with 1-step coordinate bounds `|Δu| ≤ K, |Δy| ≤ K` (`0 < K`),
if `8 * (m + 1)^2 * K^2 ≤ R * H`, then from any `n0 : ℕ` there exist a dyadic scale `k < R`
and an index `n ≥ n0` where the 2D midpoint deviation norm is strictly less than `4^k * H`. -/
theorem exists_dyadic_scale_2d_midpoint_deviation_lt {x : ℕ → GaussianInt} {K H : ℤ} {m R : ℕ}
    (hK : 0 < K)
    (hre : ∀ n, |(x (n + 1)).re - (x n).re| ≤ K)
    (him : ∀ n, |(x (n + 1)).im - (x n).im| ≤ K)
    (hRH : 8 * ((m + 1 : ℕ) : ℤ) ^ 2 * (K * K) ≤ (R : ℤ) * H)
    (n0 : ℕ) :
    ∃ k < R, ∃ n ≥ n0,
      ((x (n + 2 ^ k * m) - x n) - (x (n + (2 ^ k * m + 2 ^ k * m)) - x (n + 2 ^ k * m))).norm <
        (4 ^ k : ℤ) * H := by
  by_contra hno
  push Not at hno
  rcases dyadic_norm_amplification x m H R n0 hno with ⟨n_star, _, h_amp⟩
  have h1_re := abs_lt.mp (abs_sub_lt_steps_mul_of_step_le (f := fun n => (x n).re) hK hre (le_refl m) (n0 := n_star))
  have h1_im := abs_lt.mp (abs_sub_lt_steps_mul_of_step_le (f := fun n => (x n).im) hK him (le_refl m) (n0 := n_star))
  have h_norm_star : (x (n_star + m) - x n_star).norm < 2 * ((m + 1 : ℕ) : ℤ) ^ 2 * (K * K) := by
    rw [norm_eq_sq_add_sq]
    simp
    push_cast at h1_re h1_im
    nlinarith
  have h_norm_nonneg : 0 ≤ (x (n0 + 2 ^ R * m) - x n0).norm := by
    rw [norm_eq_sq_add_sq]
    nlinarith [mul_self_nonneg (x (n0 + 2 ^ R * m) - x n0).re,
               mul_self_nonneg (x (n0 + 2 ^ R * m) - x n0).im]
  have hpow_pos : (0 : ℤ) < (4 ^ R : ℤ) := by positivity
  have h_upper : 4 * (4 ^ R : ℤ) * (x (n_star + m) - x n_star).norm -
      4 * (x (n0 + 2 ^ R * m) - x n0).norm <
      (4 ^ R : ℤ) * (8 * ((m + 1 : ℕ) : ℤ) ^ 2 * (K * K)) := by
    have hmul := mul_lt_mul_of_pos_left h_norm_star hpow_pos
    linarith
  have h_lower : (4 ^ R : ℤ) * (8 * ((m + 1 : ℕ) : ℤ) ^ 2 * (K * K)) ≤
      (R : ℤ) * (4 ^ R : ℤ) * H := by
    have hmul := mul_le_mul_of_nonneg_left hRH (by linarith : (0 : ℤ) ≤ (4 ^ R : ℤ))
    linarith
  linarith

/-- **Modulo-`M` Collision Cross-Product Divisibility & Lower Bound**:
For any two distinct first-quadrant Gaussian primes `⟨u1, y1⟩ ≠ ⟨u2, y2⟩` that are congruent
modulo `M > 0` in both coordinates, `M` divides their non-zero cross-product `y1 * u2 - u1 * y2`,
forcing `M ≤ |y1 * u2 - u1 * y2|`. -/
theorem mod_collision_cross_product_ge {u1 y1 u2 y2 M : ℤ}
    (hu1 : 0 < u1) (hy1 : 0 < y1) (hu2 : 0 < u2) (hy2 : 0 < y2)
    (hp1 : Prime (⟨u1, y1⟩ : GaussianInt)) (hp2 : Prime (⟨u2, y2⟩ : GaussianInt))
    (hne : u1 ≠ u2 ∨ y1 ≠ y2)
    (hdvd_u : M ∣ (u2 - u1))
    (hdvd_y : M ∣ (y2 - y1)) :
    M ∣ (y1 * u2 - u1 * y2) ∧ y1 * u2 - u1 * y2 ≠ 0 ∧ M ≤ |y1 * u2 - u1 * y2| := by
  rcases hdvd_u with ⟨ku, hku⟩
  rcases hdvd_y with ⟨ky, hky⟩
  have hcross_dvd : M ∣ (y1 * u2 - u1 * y2) := by
    refine ⟨y1 * ku - u1 * ky, ?_⟩
    linear_combination y1 * hku - u1 * hky
  have hcross_ne : y1 * u2 - u1 * y2 ≠ 0 := by
    intro hzero
    have hray : u1 * y2 = y1 * u2 := by linarith
    have heq := first_quadrant_prime_ray_injective hu1 hy1 hu2 hy2 hp1 hp2 hray
    rcases hne with h1 | h2
    · exact h1 heq.1
    · exact h2 heq.2
  have hcross_abs_dvd : M ∣ |y1 * u2 - u1 * y2| := (dvd_abs M (y1 * u2 - u1 * y2)).mpr hcross_dvd
  have hcross_abs_pos : 0 < |y1 * u2 - u1 * y2| := abs_pos.mpr hcross_ne
  exact ⟨hcross_dvd, hcross_ne, Int.le_of_dvd hcross_abs_pos hcross_abs_dvd⟩

/-- **Tropical `max` Step-Bound Preservation Lemma**:
If `a' - a ≤ L` and `b' - b ≤ L`, then `max a' b' - max a b ≤ L`. -/
lemma max_sub_max_le {a a' b b' L : ℤ} (ha : a' - a ≤ L) (hb : b' - b ≤ L) :
    max a' b' - max a b ≤ L := by
  omega

/-- **Tropical `min` Step-Bound Preservation Lemma**:
If `a' - a ≤ L` and `b' - b ≤ L`, then `min a' b' - min a b ≤ L`. -/
lemma min_sub_min_le {a a' b b' L : ℤ} (ha : a' - a ≤ L) (hb : b' - b ≤ L) :
    min a' b' - min a b ≤ L := by
  omega

/-- **2D Box Shell Trapping Theorem (via `level_set_barrier` and `max_sub_max_le`)**:
If at `N0`, `(u N0, y N0)` lies strictly inside `(u_min, u_max) × (y_min, y_max)`,
`|u(n+1) - u(n)| ≤ K`, `|y(n+1) - y(n)| ≤ K`, and no walk point for `n ≥ N0` lands in the
`K`-shell `0 ≤ max (max (u - u_max) (u_min - u)) (max (y - y_max) (y_min - y)) < K`,
then `(u (N0 + m), y (N0 + m))` remains strictly inside `(u_min, u_max) × (y_min, y_max)` for all `m`. -/
theorem box_shell_barrier {u y : ℕ → ℤ} {N0 : ℕ} {K u_min u_max y_min y_max : ℤ}
    (hu_step : ∀ n ≥ N0, |u (n + 1) - u n| ≤ K)
    (hy_step : ∀ n ≥ N0, |y (n + 1) - y n| ≤ K)
    (hu0 : u_min < u N0 ∧ u N0 < u_max)
    (hy0 : y_min < y N0 ∧ y N0 < y_max)
    (hwall : ∀ n ≥ N0, ¬ (0 ≤ max (max (u n - u_max) (u_min - u n)) (max (y n - y_max) (y_min - y n)) ∧
      max (max (u n - u_max) (u_min - u n)) (max (y n - y_max) (y_min - y n)) < K))
    (m : ℕ) :
    (u_min < u (N0 + m) ∧ u (N0 + m) < u_max) ∧
    (y_min < y (N0 + m) ∧ y (N0 + m) < y_max) := by
  let Φ : ℤ × ℤ → ℤ := fun p => max (max (p.1 - u_max) (u_min - p.1)) (max (p.2 - y_max) (y_min - p.2))
  have hstep : ∀ n ≥ N0, Φ (u (n + 1), y (n + 1)) - Φ (u n, y n) ≤ K := by
    intro n hn
    have hus := abs_le.mp (hu_step n hn)
    have hys := abs_le.mp (hy_step n hn)
    dsimp [Φ]
    omega
  have h0 : Φ (u N0, y N0) < 0 := by
    dsimp [Φ]
    omega
  have hlt := level_set_barrier hstep h0 hwall m
  dsimp [Φ] at hlt
  omega

/-- **The 4-Wall Last-Exit Lobster Trap Theorem**:
For any horizontal width `W > 0`, there exist a threshold `N1 : ℕ` and a vertical height bound
`H_W : ℤ` (`0 < H_W`, depending only on `W` and `C`) such that for ANY index `n0 ≥ N1` and duration `m : ℕ`,
if `(x n0).re ≤ (x (n0 + j)).re` for all `j ≤ m` (the Left Wall at `n0` is not recrossed) and
`(x n0).re + W ≤ (x (n0 + m)).re`, then there exists `j ≤ m` where the walk crosses the Right Wall box:
`(x n0).re + W ≤ (x (n0 + j)).re < (x n0).re + W + K` and `|(x (n0 + j)).im - (x n0).im| < H_W`. -/
theorem last_exit_right_wall_crossing {x : ℕ → GaussianInt} {C : ℤ}
    (hinj : Function.Injective x)
    (hwalk : ∀ n, Prime (x n) ∧ (x (n + 1) - x n).norm < C)
    (W : ℤ) (hW : 0 < W) :
    let K := |C| + 1
    ∃ (N1 : ℕ) (H_W : ℤ), 0 < H_W ∧
      ∀ (n0 : ℕ), N1 ≤ n0 → ∀ (m : ℕ),
        (∀ j ≤ m, (x n0).re ≤ (x (n0 + j)).re) →
        (x n0).re + W ≤ (x (n0 + m)).re →
        ∃ j ≤ m,
          (x n0).re + W ≤ (x (n0 + j)).re ∧
          (x (n0 + j)).re < (x n0).re + W + K ∧
          (∀ i ≤ j, (x (n0 + i)).re < (x n0).re + W + K ∧ |(x (n0 + i)).im - (x n0).im| < H_W) := by
  intro K
  have hK_pos : 0 < K := by dsimp [K]; linarith [abs_nonneg C]
  have hu_step : ∀ n, |(x (n + 1)).re - (x n).re| ≤ K := by
    intro n
    have hstep_norm := (hwalk n).2
    have hnorm_sub : (x (n + 1) - x n).norm =
        ((x (n + 1)).re - (x n).re) * ((x (n + 1)).re - (x n).re) +
        ((x (n + 1)).im - (x n).im) * ((x (n + 1)).im - (x n).im) := by
      rw [norm_eq_sq_add_sq]; simp
    have hsq : ((x (n + 1)).re - (x n).re) * ((x (n + 1)).re - (x n).re) ≤ K * K := by
      have hC_le : (x (n + 1) - x n).norm ≤ |C| := le_of_lt (lt_of_lt_of_le hstep_norm (le_abs_self C))
      have h_im_sq : 0 ≤ ((x (n + 1)).im - (x n).im) * ((x (n + 1)).im - (x n).im) := mul_self_nonneg _
      dsimp [K]; nlinarith [abs_nonneg C]
    exact abs_le_of_sq_le_sq (by linarith) hsq
  rcases local_strip_trapping hinj hwalk 0 1 (by omega) (W + K) with ⟨N1, H_W, hHW_pos, htrap⟩
  refine ⟨N1, H_W, hHW_pos, ?_⟩
  intro n0 hn0 m hleft hreach
  by_contra hno
  have hind : ∀ j ≤ m, ∀ i ≤ j,
      (x (n0 + i)).re < (x n0).re + W ∧ |(x (n0 + i)).im - (x n0).im| < H_W := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [Nat.add_zero, sub_self, abs_zero]
      exact ⟨by linarith, hHW_pos⟩
    | succ j ih =>
      intro hj1
      have ih_j := ih (by omega)
      have hstay_u : ∀ i ≤ j + 1,
          |(1 * (x (n0 + i)).re - 0 * (x (n0 + i)).im) - (1 * (x n0).re - 0 * (x n0).im)| ≤ W + K := by
        intro i hi
        have hlo := hleft i (le_trans hi hj1)
        have hi_cases : i ≤ j ∨ i = j + 1 := by omega
        rcases hi_cases with hij | rfl
        · have hhi := (ih_j i hij).1
          rw [abs_le]
          dsimp [K] at *
          refine ⟨by linarith, by linarith⟩
        · have hhi_j := (ih_j j (le_refl j)).1
          have hstep := (abs_le.mp (hu_step (n0 + j))).2
          rw [← add_assoc] at *
          rw [abs_le]
          dsimp [K] at *
          refine ⟨by linarith, by linarith⟩
      have hy_lt : |(x (n0 + (j + 1))).im - (x n0).im| < H_W := by
        have ht := htrap n0 hn0 (j + 1) hstay_u
        simpa using ht
      have hu_lt : (x (n0 + (j + 1))).re < (x n0).re + W := by
        by_contra hge
        have hhi_j := (ih_j j (le_refl j)).1
        have hstep := (abs_le.mp (hu_step (n0 + j))).2
        have hu_lt_WK : (x (n0 + (j + 1))).re < (x n0).re + W + K := by
          rw [← add_assoc] at *
          dsimp [K] at *
          linarith
        have hbox : ∀ i ≤ j + 1,
            (x (n0 + i)).re < (x n0).re + W + K ∧ |(x (n0 + i)).im - (x n0).im| < H_W := by
          intro i hi
          have hi_cases : i ≤ j ∨ i = j + 1 := by omega
          rcases hi_cases with hij | rfl
          · refine ⟨?_, (ih_j i hij).2⟩
            have h1 := (ih_j i hij).1
            dsimp [K] at *
            linarith
          · exact ⟨hu_lt_WK, hy_lt⟩
        exact hno ⟨j + 1, hj1, by linarith, hu_lt_WK, hbox⟩
      intro i hi
      have hi_cases : i ≤ j ∨ i = j + 1 := by omega
      rcases hi_cases with hij | rfl
      · exact ih_j i hij
      · exact ⟨hu_lt, hy_lt⟩
  have hm := (hind m (le_refl m) m (le_refl m)).1
  linarith

/-- **Finite-Excursion Running-Minimum Sub-Window Lemma**:
Whenever an integer sequence `f : ℕ → ℤ` advances by at least `W` over `[a, a + d]` (`f a + W ≤ f (a + d)`),
there exists a sub-window `[n0, n0 + m]` (`a ≤ n0`, `n0 + m = a + d`) on which `f n0` is a running minimum
(`∀ j ≤ m, f n0 ≤ f (n0 + j)`) and `f n0 + W ≤ f (n0 + m)`. -/
lemma exists_running_min_excursion (f : ℕ → ℤ) (W : ℤ) :
    ∀ (d a : ℕ), f a + W ≤ f (a + d) →
      ∃ n0 ≥ a, ∃ m : ℕ, n0 + m = a + d ∧
        (∀ j ≤ m, f n0 ≤ f (n0 + j)) ∧ f n0 + W ≤ f (n0 + m) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a hreach
    by_cases hmin : ∀ j ≤ d, f a ≤ f (a + j)
    · exact ⟨a, le_refl a, d, rfl, hmin, hreach⟩
    · push Not at hmin
      rcases hmin with ⟨j, hjd, hj_lt⟩
      have hj_pos : 0 < j := by
        by_contra hj0
        have : j = 0 := by omega
        subst this
        simp at hj_lt
      have hd_lt : d - j < d := by omega
      have hreach' : f (a + j) + W ≤ f ((a + j) + (d - j)) := by
        have heq : (a + j) + (d - j) = a + d := by omega
        rw [heq]
        linarith
      rcases ih (d - j) hd_lt (a + j) hreach' with ⟨n0, hn0_ge, m, hm_eq, hleft, hreach_n0⟩
      refine ⟨n0, by omega, m, by omega, hleft, hreach_n0⟩

/-- **Unconditional Right-Wall Crossing & Bounding-Box Theorem**:
For any width `W > 0`, there exist a threshold `N1 : ℕ` and height bound `H_W > 0` such that
whenever `(x a).re + W ≤ (x (a + d)).re` with `a ≥ N1`, there is a sub-window `[n0, n0 + j]`
(`a ≤ n0`, `n0 + j ≤ a + d`) that stays strictly inside `[u(n0), u(n0) + W + K) × (y(n0) - H_W, y(n0) + H_W)`
and lands in the Right Wall `[u(n0) + W, u(n0) + W + K)` at step `j`. -/
theorem unconditional_right_wall_crossing {x : ℕ → GaussianInt} {C : ℤ}
    (hinj : Function.Injective x)
    (hwalk : ∀ n, Prime (x n) ∧ (x (n + 1) - x n).norm < C)
    (W : ℤ) (hW : 0 < W) :
    let K := |C| + 1
    ∃ (N1 : ℕ) (H_W : ℤ), 0 < H_W ∧
      ∀ (a : ℕ), N1 ≤ a → ∀ (d : ℕ),
        (x a).re + W ≤ (x (a + d)).re →
        ∃ n0 ≥ a, ∃ j : ℕ, n0 + j ≤ a + d ∧
          (x n0).re + W ≤ (x (n0 + j)).re ∧
          (x (n0 + j)).re < (x n0).re + W + K ∧
          (∀ i ≤ j, (x n0).re ≤ (x (n0 + i)).re ∧
            (x (n0 + i)).re < (x n0).re + W + K ∧ |(x (n0 + i)).im - (x n0).im| < H_W) := by
  intro K
  rcases last_exit_right_wall_crossing hinj hwalk W hW with ⟨N1, H_W, hHW_pos, hcross⟩
  refine ⟨N1, H_W, hHW_pos, ?_⟩
  intro a ha d hreach
  rcases exists_running_min_excursion (fun n => (x n).re) W d a hreach with
    ⟨n0, hn0_ge, m, hm_eq, hleft, hreach_n0⟩
  rcases hcross n0 (le_trans ha hn0_ge) m hleft hreach_n0 with
    ⟨j, hjm, hj_lo, hj_hi, hbox⟩
  refine ⟨n0, hn0_ge, j, by omega, hj_lo, hj_hi, ?_⟩
  intro i hi
  exact ⟨hleft i (le_trans hi hjm), (hbox i hi).1, (hbox i hi).2⟩

/-- **The 3-Wall Simplex Triangle Trap Lemma**:
Whenever `(u a + y a) + 2 * W ≤ u (a + d) + y (a + d)` (`W > 0`, `|Δu| ≤ K`, `|Δy| ≤ K`),
there exists a sub-window `[n0, n0 + j]` (`a ≤ n0`, `n0 + j ≤ a + d`) such that:
1. `0 ≤ (u (n0 + i) - u n0) + (y (n0 + i) - y n0)` for all `i ≤ j`,
2. `|u (n0 + i) - u n0| < W + K` and `|y (n0 + i) - y n0| < W + K` for all `i ≤ j`
   (linear bounding-box radius `W + K` with zero composite barriers needed!), and
3. `W ≤ u (n0 + j) - u n0 ∨ W ≤ y (n0 + j) - y n0`. -/
theorem simplex_triangle_box_crossing {u y : ℕ → ℤ} {K W : ℤ}
    (hW : 0 < W)
    (hu_step : ∀ n, |u (n + 1) - u n| ≤ K)
    (hy_step : ∀ n, |y (n + 1) - y n| ≤ K)
    {a d : ℕ}
    (hreach : (u a + y a) + 2 * W ≤ u (a + d) + y (a + d)) :
    ∃ n0 ≥ a, ∃ j : ℕ, n0 + j ≤ a + d ∧
      (W ≤ u (n0 + j) - u n0 ∨ W ≤ y (n0 + j) - y n0) ∧
      (∀ i ≤ j,
        0 ≤ (u (n0 + i) - u n0) + (y (n0 + i) - y n0) ∧
        |u (n0 + i) - u n0| < W + K ∧
        |y (n0 + i) - y n0| < W + K) := by
  have hK_nonneg : 0 ≤ K := le_trans (abs_nonneg (u (0 + 1) - u 0)) (hu_step 0)
  rcases exists_running_min_excursion (fun n => u n + y n) (2 * W) d a hreach with
    ⟨n0, hn0_ge, m, hm_eq, hmin, hreach_n0⟩
  by_contra hno
  have hind : ∀ j ≤ m, ∀ i ≤ j,
      u (n0 + i) - u n0 < W ∧ y (n0 + i) - y n0 < W := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [Nat.add_zero, sub_self]
      exact ⟨ hW, hW⟩
    | succ j ih =>
      intro hj1
      have ih_j := ih (by omega)
      have hu_lt_WK : u (n0 + (j + 1)) - u n0 < W + K := by
        have h1 := (ih_j j (le_refl j)).1
        have h2 := (abs_le.mp (hu_step (n0 + j))).2
        rw [← add_assoc] at *
        linarith
      have hy_lt_WK : y (n0 + (j + 1)) - y n0 < W + K := by
        have h1 := (ih_j j (le_refl j)).2
        have h2 := (abs_le.mp (hy_step (n0 + j))).2
        rw [← add_assoc] at *
        linarith
      have h_both_lt : u (n0 + (j + 1)) - u n0 < W ∧ y (n0 + (j + 1)) - y n0 < W := by
        by_contra hnot_both
        have h_or : W ≤ u (n0 + (j + 1)) - u n0 ∨ W ≤ y (n0 + (j + 1)) - y n0 := by omega
        have hbox : ∀ i ≤ j + 1,
            0 ≤ (u (n0 + i) - u n0) + (y (n0 + i) - y n0) ∧
            |u (n0 + i) - u n0| < W + K ∧
            |y (n0 + i) - y n0| < W + K := by
          intro i hi
          have hsum := hmin i (le_trans hi hj1)
          have hsum' : 0 ≤ (u (n0 + i) - u n0) + (y (n0 + i) - y n0) := by linarith
          have hi_cases : i ≤ j ∨ i = j + 1 := by omega
          rcases hi_cases with hij | rfl
          · have h1 := (ih_j i hij).1
            have h2 := (ih_j i hij).2
            refine ⟨hsum', abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · refine ⟨hsum', abs_lt.mpr ⟨by linarith, hu_lt_WK⟩, abs_lt.mpr ⟨by linarith, hy_lt_WK⟩⟩
        exact hno ⟨n0, hn0_ge, j + 1, by omega, h_or, hbox⟩
      intro i hi
      have hi_cases : i ≤ j ∨ i = j + 1 := by omega
      rcases hi_cases with hij | rfl
      · exact ih_j i hij
      · exact h_both_lt
  have hm := hind m (le_refl m) m (le_refl m)
  linarith

/-- **Prime Walk Simplex Bounding-Box & Step-Count Lower Bound Theorem**:
For any prime walk `x` with step norm `< C` (`K = |C| + 1`) and any `W > 0`, whenever
`((x a).re + (x a).im) + 2 * W ≤ (x (a + d)).re + (x (a + d)).im`, there exists a sub-window
`[n0, n0 + j]` (`a ≤ n0`, `n0 + j ≤ a + d`) confined to the linear box `|Δu| < W + K, |Δy| < W + K`
with `0 ≤ Δu + Δy` and step count satisfying `W < (j + 1) * K`. -/
theorem walk_simplex_box_crossing {x : ℕ → GaussianInt} {C : ℤ}
    (hwalk : ∀ n, Prime (x n) ∧ (x (n + 1) - x n).norm < C)
    {W : ℤ} (hW : 0 < W) {a d : ℕ}
    (hreach : ((x a).re + (x a).im) + 2 * W ≤ (x (a + d)).re + (x (a + d)).im) :
    let K := |C| + 1
    ∃ n0 ≥ a, ∃ j : ℕ, n0 + j ≤ a + d ∧
      W < ((j + 1 : ℕ) : ℤ) * K ∧
      (W ≤ (x (n0 + j)).re - (x n0).re ∨ W ≤ (x (n0 + j)).im - (x n0).im) ∧
      (∀ i ≤ j,
        0 ≤ ((x (n0 + i)).re - (x n0).re) + ((x (n0 + i)).im - (x n0).im) ∧
        |(x (n0 + i)).re - (x n0).re| < W + K ∧
        |(x (n0 + i)).im - (x n0).im| < W + K) := by
  intro K
  have hK_pos : 0 < K := by dsimp [K]; linarith [abs_nonneg C]
  have hu_step : ∀ n, |(x (n + 1)).re - (x n).re| ≤ K := by
    intro n
    have hstep_norm := (hwalk n).2
    have hnorm_sub : (x (n + 1) - x n).norm =
        ((x (n + 1)).re - (x n).re) * ((x (n + 1)).re - (x n).re) +
        ((x (n + 1)).im - (x n).im) * ((x (n + 1)).im - (x n).im) := by
      rw [norm_eq_sq_add_sq]; simp
    have hsq : ((x (n + 1)).re - (x n).re) * ((x (n + 1)).re - (x n).re) ≤ K * K := by
      have hC_le : (x (n + 1) - x n).norm ≤ |C| := le_of_lt (lt_of_lt_of_le hstep_norm (le_abs_self C))
      have h_im_sq : 0 ≤ ((x (n + 1)).im - (x n).im) * ((x (n + 1)).im - (x n).im) := mul_self_nonneg _
      dsimp [K]; nlinarith [abs_nonneg C]
    exact abs_le_of_sq_le_sq (by linarith) hsq
  have hy_step : ∀ n, |(x (n + 1)).im - (x n).im| ≤ K := by
    intro n
    have hstep_norm := (hwalk n).2
    have hnorm_sub : (x (n + 1) - x n).norm =
        ((x (n + 1)).re - (x n).re) * ((x (n + 1)).re - (x n).re) +
        ((x (n + 1)).im - (x n).im) * ((x (n + 1)).im - (x n).im) := by
      rw [norm_eq_sq_add_sq]; simp
    have hsq : ((x (n + 1)).im - (x n).im) * ((x (n + 1)).im - (x n).im) ≤ K * K := by
      have hC_le : (x (n + 1) - x n).norm ≤ |C| := le_of_lt (lt_of_lt_of_le hstep_norm (le_abs_self C))
      have h_re_sq : 0 ≤ ((x (n + 1)).re - (x n).re) * ((x (n + 1)).re - (x n).re) := mul_self_nonneg _
      dsimp [K]; nlinarith [abs_nonneg C]
    exact abs_le_of_sq_le_sq (by linarith) hsq
  rcases simplex_triangle_box_crossing (u := fun n => (x n).re) (y := fun n => (x n).im)
      hW hu_step hy_step hreach with
    ⟨n0, hn0_ge, j, hj_le, h_or, hbox⟩
  have hsteps : W < ((j + 1 : ℕ) : ℤ) * K := by
    rcases h_or with hu_ge | hy_ge
    · have hlt := abs_sub_lt_steps_mul_of_step_le (f := fun n => (x n).re) hK_pos hu_step (le_refl j) (n0 := n0)
      have hle := le_abs_self ((x (n0 + j)).re - (x n0).re)
      linarith
    · have hlt := abs_sub_lt_steps_mul_of_step_le (f := fun n => (x n).im) hK_pos hy_step (le_refl j) (n0 := n0)
      have hle := le_abs_self ((x (n0 + j)).im - (x n0).im)
      linarith
  exact ⟨n0, hn0_ge, j, hj_le, hsteps, h_or, hbox⟩

/-- **Simplex Box Unit-Group Square Bound**:
For any `M > 0` with `S0^2 + 1 = q0 * M` and any `W > 0` with `4 * (W + (|C| + 1)) ≤ M`,
whenever `((x a).re + (x a).im) + 2 * W ≤ (x (a + d)).re + (x (a + d)).im` and
`∀ n ≥ a, M * M < (x n).norm`, we have `W < (U_M.card * U_M.card) * (|C| + 1)`. -/
theorem walk_simplex_units_sq_bound {x : ℕ → GaussianInt} {C S0 M q0 W : ℤ}
    (hinj : Function.Injective x)
    (hwalk : ∀ n, Prime (x n) ∧ (x (n + 1) - x n).norm < C)
    (hM : 0 < M) (hW : 0 < W)
    (hS0 : S0 * S0 + 1 = q0 * M)
    (hWM : 4 * (W + (|C| + 1)) ≤ M)
    {a d : ℕ}
    (hnorm : ∀ n ≥ a, M * M < (x n).norm)
    (hreach : ((x a).re + (x a).im) + 2 * W ≤ (x (a + d)).re + (x (a + d)).im) :
    W < (((((Finset.Ico 0 M).filter (fun res => Nat.Coprime res.natAbs M.natAbs)).card *
      ((Finset.Ico 0 M).filter (fun res => Nat.Coprime res.natAbs M.natAbs)).card : ℕ) : ℤ)) * (|C| + 1) := by
  let K := |C| + 1
  have hK_pos : 0 < K := by dsimp [K]; linarith [abs_nonneg C]
  rcases walk_simplex_box_crossing hwalk hW hreach with
    ⟨n0, hn0_ge, j, hj_le, hsteps, _, hbox⟩
  have hcop : ∀ i ≤ j, Nat.Coprime (x (n0 + i)).norm.natAbs M.natAbs := by
    intro i _
    exact coprime_norm_of_prime (by omega) (hnorm (n0 + i) (by omega)) (hwalk (n0 + i)).1
  have hwidth : ∀ i1 ≤ j, ∀ i2 ≤ j,
      2 * |(x (n0 + i2)).re - (x (n0 + i1)).re| < M ∧
      2 * |(x (n0 + i2)).im - (x (n0 + i1)).im| < M := by
    intro i1 hi1 i2 hi2
    have h1_re := abs_lt.mp (hbox i1 hi1).2.1
    have h1_im := abs_lt.mp (hbox i1 hi1).2.2
    have h2_re := abs_lt.mp (hbox i2 hi2).2.1
    have h2_im := abs_lt.mp (hbox i2 hi2).2.2
    have h_re : |(x (n0 + i2)).re - (x (n0 + i1)).re| < 2 * (W + K) :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have h_im : |(x (n0 + i2)).im - (x (n0 + i1)).im| < 2 * (W + K) :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    dsimp [K] at h_re h_im
    refine ⟨by linarith, by linarith⟩
  have hle := box_steps_le_units_sq hinj hM hS0 hcop hwidth
  have hle_z : ((j + 1 : ℕ) : ℤ) ≤
      ((((Finset.Ico 0 M).filter (fun res => Nat.Coprime res.natAbs M.natAbs)).card *
        ((Finset.Ico 0 M).filter (fun res => Nat.Coprime res.natAbs M.natAbs)).card : ℕ) : ℤ) := by
    exact_mod_cast hle
  have hmul := mul_le_mul_of_nonneg_right hle_z (by omega : 0 ≤ K)
  dsimp [K] at hsteps hmul
  push_cast at hmul ⊢
  linarith

/-- **Simplex Box Double-Sieve Bound**:
Combines `walk_simplex_box_crossing` with `steps_le_strip_double_sieve` on any simplex excursion
`((x a).re + (x a).im) + 2 * W ≤ (x (a + d)).re + (x (a + d)).im` with `2 * (W + (|C| + 1)) ≤ A * M2`. -/
theorem walk_simplex_double_sieve_bound {x : ℕ → GaussianInt}
    {C A B r s M1 qM1 S0 M2 q0 u_bez v_bez W : ℤ}
    (hinj : Function.Injective x)
    (hwalk : ∀ n, Prime (x n) ∧ (x (n + 1) - x n).norm < C)
    (hA : 0 < A) (hB : 0 ≤ B) (hM1 : 0 < M1) (hM2 : 0 < M2) (hW : 0 < W)
    (hbez_AB : r * A + s * B = 1)
    (hM1_dvd : A * A + B * B = M1 * qM1)
    (hS0 : S0 * S0 + 1 = q0 * M2)
    (hbez_M2 : u_bez * (A + B * S0) + v_bez * M2 = 1)
    (hWM2 : 2 * (W + (|C| + 1)) ≤ A * M2)
    {a d : ℕ}
    (hnorm1 : ∀ n ≥ a, M1 * M1 < (x n).norm)
    (hnorm2 : ∀ n ≥ a, M2 * M2 < (x n).norm)
    (hreach : ((x a).re + (x a).im) + 2 * W ≤ (x (a + d)).re + (x (a + d)).im) :
    W < (((((2 * ((A + B) * (W + (|C| + 1))) / M1).toNat + 2) *
      ((Finset.Ico 0 M1).filter (fun res => Nat.Coprime res.natAbs M1.natAbs)).card *
      ((Finset.Ico 0 M2).filter (fun res => Nat.Coprime res.natAbs M2.natAbs)).card : ℕ) : ℤ)) *
      (|C| + 1) := by
  let K := |C| + 1
  have hK_pos : 0 < K := by dsimp [K]; linarith [abs_nonneg C]
  let R_w := (A + B) * (W + K)
  have hRw_nonneg : 0 ≤ R_w := mul_nonneg (by omega) (by omega)
  rcases walk_simplex_box_crossing hwalk hW hreach with
    ⟨n0, hn0_ge, j, hj_le, hsteps, _, hbox⟩
  have hcop1 : ∀ i ≤ j, Nat.Coprime (x (n0 + i)).norm.natAbs M1.natAbs := by
    intro i _
    exact coprime_norm_of_prime (by omega) (hnorm1 (n0 + i) (by omega)) (hwalk (n0 + i)).1
  have hcop2 : ∀ i ≤ j, Nat.Coprime (x (n0 + i)).norm.natAbs M2.natAbs := by
    intro i _
    exact coprime_norm_of_prime (by omega) (hnorm2 (n0 + i) (by omega)) (hwalk (n0 + i)).1
  have hwidth : ∀ i1 ≤ j, ∀ i2 ≤ j,
      |(x (n0 + i2)).re - (x (n0 + i1)).re| < A * M2 := by
    intro i1 hi1 i2 hi2
    have h1_re := abs_lt.mp (hbox i1 hi1).2.1
    have h2_re := abs_lt.mp (hbox i2 hi2).2.1
    have h_re : |(x (n0 + i2)).re - (x (n0 + i1)).re| < 2 * (W + K) :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    dsimp [K] at h_re
    linarith
  have hstay : ∀ i ≤ j,
      |(B * (x (n0 + i)).re - A * (x (n0 + i)).im) - (B * (x n0).re - A * (x n0).im)| ≤ R_w := by
    intro i hi
    have hi_re := abs_lt.mp (hbox i hi).2.1
    have hi_im := abs_lt.mp (hbox i hi).2.2
    rw [abs_le]
    dsimp [R_w]
    refine ⟨by nlinarith, by nlinarith⟩
  have hle := steps_le_strip_double_sieve hinj hA hM1 hM2 hRw_nonneg hbez_AB hM1_dvd hS0 hbez_M2
    hcop1 hcop2 hwidth hstay
  have hle_z : ((j + 1 : ℕ) : ℤ) ≤
      ((((2 * R_w / M1).toNat + 2) *
        ((Finset.Ico 0 M1).filter (fun res => Nat.Coprime res.natAbs M1.natAbs)).card *
        ((Finset.Ico 0 M2).filter (fun res => Nat.Coprime res.natAbs M2.natAbs)).card : ℕ) : ℤ) := by
    exact_mod_cast hle
  have hmul := mul_le_mul_of_nonneg_right hle_z (by omega : 0 ≤ K)
  dsimp [R_w, K] at hsteps hmul
  push_cast at hmul ⊢
  linarith

/-- **Simplex Box Single-Modulus Line-Units Bound**:
Specializes `walk_simplex_double_sieve_bound` to `A = 1, B = 0, M1 = 1`, requiring only
`S0^2 + 1 = q0 * M` and `2 * (W + (|C| + 1)) ≤ M`. -/
theorem walk_simplex_line_units_bound {x : ℕ → GaussianInt}
    {C S0 M q0 W : ℤ}
    (hinj : Function.Injective x)
    (hwalk : ∀ n, Prime (x n) ∧ (x (n + 1) - x n).norm < C)
    (hM : 0 < M) (hW : 0 < W)
    (hS0 : S0 * S0 + 1 = q0 * M)
    (hWM : 2 * (W + (|C| + 1)) ≤ M)
    {a d : ℕ}
    (hnorm : ∀ n ≥ a, M * M < (x n).norm)
    (hreach : ((x a).re + (x a).im) + 2 * W ≤ (x (a + d)).re + (x (a + d)).im) :
    W < (((((2 * ((1 + 0) * (W + (|C| + 1))) / 1).toNat + 2) *
      ((Finset.Ico 0 (1 : ℤ)).filter (fun res => Nat.Coprime res.natAbs (1 : ℤ).natAbs)).card *
      ((Finset.Ico 0 M).filter (fun res => Nat.Coprime res.natAbs M.natAbs)).card : ℕ) : ℤ)) *
      (|C| + 1) := by
  have h1_le_M : 1 ≤ M := by linarith [abs_nonneg C]
  have hnorm1 : ∀ n ≥ a, (1 : ℤ) * 1 < (x n).norm := by
    intro n hn
    have h := hnorm n hn
    nlinarith
  exact walk_simplex_double_sieve_bound (r := 1) (s := 0) (qM1 := 1) (u_bez := 1) (v_bez := 0)
    hinj hwalk (by omega) (by omega) (by omega) hM hW (by ring) (by ring) hS0 (by ring)
    (by linarith) hnorm1 hnorm hreach

end Erdos952
