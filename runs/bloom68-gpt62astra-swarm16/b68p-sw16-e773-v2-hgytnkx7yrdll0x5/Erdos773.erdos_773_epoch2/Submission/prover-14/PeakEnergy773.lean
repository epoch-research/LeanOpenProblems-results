import Mathlib

/-!
# Additive energy of large cyclic derivative Fourier coefficients

We use the unnormalized Fourier sum and the positive standard additive character.
The rectangular Cauchy argument below is pair-indexed, so it applies to arbitrary
subsets of the spectrum, in particular to every true graph inside it.

The first Cauchy step costs `n` before squaring again. Cauchy on the rectangle costs
`n²`, and orthogonality in the free translation gives `n`, leaving only collisions
of joint lag-frequency differences. Thus the fourth-power factor is `n² · n² · n = n⁵`.
-/

namespace PeakEnergy773

open Finset
open scoped BigOperators ComplexConjugate

variable {n : ℕ} [NeZero n]

/-- Derivative Fourier coefficient, with `+k*x` in the standard character. -/
noncomputable def derivCoeff (f : ZMod n → ℂ) (h k : ZMod n) : ℂ :=
  ∑ x, f (x + h) * conj (f x) * ZMod.stdAddChar (k * x)

/-- Unnormalized derivative peak. -/
noncomputable def peak (f : ZMod n → ℂ) (h k : ZMod n) : ℝ := ‖derivCoeff f h k‖

private lemma char_norm (a : ZMod n) : ‖ZMod.stdAddChar a‖ = 1 :=
  Circle.norm_coe (ZMod.toCircle a)

private lemma char_pair (a b : ZMod n) :
    ZMod.stdAddChar a * conj (ZMod.stdAddChar b) = ZMod.stdAddChar (a - b) := by
  rw [AddChar.map_sub_eq_div, div_eq_mul_inv, Complex.inv_eq_conj (char_norm b)]

/-- Orthogonality in the free translation: shift the sum by one. -/
private lemma char_sum (d : ZMod n) :
    ∑ x : ZMod n, ZMod.stdAddChar (x * d) = if d = 0 then (n : ℂ) else 0 := by
  by_cases hd : d = 0
  · simp [hd, AddChar.map_zero_eq_one, ZMod.card]
  rw [if_neg hd]
  have hχ : ZMod.stdAddChar d ≠ 1 := fun h => hd (ZMod.injective_stdAddChar (N := n)
    (h.trans ZMod.stdAddChar.map_zero_eq_one.symm))
  have ht : ∑ x : ZMod n, ZMod.stdAddChar ((x + 1) * d) = ∑ x, ZMod.stdAddChar (x * d) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun x => ZMod.stdAddChar (x * d))
  apply eq_zero_of_mul_eq_self_right hχ
  rw [sum_mul, ← ht]
  exact sum_congr rfl fun x _ => by rw [add_mul, one_mul, AddChar.map_add_eq_mul]

/-- Expansion common to the rectangle and to character orthogonality. -/
private lemma gram_expand {P X : Type*} (s : Finset P) (t : Finset X) (u : P → X → ℂ) :
    ((∑ x ∈ t, ‖∑ p ∈ s, u p x‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ s, ∑ q ∈ s, ∑ x ∈ t, u p x * conj (u q x) := by
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_comm

private lemma cyclic_parseval (u : ZMod n → ℂ) :
    (∑ k : ZMod n, ‖∑ x, u x * ZMod.stdAddChar (k * x)‖ ^ 2) = n * ∑ x, ‖u x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [gram_expand (univ : Finset (ZMod n)) univ (fun x k => u x * ZMod.stdAddChar (k * x))]
  have hp (x y k : ZMod n) :
      u x * ZMod.stdAddChar (k * x) * conj (u y * ZMod.stdAddChar (k * y)) =
        (u x * conj (u y)) * ZMod.stdAddChar (k * (x - y)) := by
    rw [map_mul (starRingEnd ℂ), mul_sub, ← char_pair]; ring
  simp_rw [hp, ← mul_sum, char_sum, sub_eq_zero, mul_ite, mul_zero]
  simp [Complex.mul_conj', mul_sum, mul_comm]

/-- The Fourier mass in a single lag fiber is at most `n²` (no normalization). -/
theorem peak_sq_sum_lag_le (f : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (h : ZMod n) :
    (∑ k, peak f h k ^ 2) ≤ (n : ℝ) ^ 2 := calc
  _ = (n : ℝ) * ∑ x, ‖f (x + h) * conj (f x)‖ ^ 2 := cyclic_parseval _
  _ ≤ (n : ℝ) * ∑ _x : ZMod n, (1 : ℝ) := by
    gcongr with x
    rw [norm_mul, Complex.norm_conj]
    simpa using pow_le_pow_left₀ (by positivity)
      (mul_le_mul (hf (x + h)) (hf x) (norm_nonneg _) zero_le_one) 2
  _ = _ := by simp [ZMod.card, sq]

/-- Every fiber of the `τ*n` spectrum has at most `1/τ²` points when `τ > 0`. -/
theorem peak_fiber_bound (f : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (h : ZMod n)
    (F : Finset (ZMod n)) {τ : ℝ} (hτ : 0 ≤ τ) (hp : ∀ k ∈ F, τ * n ≤ peak f h k) :
    (F.card : ℝ) * τ ^ 2 ≤ 1 := by
  have hu : (F.card : ℝ) * (τ * n) ^ 2 ≤ (n : ℝ) ^ 2 := calc
    _ = ∑ _k ∈ F, (τ * n) ^ 2 := by simp
    _ ≤ ∑ k ∈ F, peak f h k ^ 2 := sum_le_sum fun k hk =>
      pow_le_pow_left₀ (by positivity) (hp k hk) 2
    _ ≤ ∑ k, peak f h k ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ ≤ _ := peak_sq_sum_lag_le f hf h
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  apply (mul_le_mul_iff_left₀ (pow_pos hn 2)).mp
  convert! hu using 1 <;> ring

/-- One elementary Cauchy step against a disk-valued factor. -/
private lemma disk_sum_cs {X : Type*} (s : Finset X) (a v : X → ℂ) (ha : ∀ x ∈ s, ‖a x‖ ≤ 1) :
    ‖∑ x ∈ s, a x * v x‖ ^ 2 ≤ s.card * ∑ x ∈ s, ‖v x‖ ^ 2 := by
  calc
    _ ≤ (∑ x ∈ s, ‖v x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le s fun x hx => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ha x hx)) 2
    _ ≤ _ := by simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun x => ‖v x‖)

/-- Cauchy on the two free rectangle coordinates, then orthogonality in the free translation. -/
private lemma rectangle_test (f : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (b : ZMod n × ZMod n → ℂ) :
    ‖∑ p, b p * derivCoeff f p.1 p.2‖ ^ 2 ≤ (n : ℝ) ^ 3 * ∑ p, ‖b p‖ ^ 2 := by
  let K (h x : ZMod n) := ∑ k, b (h, k) * ZMod.stdAddChar (x * k)
  let a (p : ZMod n × ZMod n) := f (p.2 + p.1) * conj (f p.2)
  have he : ∑ p, b p * derivCoeff f p.1 p.2 = ∑ p, a p * K p.1 p.2 := by
    simp only [Fintype.sum_prod_type, derivCoeff, mul_sum, K, a]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun k _ => ?_
    rw [mul_comm x k]; ring
  have ha (p : ZMod n × ZMod n) (_ : p ∈ univ) : ‖a p‖ ≤ 1 := by
    dsimp [a]; rw [norm_mul, Complex.norm_conj]
    simpa using mul_le_mul (hf (p.2 + p.1)) (hf p.2) (norm_nonneg _) zero_le_one
  rw [he]
  calc
    _ ≤ (univ : Finset (ZMod n × ZMod n)).card * ∑ p, ‖K p.1 p.2‖ ^ 2 := disk_sum_cs _ _ _ ha
    _ = _ := by
      simp only [card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul, Fintype.sum_prod_type, K]
      simp_rw [cyclic_parseval (fun k => b (_, k)), ← mul_sum]; ring

section Collision

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- Group the contributions of ordered pairs by both coordinates of their difference. -/
private def collect {R : Type*} [AddCommMonoid R] (G : Finset V) (w : V → V → R) (r : V) : R :=
  ∑ a ∈ G, ∑ b ∈ G, if a - b = r then w a b else 0

private lemma sum_collect_mul {R : Type*} [Semiring R] (G : Finset V)
    (w : V → V → R) (F : V → R) :
    ∑ r, collect G w r * F r = ∑ a ∈ G, ∑ b ∈ G, w a b * F (a - b) := by
  simp_rw [collect, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp

private def diffCount (G : Finset V) : V → ℝ := collect G (fun _ _ => 1)

private lemma sum_sq_diffCount (G : Finset V) : ∑ r, diffCount G r ^ 2 = G.addEnergy G := by
  simp_rw [sq]
  change ∑ r, collect G (fun _ _ => (1 : ℝ)) r * diffCount G r = _
  rw [sum_collect_mul G (fun _ _ => (1 : ℝ)) (diffCount G)]
  simp only [one_mul, diffCount, collect, addEnergy, card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_product]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  simp only [sub_eq_sub_iff_add_eq_add, add_comm d b, eq_comm]

omit [Fintype V] in
private lemma norm_collect_le (G : Finset V) (w : V → V → ℂ)
    (hw : ∀ a b, ‖w a b‖ ≤ 1) (r : V) :
    ‖collect G w r‖ ≤ diffCount G r := by
  unfold diffCount collect
  exact norm_sum_le_of_le G fun a _ => norm_sum_le_of_le G fun b _ => by
    split_ifs
    · exact hw a b
    · simp

end Collision

private noncomputable def wave (f : ZMod n → ℂ) (p : ZMod n × ZMod n) (x : ZMod n) : ℂ :=
  f (x + p.1) * ZMod.stdAddChar (p.2 * x)

private lemma wave_correlation (f : ZMod n → ℂ) (p q : ZMod n × ZMod n) :
    ∑ x, wave f p x * conj (wave f q x) = ZMod.stdAddChar (-((p.2 - q.2) * q.1)) *
      derivCoeff f (p.1 - q.1) (p.2 - q.2) := by
  let k := p.2 - q.2
  change _ = ZMod.stdAddChar (-(k * q.1)) * derivCoeff f (p.1 - q.1) k
  rw [derivCoeff, mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight q.1)
  intro x
  change wave f p x * conj (wave f q x) = ZMod.stdAddChar (-(k * q.1)) *
    (f (x + q.1 + (p.1 - q.1)) * conj (f (x + q.1)) * ZMod.stdAddChar (k * (x + q.1)))
  rw [show x + q.1 + (p.1 - q.1) = x + p.1 by abel]
  unfold wave
  rw [map_mul (starRingEnd ℂ)]
  calc
    _ = (f (x + p.1) * conj (f (x + q.1))) *
        (ZMod.stdAddChar (p.2 * x) * conj (ZMod.stdAddChar (q.2 * x))) := by ring
    _ = _ := by
      rw [char_pair, show p.2 * x - q.2 * x = -(k * q.1) + k * (x + q.1) by dsimp [k]; ring,
        AddChar.map_add_eq_mul]; ring

/-- After the first squaring, the two translated waves contribute their joint difference.
Square again on the rectangle; a common free translation gives the single orthogonality
factor `n` in `rectangle_test`. Only equal lag AND frequency differences can collide. -/
private lemma square_rows (f : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (G : Finset (ZMod n × ZMod n)) (c : ZMod n × ZMod n → ℂ) (hc : ∀ p, ‖c p‖ = 1) :
    (∑ x, ‖∑ p ∈ G, c p * wave f p x‖ ^ 2) ^ 2 ≤ (n : ℝ) ^ 3 * G.addEnergy G := by
  let w (p q : ZMod n × ZMod n) := c p * conj (c q) * ZMod.stdAddChar (-((p.2 - q.2) * q.1))
  let b := collect G w
  have hw (p q) : ‖w p q‖ ≤ 1 := by
    simp only [w, norm_mul, Complex.norm_conj, hc, char_norm, one_mul, le_refl]
  have hpair (p q : ZMod n × ZMod n) :
      ∑ x, (c p * wave f p x) * conj (c q * wave f q x) =
        w p q * derivCoeff f (p - q).1 (p - q).2 := by
    calc
      _ = (c p * conj (c q)) * ∑ x, wave f p x * conj (wave f q x) := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [map_mul (starRingEnd ℂ)]; ring
      _ = _ := by rw [wave_correlation]; dsimp [w]; ring
  have he : ((∑ x, ‖∑ p ∈ G, c p * wave f p x‖ ^ 2 : ℝ) : ℂ) =
      ∑ r, b r * derivCoeff f r.1 r.2 := by
    rw [gram_expand G univ (fun p x => c p * wave f p x)]
    simp_rw [hpair]
    exact (sum_collect_mul G w (fun r => derivCoeff f r.1 r.2)).symm
  have hnon : 0 ≤ ∑ x, ‖∑ p ∈ G, c p * wave f p x‖ ^ 2 := by positivity
  calc
    _ = ‖∑ r, b r * derivCoeff f r.1 r.2‖ ^ 2 := by rw [← he, Complex.norm_of_nonneg hnon]
    _ ≤ _ := rectangle_test f hf b
    _ ≤ (n : ℝ) ^ 3 * ∑ r, diffCount G r ^ 2 := by
      gcongr with r
      exact norm_collect_le G w hw r
    _ = _ := by rw [sum_sq_diffCount]

/-- Hereditary fourth-moment estimate for the sum of the peaks on any set of graph points. -/
theorem sum_peak_fourth_le (f : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (G : Finset (ZMod n × ZMod n)) :
    (∑ p ∈ G, peak f p.1 p.2) ^ 4 ≤ (n : ℝ) ^ 5 * G.addEnergy G := by
  choose c hc halign using fun p : ZMod n × ZMod n =>
    Complex.exists_norm_eq_mul_self (derivCoeff f p.1 p.2)
  let v (x : ZMod n) := ∑ p ∈ G, c p * wave f p x
  have he : ((∑ p ∈ G, peak f p.1 p.2 : ℝ) : ℂ) = ∑ x, conj (f x) * v x := calc
    _ = ∑ p ∈ G, c p * derivCoeff f p.1 p.2 := by
      rw [Complex.ofReal_sum]
      exact sum_congr rfl fun p _ => halign p
    _ = _ := by
      simp only [v, wave, derivCoeff, mul_sum]
      rw [sum_comm]; exact sum_congr rfl fun x _ => sum_congr rfl fun p _ => by ring
  have hnon : 0 ≤ ∑ p ∈ G, peak f p.1 p.2 := sum_nonneg fun p _ => norm_nonneg _
  have hcs : (∑ p ∈ G, peak f p.1 p.2) ^ 2 ≤ (n : ℝ) * ∑ x, ‖v x‖ ^ 2 := calc
    _ = ‖∑ x, conj (f x) * v x‖ ^ 2 := by rw [← he, Complex.norm_of_nonneg hnon]
    _ ≤ _ := by
      simpa [ZMod.card] using disk_sum_cs univ (fun x => conj (f x)) v
        (fun x _ => (Complex.norm_conj _).le.trans (hf x))
  calc
    _ = ((∑ p ∈ G, peak f p.1 p.2) ^ 2) ^ 2 := by ring
    _ ≤ ((n : ℝ) * ∑ x, ‖v x‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs 2
    _ = (n : ℝ) ^ 2 * (∑ x, ‖v x‖ ^ 2) ^ 2 := mul_pow ..
    _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 3 * G.addEnergy G) :=
      mul_le_mul_of_nonneg_left (square_rows f hf G c hc) (sq_nonneg _)
    _ = _ := by ring

/-- Quantitative graph energy at threshold `τ*n`. No primality, density, or maximality
assumption is needed. In fact the frequency need not even be single-valued in the lag. -/
theorem graph_energy (f : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (G : Finset (ZMod n × ZMod n))
    {τ : ℝ} (hτ : 0 ≤ τ) (hp : ∀ p ∈ G, τ * n ≤ peak f p.1 p.2) :
    (G.card : ℝ) ^ 4 * τ ^ 4 / n ≤ G.addEnergy G := by
  have ht : (G.card : ℝ) * (τ * n) ≤ ∑ p ∈ G, peak f p.1 p.2 := calc
    _ = ∑ _p ∈ G, τ * n := by simp
    _ ≤ _ := sum_le_sum hp
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  apply (div_le_iff₀ hn).mpr
  apply (mul_le_mul_iff_right₀ (pow_pos hn 4)).mp
  calc
    _ = ((G.card : ℝ) * (τ * n)) ^ 4 := by ring
    _ ≤ (∑ p ∈ G, peak f p.1 p.2) ^ 4 := pow_le_pow_left₀ (by positivity) ht 4
    _ ≤ _ := sum_peak_fourth_le f hf G
    _ = _ := by ring

end PeakEnergy773

#print axioms PeakEnergy773.peak_fiber_bound
#print axioms PeakEnergy773.sum_peak_fourth_le
#print axioms PeakEnergy773.graph_energy
