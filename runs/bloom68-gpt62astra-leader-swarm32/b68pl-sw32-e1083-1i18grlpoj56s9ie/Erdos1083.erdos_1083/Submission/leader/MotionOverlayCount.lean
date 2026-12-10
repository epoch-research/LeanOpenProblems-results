import FormalConjecturesUtil

/-!
# Finite aggregation of local incidence bounds for rich motions

For a finite family of motions, assume that a partition supports only a bounded number of
interacting pairs of cells per motion. A local *sum-of-rich-masses* estimate then gives
a global estimate after retaining the rich cells of each motion and transposing the sums.
This module also calculates choices of the coarse cell capacity, the number of subcolors
per cell, and the local polynomial degree in dimension three. It assumes no geometry;
construction of the partition and the local incidence theorem are separate inputs.
-/

namespace Erdos1083.Overlay

/-- Double-count heavy matches of motions in pairs of cells. The weight may simply be the
(real) cardinality of the set of points matched in that pair of cells. -/
theorem sum_rich_overlay {γ κ : Type*} (G : Finset γ) (C : Finset κ) (w : γ → κ → ℝ)
    {r J u H : ℝ} (hu : 0 ≤ u)
    (hrich : ∀ g ∈ G, r ≤ ∑ c ∈ C, w g c)
    (hoverlay : ∀ g ∈ G, ((C.filter fun c ↦ 0 < w g c).card : ℝ) ≤ J)
    (hlight : 2 * J * u ≤ r)
    (hlocal : ∀ c ∈ C, (∑ g ∈ G with u ≤ w g c, w g c) ≤ H) :
    (G.card : ℝ) * r ≤ 2 * C.card * H := by
  classical
  let h : γ → κ → ℝ := fun g c ↦ if u ≤ w g c then w g c else 0
  have per_g : ∀ g ∈ G, r ≤ 2 * ∑ c ∈ C, h g c := by
    intro g hg
    have hsplit : (∑ c ∈ C, w g c) ≤
        (∑ c ∈ C, h g c) + ∑ c ∈ C, if 0 < w g c then u else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro c hc
      dsimp [h]
      split_ifs <;> linarith
    rw [← Finset.sum_filter (fun c ↦ 0 < w g c) (fun _ ↦ u), Finset.sum_const,
      nsmul_eq_mul] at hsplit
    have hsupp := mul_le_mul_of_nonneg_right (hoverlay g hg) hu
    linarith [hrich g hg]
  have per_c : ∀ c ∈ C, (∑ g ∈ G, h g c) ≤ H := by
    intro c hc
    simpa [h, Finset.sum_filter] using hlocal c hc
  calc
    (G.card : ℝ) * r = ∑ _ ∈ G, r := by simp
    _ ≤ ∑ g ∈ G, 2 * ∑ c ∈ C, h g c := Finset.sum_le_sum per_g
    _ = 2 * ∑ c ∈ C, ∑ g ∈ G, h g c := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ _ ∈ C, H := by gcongr 1; exact Finset.sum_le_sum per_c
    _ = 2 * C.card * H := by simp [mul_assoc]

/-- In a colored geometric partition with coarse capacity `L` and `b` subcolors, the
family of visible cell-pairs for each motion is expected to have size `O((n/L)*b²)`,
whereas the total number of possible pairs is `O((n*b/L)²)`. At local threshold
`r*L/(2*n*c*b²)` a local mass bound `z*(L/b)²*D` yields a global second moment
`2*a*z*n²*r*D`. The constants `a,c,z` can also absorb integer roundings or log losses. -/
theorem rich_second_moment {γ κ : Type*} (G : Finset γ) (C : Finset κ) (w : γ → κ → ℝ)
    {n r L b D a c z : ℝ} (hn : 0 < n) (hr : 0 ≤ r) (hL : 0 < L) (hb : 0 < b)
    (hD : 0 ≤ D) (hc : 0 < c) (hz : 0 ≤ z)
    (htot : (C.card : ℝ) ≤ a * (n * b / L)^2)
    (hoverlay : ∀ g ∈ G, ((C.filter fun k ↦ 0 < w g k).card : ℝ) ≤ c * n / L * b^2)
    (hrich : ∀ g ∈ G, r ≤ ∑ k ∈ C, w g k)
    (hlocal : ∀ k ∈ C, (∑ g ∈ G with r * L / (2 * n * c * b^2) ≤ w g k, w g k) ≤
      z * (L / b)^2 * D) :
    (G.card : ℝ) * r^2 ≤ 2 * a * z * (n^2 * r * D) := by
  have eq : 2 * (c * n / L * b^2) * (r * L / (2 * n * c * b^2)) = r := by
    field_simp
  have hs := sum_rich_overlay G C w (by positivity) hrich hoverlay eq.le hlocal
  calc
    (G.card : ℝ) * r^2 = (G.card * r) * r := by ring
    _ ≤ (2 * C.card * (z * (L / b)^2 * D)) * r := mul_le_mul_of_nonneg_right hs hr
    _ ≤ (2 * (a * (n * b / L)^2) * (z * (L / b)^2 * D)) * r := by gcongr
    _ = 2 * a * z * (n^2 * r * D) := by field_simp

/-- Real-scale output for a dyadic partition and subcoloring. `L` is the coarse cell
capacity, `b` the number of subcolors, and `D` the local degree. The equalities are
pre-rounding, so the constants in `rich_second_moment` may absorb constant factors. -/
structure ScaleBounds (n r K L b D : ℝ) : Prop where
  one_le_b : 1 ≤ b
  one_le_D : 1 ≤ D
  one_le_local_size : 1 ≤ L / b
  cap_le_n : L ≤ n
  local_degree : (L / b)^2 = D^3
  curve_budget : K^2 * n ^ ((1 : ℝ)/2) ≤ b * D
  threshold : r * L = K * n * b^2 * D
  global_budget : n^2 * r * D ≤ K^2 * n ^ ((10 : ℝ)/3)

private theorem scales_aux {p K r : ℝ} (hp : 1 ≤ p) (hK : 1 ≤ K) (hKp : K ≤ p)
    (hlo : K * p^8 ≤ r) (hhi : r ≤ p^12) :
    ∃ L b y : ℝ, 1 ≤ b ∧ 1 ≤ y ∧ L = b * y^3 ∧ L ≤ p^12 ∧
      K^2 * p^6 ≤ b * y^2 ∧ r * L = K * p^12 * b^2 * y^2 ∧
      (p^12)^2 * r * y^2 ≤ K^2 * p^40 := by
  have hp0 : 0 < p := by linarith
  have hK0 : 0 < K := by linarith
  have hr0 : 0 < r := (show 0 < K * p^8 by positivity).trans_le hlo
  have hp12 : 0 < p^12 := by positivity
  let q := max (p^3) (p^12 / r)
  have hqp : p^3 ≤ q := le_max_left _ _
  have hqr : p^12 / r ≤ q := le_max_right _ _
  have hq0 : 0 < q := (by positivity : 0 < p^3).trans_le hqp
  have hqquad : K * q ≤ p^4 := by
    rcases max_choice (p^3) (p^12/r) with e | e
    · change q = p^3 at e
      rw [e, pow_succ _ 3, mul_comm]
      gcongr
    · change q = p^12/r at e
      rw [e, ← mul_div_assoc]
      apply (div_le_iff₀ hr0).2
      calc
        K * p^12 = p^4 * (K * p^8) := by ring
        _ ≤ p^4 * r := by gcongr
  let v := r * q / p^12
  have hv : 1 ≤ v := by
    apply (one_le_div hp12).2
    simpa [mul_comm] using (div_le_iff₀ hr0).mp hqr
  have hvpos : 0 < v := by linarith
  let t := v ^ ((1:ℝ)/3)
  have ht : 1 ≤ t := Real.one_le_rpow hv (by norm_num)
  have htpos : 0 < t := by linarith
  have ht3 : t^3 = v := by
    dsimp only [t]; rw [← Real.rpow_mul_natCast hvpos.le]; norm_num
  have htupper : t ≤ p := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (3:ℕ) ≠ 0) hp0.le
    rw [ht3]
    rcases max_choice (p^3) (p^12/r) with e | e
    · change q = p^3 at e
      change r * q / p^12 ≤ p^3
      apply (div_le_iff₀ hp12).2
      rw [e, mul_comm r]
      gcongr
    · change q = p^12/r at e
      change r * q / p^12 ≤ p^3
      rw [e, mul_div_cancel₀ _ hr0.ne', div_self hp12.ne']
      exact one_le_pow₀ hp
  have hqt : q * t ≤ p^4 := by
    rcases max_choice (p^3) (p^12/r) with e | e
    · change q = p^3 at e
      rw [e, pow_succ _ 3]
      gcongr
    · change q = p^12/r at e
      have ht1 : t = 1 := by
        dsimp [t, v]
        rw [e, mul_div_cancel₀ _ hr0.ne', div_self hp12.ne', Real.one_rpow]
      rw [ht1, mul_one]
      exact (le_mul_of_one_le_left hq0.le hK).trans hqquad
  let y := K * q / t
  have hy : 1 ≤ y := by
    apply (one_le_div htpos).2
    have hppow : p ≤ p^3 := by simpa only [pow_one] using pow_le_pow_right₀ hp (by decide : 1 ≤ 3)
    exact htupper.trans (hppow.trans (hqp.trans (le_mul_of_one_le_left hq0.le hK)))
  have hL : t^2 * y^3 = (K*q)^3 / t := by dsimp only [y]; field_simp
  have hD : t^2 * y^2 = K^2 * q^2 := by dsimp only [y]; field_simp
  have hvr : r * q = p^12 * t^3 := by
    rw [ht3]; dsimp [v]; field_simp
  refine ⟨t^2 * y^3, t^2, y, one_le_pow₀ ht, hy, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    calc (K*q)^3 / t ≤ (K*q)^3 := div_le_self (by positivity) ht
         _ ≤ (p^4)^3 := pow_le_pow_left₀ (by positivity) hqquad 3
         _ = p^12 := by ring
  · rw [hD]
    calc K^2 * p^6 = K^2 * (p^3)^2 := by ring
         _ ≤ K^2 * q^2 := by gcongr
  · rw [hL]
    dsimp only [y]
    field_simp
    simpa only [mul_comm (p^12)] using hvr
  · calc
      (p^12)^2 * r * y^2 = K^2 * (p^12)^3 * (q*t) := by
        dsimp only [y]
        field_simp
        exact hvr
      _ ≤ K^2 * (p^12)^3 * p^4 := by gcongr
      _ = K^2 * p^40 := by ring

/-- Choose overlay parameters for every richness in `[K n^(2/3),n]`, simultaneously:
`b=1` when `r ≤ n^(3/4)`; above that crossover use `b = (r/n^(3/4))^(2/3)` colors.
The slack `K` covers polylogarithms, constants and a strict margin over the local degree. -/
theorem exists_scales {n r K : ℝ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hKhi : K ≤ n ^ ((1:ℝ)/12)) (hrlo : K * n ^ ((2:ℝ)/3) ≤ r) (hrhi : r ≤ n) :
    ∃ L b D : ℝ, ScaleBounds n r K L b D := by
  let p := n ^ ((1:ℝ)/12)
  have hn0 : 0 ≤ n := by linarith
  have hp : 1 ≤ p := Real.one_le_rpow hn (by norm_num)
  have he (j : ℕ) : p^j = n ^ (((1:ℝ)/12) * j) :=
    (Real.rpow_mul_natCast hn0 _ _).symm
  have h12 : p^12 = n := by norm_num [he]
  have h8 : p^8 = n ^ ((2:ℝ)/3) := by norm_num [he]
  have h6 : p^6 = n ^ ((1:ℝ)/2) := by norm_num [he]
  have h40 : p^40 = n ^ ((10:ℝ)/3) := by norm_num [he]
  obtain ⟨L,b,y,hb,hy,hyL,hLn,hBD,hthreshold,hbudget⟩ := scales_aux (r := r) hp hK hKhi
    (by simpa only [h8] using hrlo) (by simpa only [h12] using hrhi)
  have hbpos : 0 < b := by linarith
  have hLdiv : L/b = y^3 := by rw [hyL]; field_simp
  refine ⟨L,b,y^2,hb,one_le_pow₀ hy,?_,?_,?_,?_,?_,?_⟩
  · rw [hLdiv]; exact one_le_pow₀ hy
  · simpa only [h12] using hLn
  · rw [hLdiv]; ring
  · simpa only [h6] using hBD
  · simpa only [h12] using hthreshold
  · simpa only [h12, h40] using hbudget

/-- The trivial capacity bound `L` in each coarse cell is enough for all variety
dimensions at least two in a subcoloring argument. -/
theorem ScaleBounds.surface_budget {n r K L b D : ℝ} (h : ScaleBounds n r K L b D) :
    L ≤ b * D^2 := by
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one h.one_le_b
  have hD : 0 ≤ D := zero_le_one.trans h.one_le_D
  have hy : (L/b)^2 ≤ (D^2)^2 := by
    rw [h.local_degree, ← pow_mul]
    exact pow_le_pow_right₀ h.one_le_D (by decide)
  have hdiv := le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (sq_nonneg D) hy
  simpa only [mul_comm] using (div_le_iff₀ hb).1 hdiv

/-- Applying the localized mass bound at threshold `K D / (2 c)` to these parameters
yields a second moment of exponent `10/3`; log losses in `K` appear only as `K²`.
-/
theorem ScaleBounds.second_moment {γ κ : Type*} (G : Finset γ) (C : Finset κ) (w : γ → κ → ℝ)
    {n r K L b D a c z : ℝ} (h : ScaleBounds n r K L b D) (hn : 0 < n) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hc : 0 < c) (hz : 0 ≤ z)
    (htot : (C.card : ℝ) ≤ a * (n * b / L)^2)
    (hoverlay : ∀ g ∈ G, ((C.filter fun k ↦ 0 < w g k).card : ℝ) ≤ c * n / L * b^2)
    (hrich : ∀ g ∈ G, r ≤ ∑ k ∈ C, w g k)
    (hlocal : ∀ k ∈ C, (∑ g ∈ G with K * D / (2*c) ≤ w g k, w g k) ≤ z * (L/b)^2 * D) :
    (G.card : ℝ) * r^2 ≤ 2 * a * z * K^2 * n ^ ((10:ℝ)/3) := by
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one h.one_le_b
  have hL : 0 < L := (div_pos_iff_of_pos_right hb).mp (zero_lt_one.trans_le h.one_le_local_size)
  have hD := zero_le_one.trans h.one_le_D
  have hth : r * L / (2 * n * c * b^2) = K * D / (2*c) := by
    rw [h.threshold]; field_simp
  have hm := rich_second_moment G C w hn hr hL hb hD hc hz htot hoverlay hrich
    (by rwa [hth])
  calc (G.card : ℝ) * r^2 ≤ 2 * a * z * (n^2 * r * D) := hm
       _ ≤ 2 * a * z * (K^2 * n ^ ((10:ℝ)/3)) :=
           mul_le_mul_of_nonneg_left h.global_budget (by positivity)
       _ = 2 * a * z * K^2 * n ^ ((10:ℝ)/3) := by ring

end Erdos1083.Overlay
