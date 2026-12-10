import Submission.CapStats

/-! # Ordered wedges and scalar moments at a fixed cap

`Ec` counts common neighbors of ordered *distinct* roots, divided by `n²`.
Putting the diagonal back gives the degree second moment. We keep its exact
contribution until the order tends to infinity; no degree cutoff is assumed.
-/

open Finset SimpleGraph Filter Topology
open scoped Classical
noncomputable section
namespace Cap713.Stats.Moments

variable {n t : ℕ}

/-- Mean codegree with zero on the diagonal. -/
def Ec (G : Graph n) := avg2 fun p q ↦ (code G p q : ℝ)

/-- The diagonal correction to the mean codegree. -/
def meanCorrection (G : Graph n) := (∑ l, (G.degree l : ℝ)) / (n : ℝ)^2

private lemma pool_center (G : Graph n) (p q l : Fin n) :
    l ∈ pool G p q ↔ p ∈ G.neighborFinset l ∧ q ∈ G.neighborFinset l := by
  simp only [pool, mem_inter, mem_neighborFinset]
  rw [G.adj_comm p l, G.adj_comm q l]

private lemma sum_mem_all (s : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ i, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by rw [sum_ite_mem, univ_inter]

private lemma sum_pool (G : Graph n) :
    (∑ p, ∑ q, ((pool G p q).card : ℝ)) = ∑ l, (G.degree l : ℝ)^2 := by
  calc
    _ = ∑ p, ∑ q, ∑ l, if l ∈ pool G p q then (1 : ℝ) else 0 := by simp
    _ = ∑ p, ∑ l, ∑ q, if l ∈ pool G p q then (1 : ℝ) else 0 :=
      sum_congr rfl (fun _ _ ↦ sum_comm)
    _ = ∑ l, ∑ p, ∑ q, if l ∈ pool G p q then (1 : ℝ) else 0 := sum_comm
    _ = _ := by simp_rw [pool_center, ite_and, ← ite_sum_zero, sum_mem_all]; simp [sq]

/-- Reinstating the equal roots counts all ordered pairs of neighbors at each center. -/
theorem degreeSecond_eq (G : Graph n) :
    (∑ l, (G.degree l : ℝ)^2) / (n : ℝ)^2 = Ec G + meanCorrection G := by
  have h (p q : Fin n) : ((pool G p q).card : ℝ) =
      (code G p q : ℝ) + (if p = q then (G.degree p : ℝ) else 0) := by
    by_cases hpq : p = q
    · subst q; simp [code, pool]
    · simp [code, hpq]
  rw [Ec, avg2, meanCorrection, ← add_div, ← sum_pool]
  simp [h, sum_add_distrib]

/-- The ordered wedge identity; the predecessor is taken in `ℝ`, also at isolated vertices. -/
theorem Ec_eq_wedges (G : Graph n) :
    Ec G = (∑ l, (G.degree l : ℝ) * ((G.degree l : ℝ) - 1)) / (n : ℝ)^2 := by
  simp_rw [mul_sub, ← sq, mul_one, sum_sub_distrib, sub_div]
  rw [degreeSecond_eq]; exact (add_sub_cancel_right _ _).symm

/-- The handshake lemma in the normalization used by `edgeRatio`. -/
theorem edgeRatio_eq (G : Graph n) :
    edgeRatio G = (∑ l, (G.degree l : ℝ)) / ((n : ℝ) * Real.sqrt n) := by
  have hh : (∑ l, (G.degree l : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [edgeRatio, hh, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg n) (by norm_num) (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem meanCorrection_eq (G : Graph n) : meanCorrection G = edgeRatio G / Real.sqrt n := by
  rw [edgeRatio_eq, div_div, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n), ← sq]; rfl

/-- Jensen's lower bound, retaining the diagonal correction. -/
theorem jensen (hn : 0 < n) (G : Graph n) : (edgeRatio G)^2 - meanCorrection G ≤ Ec G := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hCS := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun l ↦ (G.degree l : ℝ))
  simp only [card_univ, Fintype.card_fin] at hCS
  rw [sub_le_iff_le_add, ← degreeSecond_eq, edgeRatio_eq, div_pow, mul_pow,
    Real.sq_sqrt hn'.le, mul_comm ((n : ℝ)^2), ← div_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (div_le_iff₀ hn').2 (by simpa only [mul_comm (n : ℝ)] using hCS)

/-- Expansion about `sqrt (t*n)`, in terms of the statistics of the ordered roots. -/
theorem varDeg_eq (hn : 0 < n) (t : ℕ) (G : Graph n) :
    varDeg t G = Ec G + meanCorrection G - 2 * Real.sqrt t * edgeRatio G + t := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : Real.sqrt n ≠ 0 := by positivity
  have hD : (diam t n)^2 = (t : ℝ)*n := Real.sq_sqrt (by positivity)
  have hcross : Real.sqrt n * meanCorrection G = edgeRatio G := by
    rw [meanCorrection_eq, mul_div_cancel₀ _ hs]
  calc
    varDeg t G = (∑ l, (G.degree l : ℝ)^2) / (n : ℝ)^2 -
        2 * diam t n * meanCorrection G + t := by
      have hex (l : Fin n) : ((G.degree l : ℝ) - diam t n)^2 =
          (G.degree l : ℝ)^2 - (2 * diam t n) * G.degree l + (diam t n)^2 := by ring
      simp only [varDeg, hex, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, hD, meanCorrection]
      field_simp
    _ = _ := by rw [degreeSecond_eq, ← hcross, diam, Real.sqrt_mul (Nat.cast_nonneg t)]; ring

/-- The correction is at most one at positive order, without any moment assumption. -/
theorem meanCorrection_le_one (hn : 0 < n) (G : Graph n) : meanCorrection G ≤ 1 := by
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)).2
  calc
    (∑ l, (G.degree l : ℝ)) ≤ ∑ _ : Fin n, (n : ℝ) := by
      refine sum_le_sum fun l _ ↦ ?_
      exact_mod_cast (show G.degree l ≤ n by simpa using (G.degree_lt_card_verts l).le)
    _ = _ := by simp [sq]

/-- Bounded mean codegree suffices to make the diagonal negligible. Jensen first bounds
`edgeRatio`, and the diagonal is exactly `edgeRatio / sqrt n`. -/
theorem tendsto_meanCorrection {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    (G : (i : ι) → Graph (N i)) (hn : Tendsto N F atTop) {K : ℝ}
    (hK : ∀ᶠ i in F, Ec (G i) ≤ K) : Tendsto (fun i ↦ meanCorrection (G i)) F (𝓝 0) := by
  have hS : Tendsto (fun i ↦ Real.sqrt (N i)) F atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  refine squeeze_zero' (.of_forall fun i ↦ by unfold meanCorrection; positivity) ?_
    (hS.const_div_atTop (K+2))
  filter_upwards [hn.eventually_gt_atTop 0, hK] with i hi hKi
  rw [meanCorrection_eq]; apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  nlinarith only [jensen hi (G i), meanCorrection_le_one hi (G i), hKi,
    sq_nonneg (edgeRatio (G i) - 1/2)]

private lemma avg2_mono {f g : Fin n → Fin n → ℝ} (h : ∀ x y, f x y ≤ g x y) :
    avg2 f ≤ avg2 g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ h x y) (sq_nonneg _)

private lemma avg2_const (hn : 0 < n) (a : ℝ) : (avg2 fun _ _ : Fin n ↦ a) = a := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [avg2, sq, ← mul_assoc, hn']

private lemma avg2_add (f g : Fin n → Fin n → ℝ) :
    avg2 (fun x y ↦ f x y + g x y) = avg2 f + avg2 g := by simp [avg2, sum_add_distrib, add_div]

private lemma avg2_scale (f : Fin n → Fin n → ℝ) (a : ℝ) :
    avg2 (fun x y ↦ a * f x y) = a * avg2 f := by simp [avg2, ← mul_sum, mul_div_assoc]

private lemma avg2_div (f : Fin n → Fin n → ℝ) (a : ℝ) :
    avg2 (fun x y ↦ f x y / a) = avg2 f / a := by simp [avg2, ← sum_div, div_right_comm]

/-- A deficit costs one unit of mean codegree per unit of deficit; the only upward
contributions are at `t+1` and in the high tail. -/
theorem Ec_add_deficit_le (hn : 0 < n) (t : ℕ) (G : Graph n) :
    Ec G + deficit t G ≤ t + surplusOne t G + high t G := by
  unfold Ec deficit surplusOne high wd
  rw [← avg2_const hn (t : ℝ), ← avg2_add, ← avg2_add, ← avg2_add]
  apply avg2_mono; intro x y
  set c := code G x y
  by_cases hc : c ≤ t
  · simp [Nat.cast_sub hc, show c ≠ t+1 by omega, show ¬ t+2 ≤ c by omega]
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    by_cases he : c = t+1
    · simp [he]
    · simp [he, show t+2 ≤ c by omega]

theorem bad_add_surplusOne_le_one (hn : 0 < n) (t : ℕ) (G : Graph n) :
    bad t G + surplusOne t G ≤ 1 := by
  unfold bad surplusOne; rw [← avg2_add]
  conv_rhs => rw [← avg2_const hn 1]
  apply avg2_mono; intro x y
  by_cases h : code G x y = t+1
  · simp [reg, h]
  · simp only [h, if_false, add_zero]; split <;> norm_num

theorem low_le_two (hn : 0 < n) (G : Graph n) : low G ≤ 2 := by
  unfold low wd; rw [← avg2_const hn 2]
  apply avg2_mono; intro x y
  split_ifs with h
  · exact_mod_cast h
  · norm_num

/-- A codegree of at most two costs at least `t-2` in deficit. -/
theorem low_le_deficit (ht : 2 < t) (G : Graph n) : low G ≤ 2 / ((t : ℝ)-2) * deficit t G := by
  have ht' : (2 : ℝ) < t := by exact_mod_cast ht
  have hp : (0 : ℝ) < t-2 := by linarith
  unfold low wd deficit; rw [← avg2_scale]
  apply avg2_mono; intro x y
  by_cases hc : code G x y ≤ 2
  · have hc' : (code G x y : ℝ) ≤ 2 := by exact_mod_cast hc
    simp only [hc, if_true, Nat.cast_sub (show code G x y ≤ t by omega)]
    calc
      _ ≤ (2 : ℝ) := hc'
      _ = 2 / ((t : ℝ)-2) * (t-2) := (div_mul_cancel₀ _ hp.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · simp only [hc, if_false]; positivity

/-- A bad codegree is either strictly below `t` or costs at least `t+2` in the high tail. -/
theorem bad_le_deficit_add_high (t : ℕ) (G : Graph n) :
    bad t G ≤ deficit t G + high t G / ((t : ℝ)+2) := by
  unfold bad deficit high wd; rw [← avg2_div, ← avg2_add]
  apply avg2_mono; intro x y
  unfold reg; set c := code G x y
  by_cases h : c = t ∨ c = t+1
  · simp only [h, if_true]; positivity
  · simp only [h, if_false]
    by_cases hhi : t+2 ≤ c
    · have hc' : (t : ℝ)+2 ≤ c := by exact_mod_cast hhi
      rw [if_pos hhi, Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_add]
      exact (one_le_div (by positivity)).2 hc'
    · rw [if_neg hhi, zero_div, add_zero]
      exact_mod_cast (show 1 ≤ t-c by omega)

/-- Removing the exact codegree leaves the low bad pairs, the single surplus, and the tail. -/
theorem wd_ne_le (t : ℕ) (G : Graph n) : wd G (· ≠ t) ≤
    (t : ℝ) * bad t G + ((t : ℝ)+1) * surplusOne t G + high t G := by
  unfold wd bad surplusOne high
  rw [wd, ← avg2_scale, ← avg2_scale, ← avg2_add, ← avg2_add]
  apply avg2_mono; intro x y
  unfold reg; set c := code G x y
  by_cases he : c = t
  · simp [he]
  by_cases he' : c = t+1
  · simp [he']
  by_cases hh : t+2 ≤ c
  · simp [he, he', hh]
  · simpa [he, he', hh] using (show c ≤ t by omega)

/-- Pointwise on the large-degree event, `d ≤ 2*(d-D)`. -/
theorem largeDeg_le_four_var (t : ℕ) (G : Graph n) : largeDeg t G ≤ 4 * varDeg t G := by
  unfold largeDeg varDeg; rw [← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine sum_le_sum fun l _ ↦ ?_
  split_ifs with h
  · calc
      _ ≤ (2 * ((G.degree l : ℝ) - diam t n))^2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
      _ = _ := by ring
  · positivity

private lemma zero_of_upper {ι : Type*} {F : Filter ι} {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (h : ∀ r > 0, ∀ᶠ i in F, f i ≤ r) : Tendsto f F (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ ha ↦ .of_forall fun i ↦ ha.trans_le (hf i), ?_⟩
  intro r hr
  filter_upwards [h (r/2) (by linarith)] with i hi
  linarith

private lemma posPart_vanish {ι : Type*} {F : Filter ι} {f : ι → ℝ}
    (h : ∀ r > 0, ∀ᶠ i in F, f i ≤ r) : Tendsto (fun i ↦ max (f i) 0) F (𝓝 0) :=
  zero_of_upper (fun _ ↦ le_max_right _ _) (fun r hr ↦ (h r hr).mono fun _ hi ↦ max_le hi hr.le)

/-- Once bad, single-surplus, and high masses vanish, the entire off-exact wedge mass
vanishes. No restriction on the other degrees or codegrees is needed. -/
theorem tendsto_wd_ne_zero {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    (t : ℕ) (G : (i : ι) → Graph (N i))
    (hbad : Tendsto (fun i ↦ bad t (G i)) F (𝓝 0))
    (hsur : Tendsto (fun i ↦ surplusOne t (G i)) F (𝓝 0))
    (hW : ∀ r > 0, ∀ᶠ i in F, high t (G i) ≤ r) :
    Tendsto (fun i ↦ wd (G i) (· ≠ t)) F (𝓝 0) := by
  have hhi := zero_of_upper (fun i ↦ (by unfold high wd avg2; positivity : 0 ≤ high t (G i))) hW
  refine squeeze_zero' (.of_forall fun i ↦ by unfold wd avg2; positivity)
    (.of_forall fun i ↦ wd_ne_le t (G i)) ?_
  simpa only [mul_zero, add_zero] using
    (((hbad.const_mul (t : ℝ)).add (hsur.const_mul ((t : ℝ)+1))).add hhi)

/-- The scalar output at a fixed cap. One-sided distributional information is stated as
an eventual bound at every strictly weaker threshold, with no extra subsequences. -/
structure Bounds {ι : Type*} (F : Filter ι) {N : ι → ℕ} (t : ℕ) (G : (i : ι) → Graph (N i))
    (u b z : ℝ) : Prop where
  hu0 : 0 ≤ u
  hb0 : 0 ≤ b
  hb1 : b ≤ 1
  hz0 : 0 ≤ z
  hz1 : z ≤ 1
  hdeficit : (1 - 32/((t : ℝ)-2)) * u ≤ z
  hbad_deficit : b ≤ (1 + (32/((t : ℝ)-2))/((t : ℝ)+2)) * u
  hdisjoint : b ≤ 1-z
  huz : u ≤ 1.001*z
  hbz : b ≤ 1.001*z
  hbhalf : b ≤ 0.501
  hbsq : b^2 ≤ 0.502*z
  hV : ∀ r > z, ∀ᶠ i in F, varDeg t (G i) ≤ r
  hL : ∀ r > 4*z, ∀ᶠ i in F, largeDeg t (G i) ≤ r
  hW : ∀ r > 32/((t : ℝ)-2)*u, ∀ᶠ i in F, high t (G i) ≤ r
  hdiag : Tendsto (fun i ↦ meanCorrection (G i)) F (𝓝 0)
  hEc : ∀ c < (t : ℝ), ∀ᶠ i in F, c ≤ Ec (G i)
  hwd : z = 0 → Tendsto (fun i ↦ wd (G i) (· ≠ t)) F (𝓝 0)

private lemma numeric_bounds {α u b z : ℝ} (hα : α ≤ 1/3000) (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (huz : (1-α)*u ≤ z) (hbu : b ≤ u + α*u) (hd : b ≤ 1-z) :
    u ≤ 1.001*z ∧ b ≤ 1.001*z ∧ b ≤ 0.501 ∧ b^2 ≤ 0.502*z := by
  have hau := mul_le_mul_of_nonneg_right hα hu
  have hu' : u ≤ 1.001*z := by linarith only [hau, huz, hz]
  have hb' : b ≤ 1.001*z := by linarith only [hau, huz, hbu, hz]
  have hbhalf : b ≤ 0.501 := by linarith only [hb', hd]
  refine ⟨hu', hb', hbhalf, ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right hbhalf hb, hb', hz]

/-- Scalar and degree-moment conclusions from the edge lower bound and the high/low
comparison, along any nontrivial filter on which the three supplied scalars converge. -/
theorem moment_bounds {ι : Type*} {F : Filter ι} [F.NeBot] {N : ι → ℕ}
    (G : (i : ι) → Graph (N i)) (hn : Tendsto N F atTop) (ht : 100000 ≤ t)
    (hedge : ∀ c < Real.sqrt t, ∀ᶠ i in F, c ≤ edgeRatio (G i))
    (htail : ∀ ε > 0, ∀ᶠ i in F, high t (G i) ≤ 16 * low (G i) + ε) {u b z : ℝ}
    (hdef : Tendsto (fun i ↦ deficit t (G i)) F (𝓝 u))
    (hbad : Tendsto (fun i ↦ bad t (G i)) F (𝓝 b))
    (hsur : Tendsto (fun i ↦ surplusOne t (G i)) F (𝓝 z)) : Bounds F t G u b z := by
  have hnpos := hn.eventually_gt_atTop 0
  have ht' : (100000 : ℝ) ≤ t := by exact_mod_cast ht
  let α : ℝ := 32/((t : ℝ)-2)
  have hα0 : 0 ≤ α := div_nonneg (by norm_num) (by linarith)
  have hα : α ≤ 1/3000 := (div_le_iff₀ (by linarith : 0 < (t : ℝ)-2)).2 (by linarith)
  have d0 (i) : 0 ≤ deficit t (G i) := by unfold deficit avg2; positivity
  have b0 (i) : 0 ≤ bad t (G i) := by unfold bad avg2; positivity
  have s0 (i) : 0 ≤ surplusOne t (G i) := by unfold surplusOne avg2; positivity
  have v0 (i) : 0 ≤ varDeg t (G i) := by unfold varDeg; positivity
  have hu0 := ge_of_tendsto' hdef d0
  have hb0 := ge_of_tendsto' hbad b0
  have hz0 := ge_of_tendsto' hsur s0
  have hdis : b+z ≤ 1 := le_of_tendsto (hbad.add hsur)
    (hnpos.mono fun i hi ↦ bad_add_surplusOne_le_one hi t (G i))
  -- The tail comparison already bounds Ec at fixed t, before any use of Jensen.
  have hcorr : Tendsto (fun i ↦ meanCorrection (G i)) F (𝓝 0) := by
    apply tendsto_meanCorrection G hn (K := (t : ℝ)+34)
    filter_upwards [hnpos, htail 1 (by norm_num)] with i hi htaili
    linarith only [Ec_add_deficit_le hi t (G i), d0 i, b0 i, bad_add_surplusOne_le_one hi t (G i),
      low_le_two hi (G i), htaili]
  -- Record exactly the positive errors allowed by the two one-sided hypotheses.
  let T i := max (high t (G i) - 16*low (G i)) 0
  have hT : Tendsto T F (𝓝 0) := posPart_vanish fun r hr ↦
    (htail r hr).mono fun _ hi ↦ by linarith only [hi]
  let E i := max (Real.sqrt t - edgeRatio (G i)) 0
  have hE : Tendsto E F (𝓝 0) := posPart_vanish fun r hr ↦
    (hedge (Real.sqrt t-r) (by linarith)).mono fun _ hi ↦ by linarith only [hi]
  let W i := α * deficit t (G i) + T i
  have hWlim : Tendsto W F (𝓝 (α*u)) := by simpa only [add_zero] using (hdef.const_mul α).add hT
  have hWi (i) : high t (G i) ≤ W i := by
    have herr : high t (G i) - 16*low (G i) ≤ T i := le_max_left _ _
    calc
      _ ≤ 16 * low (G i) + T i := by linarith only [herr]
      _ ≤ 16 * (2 / ((t : ℝ)-2) * deficit t (G i)) + T i := by
        exact add_le_add_left (mul_le_mul_of_nonneg_left (low_le_deficit (by omega : 2 < t) (G i))
          (by norm_num : (0 : ℝ) ≤ 16)) _
      _ = _ := by dsimp only [W, α]; ring
  have hW (r) (hr : α*u < r) : ∀ᶠ i in F, high t (G i) ≤ r :=
    (hWlim.eventually_le_const hr).mono fun i hi ↦ (hWi i).trans hi
  have hbu : b ≤ u + α*u / ((t : ℝ)+2) := by
    apply le_of_tendsto_of_tendsto' hbad (hdef.add (hWlim.div_const _))
    intro i
    exact (bad_le_deficit_add_high t (G i)).trans
      (add_le_add_right (div_le_div_of_nonneg_right (hWi i) (by positivity)) _)
  -- The cross term in the variance loses at most `2*sqrt t*E` relative to `2*t`.
  let D i := meanCorrection (G i) + (2*Real.sqrt t)*E i
  have hD : Tendsto D F (𝓝 0) := by simpa only [mul_zero, add_zero] using hcorr.add (hE.const_mul _)
  have hVE : ∀ᶠ i in F, varDeg t (G i) ≤ Ec (G i) - t + D i := by
    filter_upwards [hnpos] with i hi
    have herr : Real.sqrt t - edgeRatio (G i) ≤ E i := le_max_left _ _
    rw [varDeg_eq hi]; dsimp only [D]
    nlinarith only [mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 2 * Real.sqrt t),
      Real.sq_sqrt (Nat.cast_nonneg t)]
  have hEc (c) (hc : c < (t : ℝ)) : ∀ᶠ i in F, c ≤ Ec (G i) := by
    filter_upwards [hVE, hD.eventually_le_const (by linarith : 0 < (t : ℝ)-c)] with i hi hei
    linarith only [v0 i, hi, hei]
  let V i := surplusOne t (G i) - (1-α)*deficit t (G i) + T i + D i
  have hVlim : Tendsto V F (𝓝 (z - (1-α)*u)) := by
    simpa only [add_zero] using (((hsur.sub (hdef.const_mul (1-α))).add hT).add hD)
  have hVi : ∀ᶠ i in F, varDeg t (G i) ≤ V i := by
    filter_upwards [hnpos, hVE] with i hi hei
    have hwi := hWi i
    dsimp only [V, W] at hwi ⊢
    linarith only [hei, hwi, Ec_add_deficit_le hi t (G i)]
  have hU : (1-α)*u ≤ z := by
    have hle := ge_of_tendsto hVlim (hVi.mono fun i hi ↦ (v0 i).trans hi)
    linarith only [hle]
  have hV (r) (hr : z < r) : ∀ᶠ i in F, varDeg t (G i) ≤ r := by
    have hlim : z - (1-α)*u < r := (sub_le_self _ (mul_nonneg (by linarith) hu0)).trans_lt hr
    filter_upwards [hVi, hVlim.eventually_le_const hlim] with i hi hi'
    exact hi.trans hi'
  have hL (r) (hr : 4*z < r) : ∀ᶠ i in F, largeDeg t (G i) ≤ r := by
    filter_upwards [hV (r/4) (by linarith)] with i hi
    linarith only [largeDeg_le_four_var t (G i), hi]
  have hbu' : b ≤ u + α*u := hbu.trans (add_le_add_right
    (div_le_self (mul_nonneg hα0 hu0) (by linarith : 1 ≤ (t : ℝ)+2)) _)
  obtain ⟨huz,hbz,hbhalf,hbsq⟩ := numeric_bounds hα hu0 hb0 hz0 hU hbu' (by linarith only [hdis])
  refine ⟨hu0, hb0, by linarith only [hdis, hz0], hz0, by linarith only [hdis, hb0], hU, ?_,
    by linarith only [hdis], huz, hbz, hbhalf, hbsq, hV, hL, hW, hcorr, hEc, ?_⟩
  · change b ≤ (1 + α/((t : ℝ)+2))*u
    convert hbu using 1; ring
  · intro ez
    have eu : u = 0 := by linarith only [huz, hu0, ez]
    have eb : b = 0 := by linarith only [hbz, hb0, ez]
    exact tendsto_wd_ne_zero t G (eb ▸ hbad) (ez ▸ hsur) (by simpa only [eu, mul_zero] using hW)

end Cap713.Stats.Moments
