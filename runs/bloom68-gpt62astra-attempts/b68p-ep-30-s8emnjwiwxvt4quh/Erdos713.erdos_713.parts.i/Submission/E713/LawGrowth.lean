import Submission.E713.Peak
import Submission.E713.GadgetBlow

/-! # Consequences of a putative power law for the forbidden gadget

The five-fold geometric peaks force exponent at least `3/2`, and force the
sharp coefficient at the borderline exponent. We also record a comparison
of the extremal numbers on a whole order and a fixed fraction of it.
-/

namespace E713.Law
open SimpleGraph Finset Filter
open scoped Topology

abbrev PowerLaw (α c : ℝ) : Prop := Asymptotics.IsEquivalent atTop
  (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n => c * (n : ℝ) ^ α)

/-- Normalized extremal number, in ordered-edge units. -/
noncomputable def density (n : ℕ) : ℝ := 2 * (extremalNumber n H : ℝ) / (n : ℝ) ^ (3/2 : ℝ)

theorem three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3/2 : ℝ) = x * Real.sqrt x := by
  rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow]

open Classical in
private theorem blow5_edges {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (blow G 5).edgeFinset.card = 25 * G.edgeFinset.card := by
  have dg (p : V × Fin 5) : (blow G 5).degree p = G.degree p.1 * 5 := by
    have eq : (blow G 5).neighborFinset p = G.neighborFinset p.1 ×ˢ univ := by
      ext z
      rw [(blow G 5).mem_neighborFinset, mem_product, G.mem_neighborFinset]
      simp [blow, comap_adj]
    rw [← card_neighborFinset_eq_degree, eq, card_product, card_univ, Fintype.card_fin,
      card_neighborFinset_eq_degree]
  have vol := (blow G 5).sum_degrees_eq_twice_card_edges
  simp_rw [dg] at vol
  rw [Fintype.sum_prod_type_right] at vol
  simp only [← Finset.sum_mul, G.sum_degrees_eq_twice_card_edges, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at vol
  omega

private theorem blow5_rate {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : 0 < Fintype.card V) : rate (blow G 5) = Real.sqrt 5 * rate G := by
  classical
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast h
  rw [rate, rate, blow5_edges, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul]
  push_cast
  rw [Real.sqrt_mul hV.le]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  field_simp
  linear_combination -5 * (G.edgeFinset.card : ℝ) * hs

/-- A cofinal sequence of orders whose normalized extremal numbers dominate
rates tending to `sqrt 5`. -/
private theorem lower_peaks : ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (Real.sqrt 5)) ∧ ∀ i, f i ≤ density (N i) := by
  classical
  obtain ⟨V, inst, G, hc, lin, df, hr⟩ := geom_peak
  let N (i : ℕ) := Fintype.card (V i × Fin 5)
  have top : Tendsto (fun i : ℕ => (4 : ℕ) ^ (i+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 4)).comp (tendsto_add_atTop_nat 1)
  refine ⟨N, tendsto_atTop_mono (fun i => ?_) top, fun i => Real.sqrt 5 * rate (G i), ?_, ?_⟩
  · simp [N, hc]
  · simpa using hr.const_mul (Real.sqrt 5)
  · intro i
    have pos : 0 < Fintype.card (V i) := by rw [hc]; positivity
    change Real.sqrt 5 * rate (G i) ≤ _
    rw [← blow5_rate (G i) pos, density, three_halves (Nat.cast_nonneg _), rate]
    apply div_le_div_of_nonneg_right _ (by positivity)
    gcongr
    exact_mod_cast card_edgeFinset_le_extremalNumber (H_free_blow (lin i) (df i))

private theorem density_equivalent {α c : ℝ} (h : PowerLaw α c) :
    Asymptotics.IsEquivalent atTop density (fun n : ℕ => 2*c*(n:ℝ)^(α-3/2)) := by
  obtain ⟨φ, hφ, he⟩ := h.exists_eq_mul
  refine Asymptotics.isEquivalent_iff_exists_eq_mul.mpr ⟨φ,hφ,?_⟩
  filter_upwards [he, eventually_gt_atTop (0:ℕ)] with n hn hp
  change (extremalNumber n H : ℝ) = φ n * (c * (n:ℝ)^α) at hn
  change 2 * (extremalNumber n H : ℝ) / _ = φ n * (2*c*(n:ℝ)^(α-3/2))
  rw [hn, Real.rpow_sub (by exact_mod_cast hp : (0:ℝ) < n)]
  ring

/-- Sharp lower bound on the exponent and an eventual density bound (including
when the extremal density diverges). -/
theorem density_lower {α c : ℝ} (hc : 0 < c) (h : PowerLaw α c) :
    3/2 ≤ α ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, Real.sqrt 5 - δ ≤ density n := by
  obtain ⟨N, hN, f, hf, hle⟩ := lower_peaks
  have eqv := density_equivalent h
  have natTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : 3/2 ≤ α := by
    by_contra! hlt
    have hzero := (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp natTop
    have hd : Tendsto density atTop (𝓝 0) := eqv.symm.tendsto_nhds (by
      simpa only [Function.comp_apply, neg_sub, mul_zero] using hzero.const_mul (2*c))
    have := le_of_tendsto_of_tendsto' hf (hd.comp hN) hle
    exact (not_le_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5))) this
  refine ⟨ha, fun δ hδ => ?_⟩
  rcases ha.eq_or_lt with heq | hgt
  · have hd : Tendsto density atTop (𝓝 (2*c)) := eqv.symm.tendsto_nhds (by
      simp only [← heq, sub_self, Real.rpow_zero, mul_one]; exact tendsto_const_nhds)
    have low := le_of_tendsto_of_tendsto' hf (hd.comp hN) hle
    exact hd.eventually_const_le (by linarith)
  · have hd : Tendsto density atTop atTop := eqv.symm.tendsto_atTop <|
      ((tendsto_rpow_atTop (sub_pos.mpr hgt)).comp natTop).const_mul_atTop (by positivity)
    exact hd.eventually_ge_atTop _

/-- Fixed-ratio chunk estimate. For a suitably large `B = 4^l`, the total
budget of `B` graphs on `2m` vertices is negligible compared with the
extremal number on `B*m` vertices. -/
theorem choose_blocks {α c η : ℝ} (ha : 1 < α) (hc : 0 < c) (h : PowerLaw α c)
    (hη : 0 < η) : ∃ l : ℕ, 2 ≤ 4^l ∧ ∀ᶠ m : ℕ in atTop,
      (4^l : ℕ) * (extremalNumber (2*m) H : ℝ) ≤ η * extremalNumber (4^l*m) H := by
  have tp : Tendsto (fun l : ℕ => (4:ℝ)^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have small : Tendsto (fun l : ℕ => (4 * (2:ℝ)^α) * ((4:ℝ)^l)^(1-α)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, neg_sub, mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp tp).const_mul (4 * (2:ℝ)^α)
  obtain ⟨l, hl, hl'⟩ := ((small.eventually_le_const hη).and (tp.eventually_ge_atTop 2)).exists
  let B : ℕ := 4^l
  have hB : 2 ≤ B := by exact_mod_cast hl'
  have hBr : 0 < (B:ℝ) := by exact_mod_cast (by omega : 0 < B)
  have coef : 4 * (2:ℝ)^α * (B:ℝ) ≤ η * (B:ℝ)^α := by
    change 4 * (2:ℝ)^α * ((4:ℝ)^l)^(1-α) ≤ η at hl
    have eb : (B:ℝ) = (4:ℝ)^l := by simp [B]
    rw [← eb, Real.rpow_sub hBr, Real.rpow_one, ← mul_div_assoc] at hl
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hBr _)).mp hl
  obtain ⟨φ, hφ, he⟩ := h.exists_eq_mul
  have bounds : ∀ᶠ n : ℕ in atTop, (c/2)*(n:ℝ)^α ≤ extremalNumber n H ∧
      (extremalNumber n H : ℝ) ≤ (2*c)*(n:ℝ)^α := by
    filter_upwards [he, hφ.eventually_const_le (by norm_num : (1/2:ℝ)<1),
      hφ.eventually_le_const (by norm_num : (1:ℝ)<2)] with n hn h1 h2
    change (extremalNumber n H : ℝ) = φ n * (c*(n:ℝ)^α) at hn
    rw [hn]
    have nn : 0 ≤ c * (n:ℝ)^α := by positivity
    constructor
    · linarith only [mul_le_mul_of_nonneg_right h1 nn]
    · linarith only [mul_le_mul_of_nonneg_right h2 nn]
  have tend (b : ℕ) (hb : 1 ≤ b) : Tendsto (fun m : ℕ => b*m) atTop atTop :=
    tendsto_atTop_mono (fun m => by simpa using Nat.mul_le_mul_right m hb) tendsto_id
  refine ⟨l,hB,?_⟩
  filter_upwards [(tend 2 (by decide)).eventually bounds, (tend B (by omega)).eventually bounds] with m hm hm'
  change (B:ℝ) * (extremalNumber (2*m) H : ℝ) ≤ η * (extremalNumber (B*m) H : ℝ)
  refine (mul_le_mul_of_nonneg_left hm.2 hBr.le).trans <| le_trans ?_
    (mul_le_mul_of_nonneg_left hm'.1 hη.le)
  push_cast
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (Nat.cast_nonneg _),
    Real.mul_rpow hBr.le (Nat.cast_nonneg _)]
  have nn : 0 ≤ c / 2 * (m:ℝ)^α := by positivity
  linarith only [mul_le_mul_of_nonneg_right coef nn]

end E713.Law
