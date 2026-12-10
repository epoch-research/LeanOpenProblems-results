import Submission.HNWork.PathLattice

/-! # A closed difference test for two small path laws

Integer physical translations pack `5^n` disjoint copies of any radius-`1/16`
tube. Two radius-`1/32` marginal covers use at most `4^n` difference tubes.
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped ENNReal

namespace HNWork.GD
open HNWork.Dual HNWork.GaussianTower PathCover

local notation "E" => GaussianInt.toComplex

/-- A physical character vanishes on the undivided Gaussian lattice exactly when
its parameter is Gaussian integral. The two evaluations detect `re` and `-im`. -/
private theorem kills_physical_iff (c : ℂ) :
    Kills 0 (physical c) ↔ ∃ a : GaussianInt, E a = c := by
  constructor
  · intro h
    have e : ((↑c.re : T), (↑(-c.im) : T)) = 0 := by
      simpa [chart, unitI] using h.chart_zero
    obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (congrArg Prod.fst e)
    obtain ⟨b, hb⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (congrArg Prod.snd e)
    simp only [zsmul_eq_mul, mul_one] at ha hb
    refine ⟨⟨a, -b⟩, Complex.ext ?_ ?_⟩
    · simpa using ha
    · simpa using congrArg Neg.neg hb
  · rintro ⟨a, rfl⟩ b
    change (↑((E a * (E b * (E den ^ 0)⁻¹)).re) : T) = 0
    rw [pow_zero, inv_one, mul_one, ← map_mul]
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨(a*b).re, by
      simpa only [zsmul_eq_mul, mul_one] using GaussianInt.intCast_re (a*b)⟩

/-- A small integer displacement in every chart through time `n` must be a
multiple of `5^n`. Agreement propagates because each new branch is fifth torsion. -/
private theorem dvd_of_small_charts (n : ℕ) (z : ℤ)
    (h : ∀ j ≤ n, ‖chart j (physical (z : ℂ))‖ < 1/5) : (5 : ℤ)^n ∣ z := by
  have track (j : ℕ) (hj : j ≤ n) : Kills 0 (shift j (physical (z : ℂ))) := by
    induction j with
    | zero => rw [shift_zero]; exact (kills_physical_iff _).mpr ⟨z, map_intCast E z⟩
    | succ j ih =>
      rw [shift_add, shift_one]
      apply (ih (by omega)).step
      rw [chart_shift]; exact h _ hj
  have ht := track n le_rfl
  rw [shift_physical] at ht
  obtain ⟨a, ha⟩ := (kills_physical_iff _).mp ht
  apply (kappa_dvd_intCast n z).mp
  apply (coprime_kappa_pi.pow (m := n) (n := n)).dvd_of_dvd_mul_right
  refine ⟨a, GaussianInt.toComplex_injective ?_⟩
  simp only [map_mul, map_intCast, map_pow]
  rw [ha, v, div_pow, mul_comm (κ^n), mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ kappa_ne_zero)]

private theorem physical_separated {n : ℕ} {k l : Fin (5^n)} (hne : k ≠ l) :
    ∃ j ≤ n, 1/5 ≤ dist (chart j (physical (k.val : ℂ))) (chart j (physical (l.val : ℂ))) := by
  by_contra! h
  have hd : (5 : ℤ)^n ∣ (k.val : ℤ) - l.val := by
    apply dvd_of_small_charts
    intro j hj
    simpa only [Int.cast_sub, Int.cast_natCast, physical_sub, chart_sub, ← dist_eq_norm] using h j hj
  have hm : Nat.ModEq (5^n) l.val k.val := Nat.modEq_iff_dvd.mpr (by simpa using hd)
  exact hne (Fin.ext (hm.eq_of_lt_of_lt l.isLt k.isLt).symm)

private theorem chart_add' (j : ℕ) (x y : Y) : chart j (x+y) = chart j x + chart j y := rfl

/-- Every path tube of radius at most `1/16` has normalized Haar mass at most
`(1/5)^n`, with no restriction on its center path. -/
theorem haar_tube_le (n : ℕ) {r : ℝ} (hr : r ≤ 1/16) (p : ℕ → T × T) :
    haar B (tube n r p) ≤ (1/5 : ℝ≥0∞)^n := by
  classical
  let c (k : Fin (5^n)) := physical (k.val : ℂ)
  let U (k : Fin (5^n)) := (c k + ·) ⁻¹' tube n r p
  have hm (k) : MeasurableSet (U k) :=
    (isClosed_tube n r p).measurableSet.preimage (measurable_const.add measurable_id)
  have hd : Pairwise (Disjoint on U) := by
    intro k l hne
    obtain ⟨j, hj, hs⟩ := physical_separated hne
    refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
    have h₁ := (show c k + x ∈ tube n r p from hx) j hj
    have h₂ := (show c l + x ∈ tube n r p from hy) j hj
    have ht := dist_triangle_right (chart j (c k + x)) (chart j (c l + x)) (p j)
    have e : dist (chart j (c k + x)) (chart j (c l + x)) = dist (chart j (c k)) (chart j (c l)) := by
      rw [chart_add', chart_add', dist_add_right]
    rw [e] at ht
    change 1/5 ≤ dist (chart j (c k)) (chart j (c l)) at hs
    exact hs.not_gt (ht.trans_lt ((add_le_add h₁ h₂).trans_lt (by linarith only [hr])))
  have mass (k) : haar B (U k) = haar B (tube n r p) := measure_preimage_add _ (c k) _
  have bound : (5 : ℝ≥0∞)^n * haar B (tube n r p) ≤ 1 := calc
    _ = ∑ k : Fin (5^n), haar B (U k) := by simp [mass, nsmul_eq_mul]
    _ = haar B (⋃ k, U k) := by rw [measure_iUnion hd hm, tsum_fintype]
    _ ≤ 1 := prob_le_one
  simpa only [one_div, ENNReal.inv_pow, mul_one] using
    (ENNReal.mul_le_iff_le_inv (by positivity : (5 : ℝ≥0∞)^n ≠ 0) (by finiteness)).mp bound

/-- Two small path laws admit large marginal sets whose entire difference set
lies in one closed set of arbitrarily small normalized Haar mass. -/
theorem exists_joinTest (μ ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Small μ) (hν : Small ν) {ε δ : ℝ≥0∞} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ A D C : Set Y, MeasurableSet A ∧ MeasurableSet D ∧ IsClosed C ∧
      μ Aᶜ < ε ∧ ν Dᶜ < ε ∧ HNWork.Dual.haar HNWork.GaussianTower.B C < δ ∧
      ∀ x ∈ A, ∀ y ∈ D, x-y ∈ C := by
  classical
  have decay : ∀ᶠ n : ℕ in atTop, (4/5 : ℝ≥0∞)^n < δ :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 4/5) (by
      rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]; norm_num)).eventually_lt_const hδ
  obtain ⟨n, ⟨S, hS, hA⟩, ⟨R, hR, hD⟩, hn⟩ :=
    ((hμ (1/32) (by norm_num) ε hε).and ((hν (1/32) (by norm_num) ε hε).and decay)).exists
  let Q := S ×ˢ R
  let U (q : (ℕ → T × T) × (ℕ → T × T)) := tube n (1/16) (q.1 - q.2)
  have hQ : Q.card ≤ 4^n := calc
    _ = S.card * R.card := Finset.card_product S R
    _ ≤ 2^n * 2^n := Nat.mul_le_mul hS hR
    _ = 4^n := (mul_pow 2 2 n).symm
  refine ⟨⋃ s ∈ S, tube n (1/32) s, ⋃ t ∈ R, tube n (1/32) t, ⋃ q ∈ Q, U q,
    ?_, ?_, ?_, hA, hD, ?_, ?_⟩
  · exact (isClosed_biUnion_finset fun s _ ↦ isClosed_tube n _ s).measurableSet
  · exact (isClosed_biUnion_finset fun t _ ↦ isClosed_tube n _ t).measurableSet
  · exact isClosed_biUnion_finset fun q _ ↦ isClosed_tube n _ (q.1 - q.2)
  · calc
      _ ≤ ∑ q ∈ Q, haar B (U q) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ Q, (1/5 : ℝ≥0∞)^n := Finset.sum_le_sum fun q _ ↦ haar_tube_le n le_rfl (q.1 - q.2)
      _ = (Q.card : ℝ≥0∞) * (1/5 : ℝ≥0∞)^n := by simp [nsmul_eq_mul]
      _ ≤ (4 : ℝ≥0∞)^n * (1/5 : ℝ≥0∞)^n := mul_le_mul_left (by exact_mod_cast hQ) _
      _ = (4/5 : ℝ≥0∞)^n := by rw [← mul_pow]; simp [div_eq_mul_inv]
      _ < δ := hn
  · intro x hx y hy
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp hy
    refine mem_iUnion₂.mpr ⟨(s,t), Finset.mem_product.mpr ⟨hs,ht⟩, ?_⟩
    intro j hj
    change dist (chart j (x-y)) (s j - t j) ≤ 1/16
    rw [chart_sub]
    exact (dist_sub_sub_le_of_le (hxs j hj) (hyt j hj)).trans (by norm_num)

end HNWork.GD
