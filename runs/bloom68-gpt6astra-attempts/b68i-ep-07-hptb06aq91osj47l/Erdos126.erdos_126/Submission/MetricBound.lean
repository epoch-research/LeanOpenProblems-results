import Submission.Basic

/-! A metric cardinality bound from the second-moment estimate. -/

open scoped BigOperators

namespace Erdos126Proof.Configuration

variable {I P : Type*} [Fintype I] [Fintype P]

/-- A single negative valuation contributes at most the whole distance. -/
lemma negative_part_le_distance (C : Erdos126Proof.Configuration I P)
    (p : P) (i j : I) : max (-C.valuation p i j) 0 ≤ C.distance i j := by
  classical
  rw [C.distance_eq_sum]
  exact Finset.single_le_sum (fun q _ => le_max_right (-C.valuation q i j) 0)
    (Finset.mem_univ p)

/-- On an off-diagonal pair, even a positive valuation is strictly smaller than
its total negative mass. -/
lemma valuation_lt_distance (C : Erdos126Proof.Configuration I P)
    (p : P) (i j : I) (hij : i ≠ j) : C.valuation p i j < C.distance i j := by
  classical
  have hpart : ∀ a : ℝ, a + max (-a) 0 = max a 0 := by
    intro a
    by_cases ha : 0 ≤ a
    · rw [max_eq_right (neg_nonpos.mpr ha), max_eq_left ha, add_zero]
    · rw [max_eq_left (by linarith : 0 ≤ -a), max_eq_right (le_of_not_ge ha)]
      ring
  have hsum : (∑ q, C.valuation q i j) + C.distance i j =
      ∑ q, max (C.valuation q i j) 0 := by
    rw [C.distance_eq_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun q _ => hpart _)
  have hp : C.valuation p i j ≤ ∑ q, max (C.valuation q i j) 0 :=
    (le_max_left (C.valuation p i j) 0).trans
      (Finset.single_le_sum (fun q _ => le_max_right (C.valuation q i j) 0)
        (Finset.mem_univ p))
  have hneg := C.valuation_sum_neg i j hij
  linarith

/-- A fixed valuation has at most one large negative value on a small cluster. -/
lemma large_negative_unique (C : Erdos126Proof.Configuration I P)
    (B : Finset I) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hdiam : ∀ y ∈ B, ∀ z ∈ B, C.distance y z ≤ Δ)
    (x : I) (p : P) (y : I) (hy : y ∈ B) (z : I) (hz : z ∈ B)
    (hpy : Δ < max (-C.valuation p x y) 0)
    (hpz : Δ < max (-C.valuation p x z) 0) : y = z := by
  have hxy : x ≠ y := by
    rintro rfl
    have h := C.negative_part_le_distance p x x
    rw [C.distance_self] at h
    linarith
  have hxz : x ≠ z := by
    rintro rfl
    have h := C.negative_part_le_distance p x x
    rw [C.distance_self] at h
    linarith
  have hpy' : Δ < -C.valuation p x y :=
    (lt_max_iff.mp hpy).resolve_right (not_lt.mpr hΔ)
  have hpz' : Δ < -C.valuation p x z :=
    (lt_max_iff.mp hpz).resolve_right (not_lt.mpr hΔ)
  by_contra hyz
  have ht := C.local_trans p x y z hxy hxz hyz (by linarith) (by linarith)
  have hv := C.valuation_lt_distance p y z hyz
  have hd := hdiam y hy z hz
  have hm : Δ < min (-C.valuation p x y) (-C.valuation p x z) :=
    lt_min hpy' hpz'
  linarith

/-- More than `card P` points in a cluster cover every point within `card P * Δ`. -/
lemma exists_close_of_large_cluster (C : Erdos126Proof.Configuration I P)
    (B : Finset I) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hB : Fintype.card P < B.card)
    (hdiam : ∀ y ∈ B, ∀ z ∈ B, C.distance y z ≤ Δ) (x : I) :
    ∃ b ∈ B, C.distance x b ≤ (Fintype.card P : ℝ) * Δ := by
  classical
  have hex : ∃ b ∈ B, ∀ p, max (-C.valuation p x b) 0 ≤ Δ := by
    by_contra! h
    let f : B → P := fun b => Classical.choose (h b b.property)
    have hf : ∀ b : B, Δ < max (-C.valuation (f b) x b) 0 :=
      fun b => Classical.choose_spec (h b b.property)
    have hinj : Function.Injective f := by
      intro y z hyz
      apply Subtype.ext
      apply C.large_negative_unique B Δ hΔ hdiam x (f y) y y.property z z.property
      · exact hf y
      · rw [hyz]
        exact hf z
    have hc : B.card ≤ Fintype.card P := by
      simpa using Fintype.card_le_of_injective f hinj
    exact (not_le_of_gt hB) hc
  obtain ⟨b, hb, hbound⟩ := hex
  refine ⟨b, hb, ?_⟩
  rw [C.distance_eq_sum]
  calc
    (∑ p, max (-C.valuation p x b) 0) ≤ ∑ _p : P, Δ :=
      Finset.sum_le_sum (fun p _ => hbound p)
    _ = (Fintype.card P : ℝ) * Δ := by simp

/-- A cluster with more points than valuations controls the entire diameter. -/
lemma distance_le_of_large_cluster (C : Erdos126Proof.Configuration I P)
    (B : Finset I) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hB : Fintype.card P < B.card)
    (hdiam : ∀ y ∈ B, ∀ z ∈ B, C.distance y z ≤ Δ) (x y : I) :
    C.distance x y ≤ (2 * (Fintype.card P : ℝ) + 1) * Δ + 2 * C.gap := by
  obtain ⟨b, hb, hxb⟩ := C.exists_close_of_large_cluster B Δ hΔ hB hdiam x
  obtain ⟨d, hd, hyd⟩ := C.exists_close_of_large_cluster B Δ hΔ hB hdiam y
  have hdy : C.distance d y ≤ (Fintype.card P : ℝ) * Δ := by
    rw [C.distance_comm]
    exact hyd
  have ht₁ := C.triangle x b y
  have ht₂ := C.triangle b d y
  have hbd := hdiam b hb d hd
  nlinarith

/-- If fewer than or equal to `s` entries in each row are below `R`, the
remaining entries give a lower bound for the second moment. -/
lemma moment_lower_of_few_small (C : Erdos126Proof.Configuration I P)
    (R : ℝ) (hR : 0 ≤ R) (s : ℕ)
    (hsmall : ∀ i, (Finset.univ.filter (fun j => C.distance i j < R)).card ≤ s) :
    (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - s) * R ^ 2 ≤ C.moment := by
  classical
  have hrow : ∀ i, ((Fintype.card I : ℝ) - s) * R ^ 2 ≤
      ∑ j, C.distance i j ^ 2 := by
    intro i
    let A := Finset.univ.filter (fun j => C.distance i j < R)
    let B := Finset.univ.filter (fun j => ¬ C.distance i j < R)
    have hcount : A.card + B.card = Fintype.card I := by
      exact Finset.card_filter_add_card_filter_not (fun j => C.distance i j < R)
    have hcount' : (A.card : ℝ) + (B.card : ℝ) = Fintype.card I := by
      exact_mod_cast hcount
    have hsmall' : (A.card : ℝ) ≤ s := by exact_mod_cast hsmall i
    have hc : (Fintype.card I : ℝ) - s ≤ (B.card : ℝ) := by linarith
    calc
      ((Fintype.card I : ℝ) - s) * R ^ 2 ≤ (B.card : ℝ) * R ^ 2 :=
        mul_le_mul_of_nonneg_right hc (sq_nonneg R)
      _ = ∑ _j ∈ B, R ^ 2 := by simp
      _ ≤ ∑ j ∈ B, C.distance i j ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hd : R ≤ C.distance i j := le_of_not_gt (Finset.mem_filter.mp hj).2
        gcongr
      _ ≤ ∑ j, C.distance i j ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
          (fun j _ _ => sq_nonneg _)
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => hrow i)
  simpa [moment, mul_assoc] using h

/-- The gap alone bounds the second moment below. -/
lemma moment_lower_gap (C : Erdos126Proof.Configuration I P) :
    (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) * C.gap ^ 2 ≤ C.moment := by
  classical
  have hsmall : ∀ i, (Finset.univ.filter (fun j => C.distance i j < C.gap)).card ≤ 1 := by
    intro i
    have hsub : Finset.univ.filter (fun j => C.distance i j < C.gap) ⊆ {i} := by
      intro j hj
      simp only [Finset.mem_singleton]
      by_contra hji
      have hg := C.gap_le_distance i j (Ne.symm hji)
      exact (not_lt.mpr hg) (Finset.mem_filter.mp hj).2
    simpa using Finset.card_le_card hsub
  simpa only [Nat.cast_one] using
    C.moment_lower_of_few_small C.gap C.gap_pos.le 1 hsmall

/-- When the diameter is large compared with the gap, small balls contain
at most one point per valuation. -/
lemma card_small_ball_le (C : Erdos126Proof.Configuration I P)
    (hr : 1 ≤ Fintype.card P) (a b : I) (R : ℝ) (hgap : C.gap < R)
    (hfar : 4 * (2 * (Fintype.card P : ℝ) + 1) * R ≤ C.distance a b) (x : I) :
    (Finset.univ.filter (fun j => C.distance x j < R)).card ≤ Fintype.card P := by
  classical
  have hR : 0 < R := C.gap_pos.trans hgap
  have hr' : (1 : ℝ) ≤ Fintype.card P := by exact_mod_cast hr
  by_contra! hcard
  let B := Finset.univ.filter (fun j => C.distance x j < R)
  have hdiam : ∀ y ∈ B, ∀ z ∈ B, C.distance y z ≤ 3 * R := by
    intro y hy z hz
    have hy' : C.distance x y < R := (Finset.mem_filter.mp hy).2
    have hz' : C.distance x z < R := (Finset.mem_filter.mp hz).2
    have ht := C.triangle y x z
    rw [C.distance_comm y x] at ht
    linarith
  have hd := C.distance_le_of_large_cluster B (3 * R) (by positivity) hcard hdiam a b
  have hp : 0 ≤ ((Fintype.card P : ℝ) - 1) * R :=
    mul_nonneg (sub_nonneg.mpr hr') hR.le
  nlinarith

/-- The numerical factor occurring in both diameter cases. -/
private lemma metric_factor_le (r : ℝ) (hr : 1 ≤ r) :
    16 * r ^ 2 * (r + 1) * (2 * r + 1) ^ 2 ≤ 288 * r ^ 5 := by
  calc
    16 * r ^ 2 * (r + 1) * (2 * r + 1) ^ 2 ≤
        16 * r ^ 2 * (2 * r) * (3 * r) ^ 2 := by
      gcongr <;> linarith
    _ = 288 * r ^ 5 := by ring

/-- For at least two points, the moment estimate gives the slightly stronger
bound without the final `+ 1`. -/
theorem card_bound_of_one_lt_card (C : Erdos126Proof.Configuration I P)
    (hMoment : ∀ D : ℝ, 0 ≤ D → (∀ i j, C.distance i j ≤ D) →
      C.moment ≤ (Fintype.card I : ℝ) * (Fintype.card P : ℝ) ^ 2 *
        ((Fintype.card P : ℝ) + 1) * D ^ 2)
    (hn : 1 < Fintype.card I) :
    Fintype.card I ≤ 289 * (Fintype.card P) ^ 5 := by
  classical
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hn
  have hr : 1 ≤ Fintype.card P := by
    by_contra h
    have hz : Fintype.card P = 0 := by omega
    let : IsEmpty P := Fintype.card_eq_zero_iff.mp hz
    have hneg := C.valuation_sum_neg i j hij
    simp at hneg
  let n : ℝ := Fintype.card I
  let r : ℝ := Fintype.card P
  have hn0 : 0 < n := by
    dsimp [n]
    exact_mod_cast (show 0 < Fintype.card I by omega)
  have hr1 : 1 ≤ r := by
    dsimp [r]
    exact_mod_cast hr
  have hfactor := metric_factor_le r hr1
  have hrpow : r ≤ r ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hr1 (show 1 ≤ 5 by norm_num)
  have hpow : 1 ≤ r ^ 5 := one_le_pow₀ hr1
  let : Nonempty I := ⟨i⟩
  obtain ⟨ab, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (I × I))
    (fun z => C.distance z.1 z.2) Finset.univ_nonempty
  let D := C.distance ab.1 ab.2
  have hD : ∀ x y, C.distance x y ≤ D :=
    fun x y => hmax (x, y) (Finset.mem_univ _)
  have hD0 : 0 < D :=
    C.gap_pos.trans_le ((C.gap_le_distance i j hij).trans (hD i j))
  have hQ : C.moment ≤ n * r ^ 2 * (r + 1) * D ^ 2 := hMoment D hD0.le hD
  suffices hcard : n ≤ 289 * r ^ 5 by
    dsimp [n, r] at hcard
    exact_mod_cast hcard
  by_cases hsmall : D ≤ 4 * (2 * r + 1) * C.gap
  · have hupper : C.moment ≤
        n * (16 * r ^ 2 * (r + 1) * (2 * r + 1) ^ 2) * C.gap ^ 2 := by
      calc
        C.moment ≤ n * r ^ 2 * (r + 1) * D ^ 2 := hQ
        _ ≤ n * r ^ 2 * (r + 1) * (4 * (2 * r + 1) * C.gap) ^ 2 := by
          gcongr
        _ = _ := by ring
    have hlower : n * (n - 1) * C.gap ^ 2 ≤ C.moment := C.moment_lower_gap
    have hcancel : n - 1 ≤ 16 * r ^ 2 * (r + 1) * (2 * r + 1) ^ 2 := by
      apply (mul_le_mul_iff_of_pos_left hn0).mp
      apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos C.gap_pos)).mp
      exact hlower.trans hupper
    linarith
  · let R := D / (4 * (2 * r + 1))
    have hden : 0 < 4 * (2 * r + 1) := by positivity
    have hgap : C.gap < R := by
      apply (lt_div_iff₀ hden).mpr
      nlinarith [lt_of_not_ge hsmall]
    have hR : 0 < R := C.gap_pos.trans hgap
    have hDR : 4 * (2 * r + 1) * R = D := mul_div_cancel₀ D hden.ne'
    have hballs : ∀ x, (Finset.univ.filter (fun y => C.distance x y < R)).card ≤
        Fintype.card P := by
      intro x
      exact C.card_small_ball_le hr ab.1 ab.2 R hgap hDR.le x
    have hlower : n * (n - r) * R ^ 2 ≤ C.moment :=
      C.moment_lower_of_few_small R hR.le (Fintype.card P) hballs
    have hupper : C.moment ≤
        n * (16 * r ^ 2 * (r + 1) * (2 * r + 1) ^ 2) * R ^ 2 := by
      calc
        C.moment ≤ n * r ^ 2 * (r + 1) * D ^ 2 := hQ
        _ = _ := by rw [← hDR]; ring
    have hcancel : n - r ≤ 16 * r ^ 2 * (r + 1) * (2 * r + 1) ^ 2 := by
      apply (mul_le_mul_iff_of_pos_left hn0).mp
      apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hR)).mp
      exact hlower.trans hupper
    linarith

/-- The second-moment hypothesis bounds the number of points polynomially in
the number of valuations, including empty and singleton configurations. -/
theorem card_bound (C : Erdos126Proof.Configuration I P)
    (hMoment : ∀ D : ℝ, 0 ≤ D → (∀ i j, C.distance i j ≤ D) →
      C.moment ≤ (Fintype.card I : ℝ) * (Fintype.card P : ℝ) ^ 2 *
        ((Fintype.card P : ℝ) + 1) * D ^ 2) :
    Fintype.card I ≤ 289 * (Fintype.card P) ^ 5 + 1 := by
  by_cases hn : Fintype.card I ≤ 1
  · omega
  · have h := C.card_bound_of_one_lt_card hMoment (lt_of_not_ge hn)
    omega

end Erdos126Proof.Configuration
