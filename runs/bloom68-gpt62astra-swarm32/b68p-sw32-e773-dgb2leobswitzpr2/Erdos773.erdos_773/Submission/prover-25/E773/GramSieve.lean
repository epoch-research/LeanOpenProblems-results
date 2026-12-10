import FormalConjecturesUtil

/-!
# A finite Gram-matrix Bessel bound

`E773.gramSieve` bounds the analysis energy of a finite complex kernel whose columns
have bounded diagonal energies and small off-diagonal correlations. All hypotheses
are local to the two finsets; neither index type needs to be finite.
-/

open scoped BigOperators ComplexConjugate

namespace E773

variable {ι κ : Type*}

private theorem gram_energy (s : Finset ι) (z : ι → ℂ) :
    (∑ i ∈ s, ‖z i‖ ^ 2) = ‖∑ i ∈ s, conj (z i) * z i‖ := calc
  _ = ‖((∑ i ∈ s, ‖z i‖ ^ 2 : ℝ) : ℂ)‖ :=
    (Complex.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg ‖z i‖)).symm
  _ = _ := by simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.conj_mul']

private theorem gram_pairing (B : Finset ι) (S : Finset κ) (K : ι → κ → ℂ)
    (f : ι → ℂ) (c : κ → ℂ) :
    (∑ n ∈ B, f n * ∑ u ∈ S, c u * K n u) = ∑ u ∈ S, c u * ∑ n ∈ B, f n * K n u := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun n _ => mul_left_comm _ _ _

private theorem gram_cs (B : Finset ι) (f t : ι → ℂ) :
    ‖∑ n ∈ B, f n * t n‖ ^ 2 ≤ (∑ n ∈ B, ‖f n‖ ^ 2) * ∑ n ∈ B, ‖t n‖ ^ 2 := by
  have h : ‖∑ n ∈ B, f n * t n‖ ≤ ∑ n ∈ B, ‖f n‖ * ‖t n‖ := by
    simpa only [norm_mul] using norm_sum_le B (fun n => f n * t n)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq B (fun n => ‖f n‖) (fun n => ‖t n‖))

/-- Bound the energy of a synthesis sum by expanding its Gram quadratic form. -/
private theorem gram_synthesis (B : Finset ι) (S : Finset κ) (K : ι → κ → ℂ) {D : ℝ}
    (hD : 0 ≤ D) (hK : ∀ n ∈ B, ∀ u ∈ S, ‖K n u‖ ≤ 1)
    (hGram : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ‖∑ n ∈ B, conj (K n u) * K n v‖ ≤ D)
    (c : κ → ℂ) :
    (∑ n ∈ B, ‖∑ u ∈ S, c u * K n u‖ ^ 2) ≤
      ((B.card : ℝ) + (S.card : ℝ) * D) * ∑ u ∈ S, ‖c u‖ ^ 2 := by
  classical
  let T (n : ι) := ∑ u ∈ S, c u * K n u
  let G (u v : κ) := ∑ n ∈ B, conj (K n u) * K n v
  let a (u : κ) := ‖c u‖
  have hexpand : (∑ n ∈ B, conj (T n) * T n) =
      ∑ u ∈ S, ∑ v ∈ S, (conj (c u) * c v) * G u v := by
    simp only [T, G, map_sum, map_mul, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun n _ => mul_mul_mul_comm _ _ _ _
  have hdiag (u : κ) (hu : u ∈ S) : ‖G u u‖ ≤ (B.card : ℝ) := calc
    _ ≤ ∑ n ∈ B, ‖conj (K n u) * K n u‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ B, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, Complex.norm_conj]
      simpa only [one_mul] using
        mul_le_mul (hK n hn u hu) (hK n hn u hu) (norm_nonneg _) zero_le_one
    _ = _ := by simp
  have hentry (u : κ) (hu : u ∈ S) (v : κ) (hv : v ∈ S) :
      ‖G u v‖ ≤ (if v = u then (B.card : ℝ) else 0) + D := by
    split_ifs with hvu
    · subst v
      exact (hdiag u hu).trans (le_add_of_nonneg_right hD)
    · simpa only [zero_add, G] using hGram u hu v hv (Ne.symm hvu)
  have hrow (u : κ) (hu : u ∈ S) :
      (∑ v ∈ S, a u * a v * ((if v = u then (B.card : ℝ) else 0) + D)) =
        a u ^ 2 * B.card + a u * (∑ v ∈ S, a v) * D := by
    simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos hu, ← Finset.sum_mul, ← Finset.mul_sum, sq]
  calc
    _ = ‖∑ n ∈ B, conj (T n) * T n‖ := gram_energy B T
    _ = ‖∑ u ∈ S, ∑ v ∈ S, (conj (c u) * c v) * G u v‖ := congrArg (‖·‖) hexpand
    _ ≤ ∑ u ∈ S, ∑ v ∈ S, ‖(conj (c u) * c v) * G u v‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => norm_sum_le S _)
    _ = ∑ u ∈ S, ∑ v ∈ S, a u * a v * ‖G u v‖ := by
      simp only [a, norm_mul, Complex.norm_conj]
    _ ≤ ∑ u ∈ S, ∑ v ∈ S, a u * a v * ((if v = u then (B.card : ℝ) else 0) + D) :=
      Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv =>
        mul_le_mul_of_nonneg_left (hentry u hu v hv) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ∑ u ∈ S, (a u ^ 2 * B.card + a u * (∑ v ∈ S, a v) * D) := Finset.sum_congr rfl hrow
    _ = (∑ u ∈ S, a u ^ 2) * B.card + (∑ u ∈ S, a u) ^ 2 * D := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, sq]
    _ ≤ (∑ u ∈ S, a u ^ 2) * B.card + ((S.card : ℝ) * ∑ u ∈ S, a u ^ 2) * D :=
      add_le_add_right (mul_le_mul_of_nonneg_right sq_sum_le_card_mul_sum_sq hD) _
    _ = _ := by dsimp only [a]; ring

/-- Finite Bessel bound with a uniform off-diagonal Gram bound `D`. The analysis sum is
bilinear (`f n * K n u`); complex conjugation occurs only in the Gram hypothesis. -/
theorem gramSieve (B : Finset ι) (S : Finset κ) (K : ι → κ → ℂ) {D : ℝ}
    (hD : 0 ≤ D) (hK : ∀ n ∈ B, ∀ u ∈ S, ‖K n u‖ ≤ 1)
    (hGram : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ‖∑ n ∈ B, conj (K n u) * K n v‖ ≤ D)
    (f : ι → ℂ) :
    (∑ u ∈ S, ‖∑ n ∈ B, f n * K n u‖ ^ 2) ≤
      ((B.card : ℝ) + (S.card : ℝ) * D) * ∑ n ∈ B, ‖f n‖ ^ 2 := by
  let a (u : κ) := ∑ n ∈ B, f n * K n u
  let t (n : ι) := ∑ u ∈ S, conj (a u) * K n u
  let E := ∑ u ∈ S, ‖a u‖ ^ 2
  let F := ∑ n ∈ B, ‖f n‖ ^ 2
  let C := (B.card : ℝ) + (S.card : ℝ) * D
  change E ≤ C * F
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hE.eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hD)) hF
  have hpair : E = ‖∑ n ∈ B, f n * t n‖ := (gram_energy S a).trans <|
    congrArg (‖·‖) (gram_pairing B S K f (fun u => conj (a u))).symm
  have hs : (∑ n ∈ B, ‖t n‖ ^ 2) ≤ C * E := by
    simpa only [t, C, E, Complex.norm_conj] using
      gram_synthesis B S K hD hK hGram (fun u => conj (a u))
  apply le_of_mul_le_mul_right _ hpos
  calc
    E * E = ‖∑ n ∈ B, f n * t n‖ ^ 2 := by rw [← sq, hpair]
    _ ≤ F * ∑ n ∈ B, ‖t n‖ ^ 2 := gram_cs B f t
    _ ≤ F * (C * E) := mul_le_mul_of_nonneg_left hs hF
    _ = C * F * E := by ring

end E773
