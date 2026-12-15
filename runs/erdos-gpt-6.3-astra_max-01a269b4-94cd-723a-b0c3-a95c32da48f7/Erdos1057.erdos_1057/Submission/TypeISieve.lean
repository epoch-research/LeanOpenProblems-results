import Submission.TypeIPrefix
import Submission.DivisorCut
import Submission.ShiftOrthogonal

/-!
# Type I estimate with a smooth-factor label and a divisor sum

The only input involving individual levels is a bound on the mass lost by
requiring the labels to be coprime to that level. The high-conductor term
uses the two ordinary second moments. No distribution hypothesis on the
labels in residue classes is needed.
-/

namespace Erdos1057
open Finset DirichletCharacter

private lemma main_rounding {H X d D : ℕ} (hd : 0 < d) (hD : d ≤ D) (hX : H ≤ X)
    (m n : ℂ) {ε : ℝ} (hm : ‖m*n-1‖ ≤ ε) :
    ‖((H:ℂ) * d.totient / d) * m * n - d.totient * ((H/d:ℕ):ℂ)‖ ≤ X * ε + D := by
  have hr : ‖((H/d:ℕ):ℂ) - (H:ℂ) / d‖ ≤ 1 := by
    have h := Nat.lt_floor_add_one ((H:ℝ) / d)
    rw [Nat.floor_div_natCast, Nat.floor_natCast] at h
    rw [norm_sub_rev, ← Complex.ofReal_natCast H, ← Complex.ofReal_natCast d,
      ← Complex.ofReal_natCast (H / d), ← Complex.ofReal_div, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr Nat.cast_div_le)]
    linarith
  rw [show ((H:ℂ) * d.totient / d) * m * n - d.totient * ((H/d:ℕ):ℂ) =
    ((H:ℂ) * d.totient / d) * (m*n-1) + d.totient * ((H:ℂ)/d - ((H/d:ℕ):ℂ)) by ring]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · have hh : ‖(H:ℂ) * d.totient / d‖ ≤ (X:ℝ) := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
        div_le_iff₀ (by positivity)]
      exact_mod_cast Nat.mul_le_mul hX (Nat.totient_le d)
    rw [norm_mul]
    exact mul_le_mul hh hm (norm_nonneg _) (by positivity)
  · rw [norm_mul, Complex.norm_natCast, norm_sub_rev]
    exact (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ d.totient) hr).trans
      (Nat.cast_le.mpr ((Nat.totient_le d).trans hD))

private lemma labelNorm_nonneg (A : ℕ) (f : ℕ → ℂ) : 0 ≤ labelNorm A f :=
  sum_nonneg (fun _ _ => norm_nonneg _)

/-- Upper bound for the sum of low-conductor errors at a single level. -/
noncomputable def shortCost (A J X D R : ℕ) (T ε : ℝ) (f u : ℕ → ℂ) : ℝ :=
  (R:ℝ)^2 * (4 * R * T * labelNorm A f * labelNorm J u + (X * ε + D))

theorem low_cut_bound {A B H J d X D R : ℕ} (hd : 0 < d) (hD : d ≤ D) (hX : H ≤ X)
    {T ε : ℝ} (f u : ℕ → ℂ) (hf : ∀ a ∈ Ico 1 (A+1), f a ≠ 0 → X ≤ a*B)
    (hT : (d.divisors.card:ℝ) ≤ T)
    (hm : ‖admissibleMass A d f * admissibleMass J d u - 1‖ ≤ ε) :
    lowCut A B H R d f (divisorLabel J u) ≤ shortCost A J X D R T ε f u := by
  have : NeZero d := ⟨hd.ne'⟩
  have hT0 : 0 ≤ T := (Nat.cast_nonneg _).trans hT
  have he : 0 ≤ ε := (norm_nonneg _).trans hm
  have hf' := labelNorm_nonneg A f
  have hu' := labelNorm_nonneg J u
  unfold lowCut shortCost
  refine (sum_le_card_nsmul _ _ (4 * (R:ℝ) * T * labelNorm A f * labelNorm J u + (X * ε + D))
    ?_).trans ?_
  · intro χ hχ
    have hχR : (χ.conductor : ℝ) ≤ R := Nat.cast_le.mpr (mem_filter.mp hχ).2.le
    have h := twist_divisor A B H J f u (fun a ha h => hX.trans (hf a ha h)) χ
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h.trans ?_) ?_)
    · gcongr
    · split
      · exact main_rounding hd hD hX _ _ hm
      · simpa using (by positivity : (0:ℝ) ≤ X * ε + D)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_charsAt_low (n := d) R)
      (by positivity)

/-- Bound for the sum over the moduli of discrepancy in any prefix. -/
noncomputable def prefixCost (D A B k R : ℕ) (E : ℝ) (f g : ℕ → ℂ) : ℝ :=
  2 * (1 + Real.log D) * (E * (1 + Real.log D) + cutCost D A B k f g / R)

theorem prefix_cost {X D A B k R : ℕ} (hD : 0 < D) (hR : 2 ≤ R)
    (hA : D^4 ≤ A) (hB : D^4 ≤ B) (hk : A ≤ 2^k) (f g : ℕ → ℂ) {E : ℝ} (hE : 0 ≤ E)
    (hl : ∀ H ≤ X, ∀ d, 0 < d → d ≤ D → lowCut A B H R d f g ≤ E) :
    PrefixEstimate D X (shiftWeight A B f g) (prefixCost D A B k R E f g) := by
  intro H hH
  let P d := lowCut A B H R d f g + levelCut A B H R d f g
  have hp (d : ℕ) : 0 ≤ P d := by unfold P lowCut levelCut; positivity
  refine (sum_le_sum (g := fun d : ℕ => P d / d.totient) ?_).trans
    ((totient_sum_bound D P hp).trans ?_)
  · intro d hd
    have : NeZero d := NeZero.of_pos (mem_Ico.mp hd).1
    exact prefix_le_cut A B H R hR f g
  unfold prefixCost
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [P,add_div,sum_add_distrib]
  refine add_le_add ?_ ?_
  · have hsum : (∑ d ∈ Ico 1 (D+1), (d:ℝ)⁻¹) ≤ 1 + Real.log D := by
      have h := harmonic_le_one_add_log D
      rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
      rw [show Ico 1 (D+1) = Icc 1 D by ext; simp only [mem_Ico, mem_Icc]; omega]
      simpa only [Rat.cast_inv, Rat.cast_natCast] using h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hE)
    rw [mul_sum]
    exact sum_le_sum fun d hd => by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right
        (hl H hH d (mem_Ico.mp hd).1 (Nat.lt_succ_iff.mp (mem_Ico.mp hd).2)) (by positivity)
  · have : 0 < R := by omega
    rw [le_div_iff₀' (by positivity)]
    exact high_cut H R hD hA hB hk f g

/-- Data for a shifted predecessor weight with a long free factor.
`T` can be an upper bound for the divisor function up to `D`; the mass
condition involves only divisibility and not arithmetic progressions. -/
structure LabelData (D X : ℕ) where
  A : ℕ
  B : ℕ
  J : ℕ
  k : ℕ
  R : ℕ
  T : ℝ
  ε : ℝ
  f : ℕ → ℂ
  u : ℕ → ℂ
  hD : 0 < D
  hA : D^4 ≤ A
  hB : D^4 ≤ B
  hk : A ≤ 2^k
  hR : 2 ≤ R
  hf : ∀ a ∈ Ico 1 (A+1), f a ≠ 0 → X ≤ a*B
  hT : ∀ d : ℕ, 0 < d → d ≤ D → (d.divisors.card:ℝ) ≤ T
  hmass : ∀ d : ℕ, 0 < d → d ≤ D → ‖admissibleMass A d f * admissibleMass J d u - 1‖ ≤ ε

namespace LabelData
variable {D X : ℕ} (v : LabelData D X)

noncomputable def weight : ℕ → ℂ :=
  shiftWeight v.A v.B v.f (divisorLabel v.J v.u)

noncomputable def loss : ℝ :=
  prefixCost D v.A v.B v.k v.R (shortCost v.A v.J X D v.R v.T v.ε v.f v.u)
    v.f (divisorLabel v.J v.u)

theorem prefix_bound : PrefixEstimate D X v.weight v.loss := by
  have hT : 0 ≤ v.T := (Nat.cast_nonneg _).trans (v.hT D v.hD le_rfl)
  have he : 0 ≤ v.ε := (norm_nonneg _).trans (v.hmass D v.hD le_rfl)
  refine prefix_cost v.hD v.hR v.hA v.hB v.hk _ _ ?_ (fun H hH d hd hd' =>
    low_cut_bound hd hd' hH v.f v.u v.hf (v.hT d hd hd') (v.hmass d hd hd'))
  have hf := labelNorm_nonneg v.A v.f
  have hu := labelNorm_nonneg v.J v.u
  unfold shortCost
  positivity

/-- Both Type I bounds from the explicit label data. -/
theorem typeI {w : ℕ → ℝ} (hw : ∀ n, (w n:ℂ) = v.weight n)
    (a : ArithmeticFunction ℝ) (ha : ∀ i, |a i| ≤ 1 + Real.log i) (hs : ∀ i, D < i → a i = 0) :
    |convError X w a ArithmeticFunction.log| ≤ 10 * (1 + Real.log X)^2 * v.loss ∧
    |convError X w a ArithmeticFunction.zeta| ≤ 10 * (1 + Real.log X)^2 * v.loss := by
  have hp := v.prefix_bound
  have hv := hp 0 (Nat.zero_le _)
  have hE : 0 ≤ v.loss := (sum_nonneg fun _ _ => norm_nonneg _).trans hv
  have h : (fun n => (w n:ℂ)) = v.weight := funext hw
  rw [← h] at hp
  exact typeI_of_prefix hE hp a ha hs

end LabelData

end Erdos1057
