import Submission.Book713.Defect
import Submission.Book713.Cluster

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Asymptotic consequences of finite book control

The cutoff `J` depends only on the requested error, not on the graph or its
order.  We use the same error estimate at the actual average degree for
coverage and at the target degree `5q` for stability.
-/
namespace Book713
open Filter Finset SimpleGraph
open scoped Classical
universe u

/-- The finite control callback, independent of its proof.  The consequences on
`Fin` only need its instance in universe zero. -/
abbrev Master : Prop := ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] {J : ℕ} {d : ℝ}, BookFree G 9 → 90 ≤ J → 0 < d → FiniteControl G J d

private lemma rough_nine {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (free : BookFree G 9) : (dartCount G : ℝ) ≤ 40 * (m : ℝ) * √(m : ℝ) := by
  have hC : √(roughCoeffSq 8 : ℝ) ≤ 40 := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by positivity)]
    norm_num [roughCoeffSq]
  calc
    _ ≤ √(roughCoeffSq 8 : ℝ) * (m : ℝ) * √(m : ℝ) := by
      simpa only [Fintype.card_fin] using dartCount_le_rough G (k := 8) free
    _ ≤ _ := by gcongr

/-- At bounded multiples of the square-root degree scale, the two additive
errors in `defect` are jointly at most `r m²`: make `1/J` small first, then
absorb the fixed coefficient of the linear-in-darts error using `√m → ∞`. -/
private lemma eventually_defect_upper (r : ℝ) (hr : 0 < r) :
    ∃ J : ℕ, 90 ≤ J ∧ ∀ᶠ m : ℕ in atTop,
      ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], BookFree G 9 →
        ∀ d : ℝ, d ≤ 40 * √(m : ℝ) → defect G J d ≤
          ((covered G).card : ℝ) - (2*d*(dartCount G : ℝ) - d^2*(m : ℝ))/5 + r*(m : ℝ)^2 := by
  obtain ⟨J, hcut⟩ := exists_nat_ge (max 90 (6400 / r))
  have hJ : 90 ≤ J := by exact_mod_cast (le_max_left _ _).trans hcut
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJr : 6400 ≤ (J : ℝ)*r := (div_le_iff₀ hr).mp ((le_max_right ..).trans hcut)
  let A := 40*((J : ℝ)+1)+10
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hlim : Tendsto (fun m : ℕ => √(m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hlim.eventually_ge_atTop (80*A/r)] with m hm
  intro G _ free d hd
  have hs := rough_nine G free
  have hm' : 40*A ≤ (r/2)*√(m : ℝ) := by linarith only [(div_le_iff₀ hr).mp hm]
  have hlin : A * (dartCount G : ℝ) ≤ (r/2)*(m : ℝ)^2 := calc
    _ ≤ A * (40 * (m : ℝ) * √(m : ℝ)) := mul_le_mul_of_nonneg_left hs hA
    _ = (40*A) * ((m : ℝ)*√(m : ℝ)) := by ring
    _ ≤ ((r/2)*√(m : ℝ)) * ((m : ℝ)*√(m : ℝ)) := mul_le_mul_of_nonneg_right hm' (by positivity)
    _ = (r/2)*m*(√(m : ℝ))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)]; ring
  have hquad : 2*d*(dartCount G : ℝ)/J ≤ (r/2)*(m : ℝ)^2 := by
    apply (div_le_iff₀ hJ0).mpr
    calc
      2*d*(dartCount G : ℝ) ≤ 2*(40*√(m : ℝ))*(40*(m : ℝ)*√(m : ℝ)) := by gcongr
      _ = 3200*(m : ℝ)*(√(m : ℝ))^2 := by ring
      _ = 3200*(m : ℝ)^2 := by rw [Real.sq_sqrt (by positivity)]; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hJr (sq_nonneg (m : ℝ))]
  rw [defect, Fintype.card_fin]
  change _ + A * (dartCount G : ℝ) + _ ≤ _
  linarith only [hlin, hquad]

/-- Uniform coverage in the host's own order, counting ordered pairs of
endpoints and oriented darts. -/
theorem eventually_coverage_of_finiteControl (hFC : Master.{0}) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop, ∀ G : SimpleGraph (Fin m), BookFree G 9 →
      (dartCount G : ℝ)^2 / (5*(m : ℝ)) ≤ ((covered G).card : ℝ) + r*(m : ℝ)^2 := by
  obtain ⟨J,hJ,hbound⟩ := eventually_defect_upper r hr
  filter_upwards [hbound, eventually_gt_atTop (0 : ℕ)] with m hupper hm
  intro G free
  by_cases hz : (dartCount G : ℝ) = 0
  · rw [hz, zero_pow (by decide : 2 ≠ 0), zero_div]
    positivity
  have hs : 0 < (dartCount G : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hz)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  let d := (dartCount G : ℝ)/(m : ℝ)
  have hd : 0 < d := div_pos hs hm0
  have hd' : d ≤ 40 * √(m : ℝ) := (div_le_iff₀ hm0).mpr (by
    simpa only [mul_right_comm (40 : ℝ)] using rough_nine G free)
  have h := (hFC G free hJ hd).1.trans (hupper G free d hd')
  have he : (2*d*(dartCount G : ℝ) - d^2*(m : ℝ))/5 = (dartCount G : ℝ)^2 / (5*(m : ℝ)) := by
    dsimp [d]; field_simp; ring
  linarith only [h,he]

/-- Near the target dart count on `5q²` vertices, finite control forces an
actual copy of the five-fold blow-up of a square-free, `K`-peeled base. -/
theorem eventually_hasCore_of_finiteControl (hFC : Master.{0}) (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q : ℕ in atTop, ∀ G : SimpleGraph (Fin (5*q^2)), BookFree G 9 →
      (1-δ)*25*(q : ℝ)^3 ≤ (dartCount G : ℝ) → HasCore G K ((1-ε)*25*(q : ℝ)^3) := by
  obtain ⟨η,hη,d0,hcore⟩ := exists_hasCore_of_variance_disagree.{0} K (ε/2) (by positivity)
  let θ := η/1000000
  let δ := min (ε/2) θ
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hδθ : δ ≤ θ := min_le_right ..
  have hδε : δ ≤ ε/2 := min_le_left ..
  obtain ⟨J,hJ,hbound⟩ := eventually_defect_upper θ hθ
  have horder : Tendsto (fun q : ℕ => 5*q^2) atTop atTop :=
    Tendsto.const_mul_atTop' (by decide) (tendsto_pow_atTop (by decide))
  have hdeg : Tendsto (fun q : ℕ => 5*(q : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  refine ⟨δ, lt_min (by positivity) hθ, ?_⟩
  filter_upwards [horder.eventually hbound, hdeg.eventually_ge_atTop d0,
    hdeg.eventually_gt_atTop (4*(J : ℝ))] with q hupper hd0 hcut
  intro G free hdense
  have hn : (↑(5*q^2 : ℕ) : ℝ) = 5*(q : ℝ)^2 := by push_cast; rfl
  have hcard : (Fintype.card (Fin (5*q^2)) : ℝ) = 5*(q : ℝ)^2 := by rw [Fintype.card_fin,hn]
  have hd : 0 < 5*(q : ℝ) := by linarith only [hcut, Nat.cast_nonneg (α := ℝ) J]
  have hscale : 5*(q : ℝ) ≤ 40 * √(↑(5*q^2 : ℕ) : ℝ) := by
    rw [hn]
    have hs := Real.le_sqrt_of_sq_le (show (q : ℝ)^2 ≤ 5*(q : ℝ)^2 by linarith only [sq_nonneg (q : ℝ)])
    linarith only [hs, Real.sqrt_nonneg (5*(q : ℝ)^2)]
  have hu := hupper G free (5*(q : ℝ)) hscale
  rw [hn] at hu
  have hQ : ((covered G).card : ℝ) ≤ (5*(q : ℝ)^2)^2 := by
    rw [← hn]
    exact_mod_cast (show (covered G).card ≤ (5*q^2)^2 by
      simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using (covered G).card_le_univ)
  -- `nd² = 5n²` at this scale. The density deficit costs at most `2δ n²`,
  -- while the two additive terms of `defect` cost at most `θ n²` together.
  have hsmall : defect G J (5*(q : ℝ)) ≤ 3*θ*(5*(q : ℝ)^2)^2 := by
    linarith only [hu, hQ, mul_le_mul_of_nonneg_left hdense hd.le,
      mul_le_mul_of_nonneg_right hδθ (sq_nonneg (5*(q : ℝ)^2))]
  have hbudget : 1000000*defect G J (5*(q : ℝ)) ≤ η*(Fintype.card (Fin (5*q^2)) : ℝ)*(5*(q : ℝ))^2 := by
    rw [hcard]
    dsimp only [θ] at hsmall
    linarith only [hsmall, mul_nonneg hη.le (pow_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) 4)]
  obtain ⟨_,hvar,hdis⟩ := hFC G free hJ hd
  have hc := hcore _ G J (5*(q : ℝ)) hd0 hd (by linarith only [hcut]) free
    (fun _ _ h => card_friends_le (k := 8) free hJ h) (hvar.trans hbudget) (hdis.trans hbudget)
  apply Cluster.weaken hc
  rw [hcard]
  linarith only [hdense, mul_le_mul_of_nonneg_right hδε (pow_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) 3)]

end Book713
