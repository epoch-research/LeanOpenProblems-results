import Submission.E101.Bridge.LocalGeometry
import Submission.E101.Bridge.LocalPorts

/-! # Width and true-site density before either tolerance

Width uses the full marked strip L¹ theorem for each of the four banks. For
density we use an interior `(s-1)`-square of flag cells: even a site at
the upper endpoint of its unit cell belongs to the half-open physical tile. -/
namespace E101.Bridge.Local
open MeasureTheory Stationary Process Weld Finset Filter
open scoped Classical ENNReal Topology
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem small_deviation {F : ℕ → Ω → ℝ} {c : ℝ} (hi : ∀ n, Integrable (F n) μ)
    (h : Tendsto (fun n => ∫ z, |F n z - c| ∂μ) atTop (𝓝 0)) {t δ : ℝ} (ht : 0 < t) (hd : 0 < δ) :
    ∀ᶠ n in atTop, μ.real {z | t ≤ |F n z - c|} < δ := by
  filter_upwards [h.eventually_lt_const (mul_pos ht hd)] with n hn
  apply lt_of_mul_lt_mul_left (a := t) _ ht.le
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (((hi n).sub (integrable_const c)).abs) t).trans_lt hn

theorem real_mono_ae {S T : Set Ω} (h : S ≤ᵐ[μ] T) : μ.real S ≤ μ.real T := ENNReal.toReal_mono (measure_ne_top _ _) h.measure_le

variable [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {gap : ℝ} {X : Ω → Code} (D : IsDrawing μ gap X)
  {Z : Role → Type} [∀ j, MeasurableSpace (Z j)] (M : StaticMarks μ X Z)

include M D in
/-- Uniform width constant, **not** a Markov cutoff depending on the desired
failure probability. The same assertion at `n = side s R` bounds the
one central strip needed for arity in a growing crop. -/
theorem width_rate (A : ℝ) (hA : 0 ≤ A) : ∃ B > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    μ.real {z | B*n < ((strip (A*n) (X z)).card:ℝ)} < δ := by
  let C (j : Role) := (M.isStripKernel D j).counts (w := fun _ => 1) measurable_const ENNReal.one_lt_top fun _ => le_rfl
  let a := -(A+1); let b := A+1
  let c (j : Role) := (b-a)*(C j).mean
  let B := ∑ j, (|c j|+1)
  refine ⟨B,sum_pos (fun _ _ => by positivity) univ_nonempty,fun δ hδ => ?_⟩
  let E (n : ℕ) (j : Role) := {z | 1 ≤ |(C j).scaled a b n z - c j|}
  have bad (j : Role) : ∀ᶠ n : ℕ in atTop, μ.real (E n j) < δ/4 :=
    small_deviation (fun n => (C j).integrable_scaled a b n)
      (((C j).tendsto_scaled D.erg (by dsimp [a,b]; linarith : a ≤ b)).comp tendsto_natCast_atTop_atTop) zero_lt_one (by positivity)
  filter_upwards [eventually_all.mpr bad,eventually_ge_atTop 1] with n probs hn
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have sub : {z | B*n < ((strip (A*n) (X z)).card:ℝ)} ≤ᵐ[μ] ⋃ j, E n j := by
    filter_upwards [ae_all_iff.mpr (fun j => (C j).ae_lt_top (a*n) (b*n))] with z hf big
    by_contra avoid
    let U := strip (A*n) (X z)
    let S (j : Role) := U.filter (fun i => i.2 = j)
    have count (j : Role) : ((S j).card:ℝ≥0∞) ≤ (C j).mass (a*n) (b*n) z := by
      change ((S j).card:ℝ≥0∞) ≤ stripMass (M.kernel D j z) (fun _ => 1) (a*n) (b*n)
      rw [M.stripMass_kernel D j _ measurable_const,wireStrip,wireSum_eq_tsum]
      apply le_trans _ (ENNReal.sum_le_tsum (S j))
      calc _ = ∑ _i ∈ S j, (1:ℝ≥0∞) := by simp
           _ ≤ _ := by
             apply sum_le_sum; intro i hi; obtain ⟨hu,role⟩ := mem_filter.mp hi
             obtain ⟨rep,inside⟩ : isRep (X z) i ∧ |(X z).off i| ≤ A*n := of_mem_collect (S := {i : Flag | isRep (X z) i ∧ |(X z).off i| ≤ A*n}) hu
             have off : (X z).off i ∈ Set.Ico (a*n) (b*n) := by
               dsimp [a,b]; obtain ⟨lo,up⟩ := abs_le.mp inside; exact ⟨by linarith,by linarith⟩
             simp [rep,off,role]
    have card (j : Role) : ((S j).card:ℝ) ≤ (|c j|+1)*n := by
      have prob : |(C j).scaled a b n z - c j| < 1 := lt_of_not_ge fun h => avoid (Set.mem_iUnion.mpr ⟨j,h⟩)
      have le : (C j).count (a*n) (b*n) z / n ≤ |c j|+1 := by
        change |(C j).count (a*n) (b*n) z / n - c j| < 1 at prob; linarith [(abs_lt.mp prob).2,le_abs_self (c j)]
      exact (show ((S j).card:ℝ) ≤ (C j).count (a*n) (b*n) z by simpa [StripCounts.count] using ENNReal.toReal_mono (hf j).ne (count j)).trans ((div_le_iff₀ pos).mp le)
    have tot : U.card = ∑ j, (S j).card := card_eq_sum_card_fiberwise fun i _ => mem_univ i.2
    exact (not_lt_of_ge (show ((U.card):ℝ) ≤ B*n by rw [tot,Nat.cast_sum,show B * (n:ℝ) = _ from sum_mul ..]; exact sum_le_sum fun j _ => card j)) big
  calc _ ≤ _ := real_mono_ae sub
       _ ≤ ∑ j, μ.real (E n j) := measureReal_iUnion_fintype_le _
       _ < ∑ _j : Role, δ/4 := sum_lt_sum_of_nonempty univ_nonempty fun j _ => probs j
       _ = δ := by simp; ring

include D in
/-- Physical sites, not flags in a nominal lower-left cell square. -/
theorem density_rate : ∃ a > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
    μ.real {z | ((rows s (0,0) (X z)).card:ℝ) < 2*a*s^2} < δ := by
  let f (z : Ω) := liveAtZero (X z)
  let ρ := ∫ z, f z ∂μ
  have hρ : 0 < ρ := D.active
  have hi : Integrable f μ := Integrable.of_bound (continuous_liveAtZero.measurable.comp D.measurable).aestronglyMeasurable 1
    (ae_of_all _ fun z => by dsimp [f,liveAtZero]; split <;> norm_num)
  let F (s : ℕ) := latticeBoxMean f 0 (s-1) (s-1)
  have intg (s) : Integrable (F s) μ := D.erg.toPairInvariant.integrable_latticeBoxMean hi ..
  have lim := D.erg.tendsto_latticeBoxMean hi (fun _ : ℕ => 0) (tendsto_sub_atTop_nat 1) (tendsto_sub_atTop_nat 1)
  refine ⟨ρ/16,by positivity,fun δ hδ => ?_⟩
  filter_upwards [small_deviation intg lim (half_pos hρ) hδ,eventually_ge_atTop 2] with s prob hs
  apply lt_of_le_of_lt (real_mono_ae ?_) prob
  filter_upwards [ae_all_iff.mpr D.equivariant] with z shift sparse
  let n := s-1
  let S := ((range n) ×ˢ (range n)).filter fun p => (X z).live ((p.1:ℤ),(p.2:ℤ)) = true
  have ene : (n:ℝ) = (s:ℝ)-1 := by simp [n,Nat.cast_sub (show 1 ≤ s by omega)]
  have big : n ≤ s := by omega
  have npos : 0 < n := by omega
  have inside : S.card ≤ (rows s (0,0) (X z)).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => ((p.1:ℤ),(p.2:ℤ)))
    · intro p hp; obtain ⟨hp,live⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      have axis (i : ℕ) (h : i < n) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : (i:ℝ)+t ∈ Set.Ico (0:ℝ) s := by
        have ub : i+1 < s := by omega
        exact ⟨add_nonneg (Nat.cast_nonneg _) ht.1,(add_le_add_right ht.2 (i:ℝ)).trans_lt (by exact_mod_cast ub)⟩
      apply (mem_rows (by omega) _ _ _).2; refine ⟨live,(addr_iff (by omega) _ _).2 ?_⟩
      simpa only [corner,Int.zero_mul,Int.cast_zero,sub_zero,Code.pos,Code.loc,crossSquare,Set.mem_prod,Int.cast_natCast] using
        And.intro (axis _ (mem_range.mp ha) _ ((X z).1 ((p.1:ℤ),(p.2:ℤ))).2.1.1.property)
          (axis _ (mem_range.mp hb) _ ((X z).1 ((p.1:ℤ),(p.2:ℤ))).2.1.2.property)
    · intro i _ j _ e; exact Prod.ext (Int.ofNat.inj (congrArg Prod.fst e)) (Int.ofNat.inj (congrArg Prod.snd e))
  have eqn : F s z = ((n:ℝ)*n)⁻¹ * S.card := by
    change latticeBoxMean f 0 n n z = _
    rw [latticeBoxMean_eq_sum,show ((S.card:ℕ):ℝ) = _ from Finset.natCast_card_filter ..,sum_product]
    simp only [f,zero_add,liveAtZero,shift,Code.shift_live,add_zero,n]
  by_contra low
  have ge : ρ/2 ≤ F s z := by change ¬ ρ/2 ≤ |F s z-ρ| at low; linarith [(abs_lt.mp (lt_of_not_ge low)).1]
  have nn : (0:ℝ) < n := Nat.cast_pos.mpr npos
  have lb := mul_le_mul_of_nonneg_left ge (mul_pos nn nn).le
  rw [eqn,← mul_assoc,mul_inv_cancel₀ (mul_pos nn nn).ne',one_mul] at lb
  have side : (s:ℝ)^2 ≤ 4*(n:ℝ)^2 := by
    have le : (s:ℝ) ≤ 2*n := by
      rw [ene]
      have h2 : (2:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    nlinarith only [mul_self_le_mul_self (Nat.cast_nonneg (α := ℝ) s) le]
  change ((rows s (0,0) (X z)).card:ℝ) < 2*(ρ/16)*s^2 at sparse
  linarith only [mul_le_mul_of_nonneg_right side hρ.le,lb,Nat.cast_le (α := ℝ) |>.mpr inside,sparse]

end
end E101.Bridge.Local
