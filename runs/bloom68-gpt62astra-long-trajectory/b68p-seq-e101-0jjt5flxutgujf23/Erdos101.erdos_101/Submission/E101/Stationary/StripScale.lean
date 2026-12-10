import Submission.E101.Stationary.StripCounts

/-!
# From vertical bins to real macroscopic windows

Translate a long integer strip to any deterministic height. Sandwich a real
interval between two such strips. No covariance by *real* translations and
no atomlessness at endpoints is used. Scales tend to infinity through the
positive reals, not just a selected lattice sequence.
-/

namespace E101.Stationary
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter ι}

/-- Scalar multiplication of observed L¹ limits, allowing the normalization
to depend on the scale. -/
theorem tendsto_integral_abs_mul {F : ι → Ω → ℝ} {f : Ω → ℝ} {r : ι → ℝ} {c : ℝ}
    (hF : ∀ i, Integrable (F i) μ) (hf : Integrable f μ)
    (h : Tendsto (fun i => ∫ x, |F i x - f x| ∂μ) l (𝓝 0)) (hr : Tendsto r l (𝓝 c)) :
    Tendsto (fun i => ∫ x, |r i * F i x - c * f x| ∂μ) l (𝓝 0) := by
  have hL := (tendsto_L1_iff_integral_abs_sub (fun i => (hF i).coeFn_toL1) hf.coeFn_toL1).2 h
  exact (tendsto_L1_iff_integral_abs_sub (fun i => (Lp.coeFn_smul (r i) _).trans ((hF i).coeFn_toL1.const_smul _))
    ((Lp.coeFn_smul c _).trans (hf.coeFn_toL1.const_smul _))).1 (hr.smul hL)

private theorem abs_sub_of_between {lo x hi c : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    |x - c| ≤ |lo - c| + |hi - c| :=
  abs_le.mpr ⟨by linarith [neg_le_abs (lo-c), abs_nonneg (hi-c)],
    by linarith [le_abs_self (hi-c), abs_nonneg (lo-c)]⟩

namespace StripCounts
variable [AddAction (ℤ × ℤ) Ω] [MeasurableConstVAdd (ℤ × ℤ) Ω] [IsProbabilityMeasure μ]
variable (C : StripCounts μ) (h : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
include h

/-- Moving signed integer starts with arbitrary diverging widths and
normalization. The start can move much faster than the scale. -/
theorem tendsto_integer_scaled (k : ι → ℤ) {d : ι → ℕ} (hd : Tendsto d l atTop)
    {R : ι → ℝ} {L : ℝ} (hr : Tendsto (fun i => (d i : ℝ) / R i) l (𝓝 L)) :
    Tendsto (fun i => ∫ x, |C.count (k i) ((k i : ℝ)+d i) x / R i - L*C.mean| ∂μ) l (𝓝 0) := by
  let _ := (pairInvariant_iff_z2 μ).mp h.toPairInvariant
  let F i x := C.count (k i) ((k i : ℝ)+d i) x / d i
  have hF i : Integrable (F i) μ := (C.integrable_count _ _).div_const _
  have hav : Tendsto (fun i => ∫ x, |F i x - C.mean| ∂μ) l (𝓝 0) := by
    refine ((C.tendsto_origin h).comp hd).congr fun i => ?_
    let S : Ω → Ω := (((0, k i) : ℤ × ℤ) +ᵥ ·)
    have hm : MeasurePreserving S μ μ := measurePreserving_vadd _ μ
    change (∫ x, |C.count 0 (d i) x / d i - C.mean| ∂μ) = _
    rw [← integral_observation_comp (f := fun x => |C.count 0 (d i) x / d i - C.mean|) hm
      (((C.integrable_count _ _).div_const _ |>.sub (integrable_const _) |>.abs).aestronglyMeasurable)]
    apply integral_congr_ae
    filter_upwards [C.count_vertical (k i) 0 (d i)] with x hx
    simp only [S, F, hx, add_zero]
  have hh := tendsto_integral_abs_mul hF (integrable_const C.mean) hav hr
  refine hh.congr' ?_
  filter_upwards [hd.eventually_ne_atTop 0] with i hi
  apply integral_congr_ae <| ae_of_all _ fun x => ?_
  dsimp only [F]
  rw [mul_comm (_ / R i), div_mul_div_cancel₀ (show (d i : ℝ) ≠ 0 by exact_mod_cast hi)]

/-- Real translates, real positive macroscopic length. Both rounding strips
have asymptotic length `L` after division by `R`. -/
theorem tendsto_moving (u : ℝ → ℝ) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun R : ℝ => ∫ x, |C.count (u R) (u R + L*R) x / R - L*C.mean| ∂μ) atTop (𝓝 0) := by
  let N (R : ℝ) := ⌊L*R⌋₊
  let k (R : ℝ) := ⌊u R⌋
  have hN : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hL)
  have hfrac : Tendsto (fun R => (N R : ℝ) / R) atTop (𝓝 L) := tendsto_nat_floor_mul_div_atTop hL.le
  have hlo : Tendsto (fun R => ((N R - 1 : ℕ) : ℝ) / R) atTop (𝓝 L) := by
    have hh := hfrac.sub (tendsto_const_nhds.div_atTop (g := id) tendsto_id (a := (1:ℝ)))
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hN.eventually_ge_atTop 1] with R hR
    simp only [id_eq, ← sub_div, Nat.cast_sub hR, Nat.cast_one]
  have hhi : Tendsto (fun R => ((N R + 2 : ℕ) : ℝ) / R) atTop (𝓝 L) := by
    simpa only [add_zero, id_eq, ← add_div, Nat.cast_add, Nat.cast_ofNat] using
      hfrac.add (tendsto_const_nhds.div_atTop (g := id) tendsto_id (a := (2:ℝ)))
  have lo := C.tendsto_integer_scaled h (fun R => k R + 1) ((tendsto_sub_atTop_nat 1).comp hN) hlo
  have hi := C.tendsto_integer_scaled h k ((tendsto_add_atTop_nat 2).comp hN) hhi
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    (by simpa only [add_zero] using lo.add hi)
  filter_upwards [eventually_gt_atTop (0:ℝ), hN.eventually_ge_atTop 1] with R hR hn
  have hk : (k R : ℝ) ≤ u R := Int.floor_le _
  have hk' : u R < (k R : ℝ) + 1 := Int.lt_floor_add_one _
  have hn₁ : (N R : ℝ) ≤ L*R := Nat.floor_le (mul_nonneg hL.le hR.le)
  have hn₂ : L*R < (N R : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsub₁ : Ico ((k R + 1 : ℤ) : ℝ) (((k R + 1 : ℤ) : ℝ) + ((N R - 1 : ℕ) : ℝ)) ⊆ Ico (u R) (u R + L*R) := by
    push_cast [Nat.cast_sub hn]; exact Ico_subset_Ico hk'.le (by linarith)
  have hsub₂ : Ico (u R) (u R + L*R) ⊆ Ico (k R : ℝ) ((k R : ℝ) + ((N R + 2 : ℕ) : ℝ)) := by
    push_cast; exact Ico_subset_Ico hk (by linarith)
  have hint (a b : ℝ) : Integrable (fun x => |C.count a b x / R - L*C.mean|) μ :=
    ((C.integrable_count a b).div_const _ |>.sub (integrable_const _) |>.abs)
  rw [← integral_add (hint _ _) (hint _ _)]
  apply integral_mono_ae (hint _ _) ((hint _ _).add (hint _ _))
  filter_upwards [C.count_mono hsub₁, C.count_mono hsub₂] with x hx₁ hx₂
  have h₁ := div_le_div_of_nonneg_right hx₁ hR.le
  have h₂ := div_le_div_of_nonneg_right hx₂ hR.le
  exact abs_sub_of_between h₁ h₂

/-- The scaled, actually observed mass on `[a*R,b*R)` converges in L¹ to
length times the deterministic unit-strip mean. Negative endpoints allowed. -/
theorem tendsto_scaled {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun R : ℝ => ∫ x, |C.scaled a b R x - (b-a)*C.mean| ∂μ) atTop (𝓝 0) := by
  rcases hab.eq_or_lt with rfl | hab
  · refine tendsto_const_nhds.congr fun R => ?_
    rw [← integral_zero Ω ℝ]; apply integral_congr_ae
    filter_upwards [C.count_self (a*R)] with x hx
    simp [scaled, hx]
  · simpa only [show ∀ R : ℝ, a*R+(b-a)*R = b*R by intro; ring, scaled] using
      C.tendsto_moving h (fun R => a*R) (sub_pos.mpr hab)

/-- Countably many markings *and* windows, any prescribed diverging scale
sequence. The same deterministic indices and conull event work for all. -/
theorem exists_subseq {J : Type*} [Countable J] (D : J → StripCounts μ) {a b : J → ℝ}
    (hab : ∀ j, a j ≤ b j) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ j,
      Tendsto (fun n => (D j).scaled (a j) (b j) (R (k n)) x) atTop (𝓝 ((b j-a j)*(D j).mean)) :=
  exists_subseq_ae_countable_of_integral_abs (fun j n => (D j).integrable_scaled _ _ (R n))
    (fun _ => integrable_const _) (fun j => ((D j).tendsto_scaled h (hab j)).comp hR)

end StripCounts
end
end E101.Stationary
