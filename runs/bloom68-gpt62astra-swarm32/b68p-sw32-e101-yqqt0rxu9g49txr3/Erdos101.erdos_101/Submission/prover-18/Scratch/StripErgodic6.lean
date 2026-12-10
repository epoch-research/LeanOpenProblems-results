import Mathlib
import Submission.Scratch7Birkhoff.Main

/-!
# Empirical line spectra in a fully ergodic shear-stationary process

Only the full translation action is assumed ergodic, NOT a vertical subaction. Counts are
rescaled in intercept only. There is no second-moment assumption on local line counts.
-/

noncomputable section
open MeasureTheory Filter Set Function ProbabilityTheory MeasurableSpace LeanPool.PointwiseBirkhoff
open scoped Topology ENNReal MeasureTheory
namespace Erdos101.StripErgodic

section Ergodic

variable {G Ω : Type*} [AddGroup G] [AddAction G Ω] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [ErgodicVAdd G Ω P]

omit [IsProbabilityMeasure P] in
theorem ae_const_of_ae_invariant (G : Type*) [VAdd G Ω] [ErgodicVAdd G Ω P]
    {E : Type*} [Nonempty E] [MeasurableSpace E] [MeasurableSpace.CountablySeparated E]
    {f : Ω → E} (hf : NullMeasurable f P) (hinv : ∀ g : G, f ∘ (g +ᵥ ·) =ᵐ[P] f) :
    ∃ c, f =ᵐ[P] Function.const Ω c := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun S hS => ?_
  apply eventuallyConst_set.mp (aeconst_of_forall_preimage_vadd_ae_eq G (hf hS) ?_)
  intro g; filter_upwards [hinv g] with x hx
  exact propext <| show f (g +ᵥ x) ∈ S ↔ f x ∈ S from (show f (g +ᵥ x) = f x from hx) ▸ Iff.rfl

/-- Shifting the end of a cumulative count by a fixed number of unit steps leaves its normalized
limit unchanged, including when adding an arbitrary finite left-end error. -/
theorem normalized_shift {a : ℕ → ℝ} {c : ℝ} (h : Tendsto (fun n => a n / n) atTop (𝓝 c))
    (d : ℕ) (b : ℝ) : Tendsto (fun n : ℕ => (b + a (n+d)) / n) atTop (𝓝 c) := by
  have ha := h.comp (tendsto_add_atTop_nat d)
  have hn : Tendsto (fun n : ℕ => ((n+d:ℕ):ℝ)/n) atTop (𝓝 1) := by
    have hr := (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_natCast_atTop_atTop.const_div_atTop (d:ℝ))
    simp only [add_zero] at hr
    refine hr.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    push_cast; field_simp
  have ht := (tendsto_natCast_atTop_atTop.const_div_atTop b).add (ha.mul hn)
  simp only [mul_one,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  dsimp [comp_def]; push_cast
  have : (n:ℝ) + d ≠ 0 := by positivity
  field_simp

/-- General bounded-displacement criterion. The upper inequality alone is enough since an
inverse group translation gives the reverse inequality on the limit. The additive error bound
may depend on the sample, with NO moment condition. -/
theorem rate_of_bounded_shift (G : Type*) [AddGroup G] [AddAction G Ω] [ErgodicVAdd G Ω P]
    {V : Ω → Ω} {f : Ω → ℝ} {C : ℕ → Ω → ℝ} (hV : MeasurePreserving V P P)
    (hf : Integrable f P) (hcount : ∀ᵐ x ∂P, ∀ n, C n x = birkhoffSum V f n x)
    (hshift : ∀ g : G, ∃ d : ℕ, ∀ᵐ x ∂P, ∃ b : ℝ, ∀ n : ℕ, C n (g +ᵥ x) ≤ b + C (n+d) x) :
    ∀ᵐ x ∂P, Tendsto (fun n : ℕ => C n x / n) atTop (𝓝 (∫ y, f y ∂P)) := by
  let L := invCondexp P V f
  have hL : Measurable L := stronglyMeasurable_condExp.measurable.le (invariants_le V)
  have h : ∀ᵐ x ∂P, Tendsto (fun n : ℕ => C n x / n) atTop (𝓝 (L x)) := by
    filter_upwards [hcount,birkhoffErgodicTheorem' P hV hf] with x hx hB
    simpa only [hx,birkhoffAverage,smul_eq_mul,div_eq_inv_mul] using hB
  have le' (g : G) : ∀ᵐ x ∂P, L (g +ᵥ x) ≤ L x := by
    obtain ⟨d,hd⟩ := hshift g
    filter_upwards [hd,h,(tendsto_vadd_ae P g).eventually h] with x ⟨b,hb⟩ hx hx'
    exact le_of_tendsto_of_tendsto' hx' (normalized_shift hx d b) fun n =>
      div_le_div_of_nonneg_right (hb n) (Nat.cast_nonneg n)
  have inv (g : G) : L ∘ (g +ᵥ ·) =ᵐ[P] L := by
    filter_upwards [le' g,(tendsto_vadd_ae P g).eventually (le' (-g))] with x hx hx'
    exact hx.antisymm (by simpa only [neg_vadd_vadd] using hx')
  obtain ⟨c,hc⟩ := ae_const_of_ae_invariant G hL.nullMeasurable inv
  have hmean : c = ∫ y, f y ∂P := calc
    c = ∫ _, c ∂P := by simp
    _ = ∫ y, L y ∂P := integral_congr_ae hc.symm
    _ = _ := integral_condExp (invariants_le V)
  filter_upwards [h,hc] with x hx hcx
  simpa only [hcx,const_apply,hmean] using hx

end Ergodic

section Process
abbrev Plane := ℝ × ℝ

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]

/-- Moving the physical origin by `z` changes `(m,b)` to `(m, b + m*z₁ − z₂)`. -/
def recenter (m : A → ℝ) (z : Plane) (p : A × ℝ) : A × ℝ := (p.1, p.2 + m p.1*z.1 - z.2)

theorem measurable_recenter {m : A → ℝ} (hm : Measurable m) (z : Plane) : Measurable (recenter m z) :=
  measurable_fst.prodMk ((measurable_snd.add ((hm.comp measurable_fst).mul_const _)).sub_const _)

def strip (W : Set A) (a b : ℝ) := W ×ˢ Ico a b

def count (K : Kernel Ω (A × ℝ)) (W : Set A) (x : Ω) (a b : ℝ) : ℝ := (K x).real (strip W a b)

def angular (P : Measure Ω) (K : Kernel Ω (A × ℝ)) : Measure A :=
  (((K : Ω → Measure (A × ℝ)) ∘ₘ P).restrict (strip univ 0 1)).map Prod.fst

theorem angular_apply {P : Measure Ω} {K : Kernel Ω (A × ℝ)} {W : Set A} (hW : MeasurableSet W) :
    angular P K W = ∫⁻ x, K x (strip W 0 1) ∂P := by
  rw [angular, Measure.map_apply measurable_fst hW, Measure.restrict_apply (measurable_fst hW)]
  have hset : Prod.fst ⁻¹' W ∩ strip univ 0 1 = strip W 0 1 := by ext p; simp [strip]
  rw [hset, Measure.bind_apply (show MeasurableSet (strip W 0 1) from hW.prod measurableSet_Ico) K.measurable.aemeasurable]

/-- Spatial finiteness assumptions and shear covariance (allowed a.e. for each shift). -/
structure Law [AddAction Plane Ω] (P : Measure Ω) (K : Kernel Ω (A × ℝ)) (m : A → ℝ) : Prop where
  meas : Measurable m
  bound : ∃ M : ℝ, ∀ a, |m a| ≤ M
  finite_strip : ∀ x a b, K x (strip univ a b) ≠ ∞
  first : (∫⁻ x, K x (strip univ 0 1) ∂P) ≠ ∞
  cov : ∀ z : Plane, ∀ᵐ x ∂P, K (z +ᵥ x) = (K x).map (recenter m z)

namespace Law

variable [AddAction Plane Ω] {P : Measure Ω} {K : Kernel Ω (A × ℝ)} {m : A → ℝ} (H : Law P K m)

include H

theorem finite_angular : IsFiniteMeasure (angular P K) := ⟨by rw [angular_apply MeasurableSet.univ]; exact H.first.lt_top⟩

theorem finite_tag (W : Set A) (x : Ω) (a b : ℝ) : (K x) (strip W a b) ≠ ∞ :=
  ne_top_of_le_ne_top (H.finite_strip x a b) <| measure_mono (Set.prod_mono (subset_univ W) Subset.rfl)

omit H [AddAction Plane Ω] in
theorem measurable_count {W : Set A} (hW : MeasurableSet W) (a b : ℝ) :
    Measurable (fun x => count K W x a b) := (K.measurable_coe (hW.prod measurableSet_Ico)).ennreal_toReal

theorem first_integrable {W : Set A} (hW : MeasurableSet W) : Integrable (fun x => count K W x 0 1) P :=
  integrable_toReal_of_lintegral_ne_top (K.measurable_coe (hW.prod measurableSet_Ico)).aemeasurable <|
    ne_top_of_le_ne_top H.first <| lintegral_mono fun _ => measure_mono (Set.prod_mono (subset_univ W) Subset.rfl)

theorem angular_real {W : Set A} (hW : MeasurableSet W) :
    (angular P K).real W = ∫ x, count K W x 0 1 ∂P := by
  rw [measureReal_def, angular_apply hW]
  exact (integral_toReal (K.measurable_coe (hW.prod measurableSet_Ico)).aemeasurable
    <| ae_of_all _ fun x => (H.finite_tag W x 0 1).lt_top).symm

theorem count_split {W : Set A} (hW : MeasurableSet W) (x : Ω) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    count K W x a c = count K W x a b + count K W x b c := by
  simp only [count,strip,← Ico_union_Ico_eq_Ico hab hbc, prod_union]
  apply measureReal_union _ (hW.prod measurableSet_Ico) (H.finite_tag W x a b) (H.finite_tag W x b c)
  exact Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.2.not_ge h₂.2.1

theorem count_mono (W : Set A) (x : Ω) {a b c d : ℝ} (hca : c ≤ a) (hbd : b ≤ d) :
    count K W x a b ≤ count K W x c d :=
  measureReal_mono (Set.prod_mono Subset.rfl (Ico_subset_Ico hca hbd)) (H.finite_tag W x c d)

theorem vertical {W : Set A} (hW : MeasurableSet W) (c : ℝ) :
    ∀ᵐ x ∂P, ∀ a b, count K W (((0,c):Plane) +ᵥ x) a b = count K W x (a+c) (b+c) := by
  filter_upwards [H.cov (0,c)] with x hx a b
  simp only [count,measureReal_def,hx,Measure.map_apply (measurable_recenter H.meas _) (show MeasurableSet (strip W a b) from hW.prod measurableSet_Ico)]
  congr 2; ext p
  simp only [strip,mem_preimage,mem_prod,mem_Ico,recenter,mul_zero,add_zero]
  constructor
  · rintro ⟨hw,hl,hr⟩; exact ⟨hw,by linarith,by linarith⟩
  · rintro ⟨hw,hl,hr⟩; exact ⟨hw,by linarith,by linarith⟩

theorem displaced {W : Set A} (hW : MeasurableSet W) (z : Plane) : ∃ d : ℕ,
    ∀ᵐ x ∂P, ∀ a b, count K W (z +ᵥ x) a b ≤ count K W x (a-d) (b+d) := by
  obtain ⟨M,hM⟩ := H.bound
  obtain ⟨d,hd⟩ := exists_nat_ge (M*|z.1| + |z.2|)
  refine ⟨d,?_⟩
  filter_upwards [H.cov z] with x hx a b
  simp only [count,measureReal_def,hx,Measure.map_apply (measurable_recenter H.meas _) (show MeasurableSet (strip W a b) from hW.prod measurableSet_Ico)]
  have hs : recenter m z ⁻¹' strip W a b ⊆ strip W (a-d) (b+d) := by
    rintro ⟨i,r⟩ ⟨hi,hl,hr⟩
    change a ≤ r + m i*z.1 - z.2 at hl
    change r + m i*z.1 - z.2 < b at hr
    have h := abs_sub (m i*z.1) z.2
    rw [abs_mul] at h
    have hm := mul_le_mul_of_nonneg_right (hM i) (abs_nonneg z.1)
    have hδ := abs_le.mp (h.trans (by linarith : |m i| * |z.1| + |z.2| ≤ (d:ℝ)))
    exact ⟨hi,by dsimp; linarith,by dsimp; linarith⟩
  exact ENNReal.toReal_mono (H.finite_tag W x (a-d) (b+d)) (measure_mono hs)

section Growth
omit H

/-- Recover the cumulative count on real dilates of the index from integer cumulative counts.
Works for arbitrary monotone real functions, without continuity or any bound on single jumps. -/
theorem dilate_nonneg {f : ℝ → ℝ} {c : ℝ} (hm : Monotone f)
    (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 c)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => f (t*n) / n) atTop (𝓝 (c*t)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using (tendsto_natCast_atTop_atTop.const_div_atTop (f 0))
  let j := fun n : ℕ => ⌊t*n⌋₊
  have htj : Tendsto j atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ht)
  have hj₁ (n : ℕ) : (j n : ℝ) ≤ t*n := Nat.floor_le (mul_nonneg ht.le (Nat.cast_nonneg _))
  have hj₂ (n : ℕ) : t*n < (j n:ℝ)+1 := Nat.lt_floor_add_one _
  have hr : Tendsto (fun n : ℕ => (j n:ℝ)/n) atTop (𝓝 t) := by
    have hh := (tendsto_const_nhds (x:=t)).sub (tendsto_natCast_atTop_atTop.const_div_atTop 1)
    rw [sub_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      rw [le_div_iff₀ hn']; have := hj₂ n; field_simp; linarith
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr (hj₁ n)
  have squeeze (a : ℕ → ℝ) (ha : Tendsto (fun n : ℕ => a n / n) atTop (𝓝 c)) :
      Tendsto (fun n : ℕ => a (j n) / n) atTop (𝓝 (c*t)) := by
    refine ((ha.comp htj).mul hr).congr' ?_
    filter_upwards [htj.eventually_gt_atTop 0] with n hn
    dsimp; field_simp
  have hlo := squeeze (fun n => f n) h
  have hup := squeeze (fun n => f (n+1 : ℕ)) (by simpa using normalized_shift h 1 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup (.of_forall fun n => ?_) (.of_forall fun n => ?_)
  · exact div_le_div_of_nonneg_right (hm (hj₁ n)) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right (hm (by simpa only [Nat.cast_succ] using (hj₂ n).le)) (Nat.cast_nonneg _)

end Growth

variable [IsProbabilityMeasure P] [ErgodicVAdd Plane Ω P] [MeasurableConstVAdd Plane Ω]

private theorem plus_rate {W : Set A} (hW : MeasurableSet W) : ∀ᵐ x ∂P,
    Tendsto (fun n : ℕ => count K W x 0 n / n) atTop (𝓝 ((angular P K).real W)) := by
  let V : Ω → Ω := fun x => ((0,1) : Plane) +ᵥ x
  let f := fun x => count K W x 0 1
  have hV : MeasurePreserving V P P := measurePreserving_vadd _ _
  have hct (n : ℕ) : ∀ᵐ x ∂P, count K W x 0 n = birkhoffSum V f n x := by
    induction n with
    | zero => simp [count,strip]
    | succ n ih =>
      filter_upwards [H.vertical hW 1,hV.quasiMeasurePreserving.ae ih] with x hv hx
      rw [Nat.cast_succ, H.count_split hW x (show (0:ℝ)≤1 by norm_num) (show (1:ℝ)≤n+1 by linarith [Nat.cast_nonneg (α:=ℝ) n]),
        birkhoffSum_succ',← hx]
      have h := hv 0 n
      simpa [V,f] using congrArg (fun q => count K W x 0 1 + q) h.symm
  rw [H.angular_real hW]
  refine rate_of_bounded_shift Plane hV (H.first_integrable hW) (ae_all_iff.mpr hct) fun z => ?_
  obtain ⟨d,hd⟩ := H.displaced hW z
  refine ⟨d,?_⟩
  filter_upwards [hd] with x hx
  refine ⟨count K W x (-(d:ℝ)) 0,fun n => ?_⟩
  have h := hx 0 n
  simp only [zero_sub] at h
  rw [H.count_split hW x (neg_nonpos.mpr (Nat.cast_nonneg d)) (add_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d))] at h
  simpa only [Nat.cast_add] using h

private theorem minus_rate {W : Set A} (hW : MeasurableSet W) : ∀ᵐ x ∂P,
    Tendsto (fun n : ℕ => count K W x (-(n:ℝ)) 0 / n) atTop (𝓝 ((angular P K).real W)) := by
  let V : Ω → Ω := fun x => ((0,-1) : Plane) +ᵥ x
  let f := fun x => count K W x (-1) 0
  have hV : MeasurePreserving V P P := measurePreserving_vadd _ _
  have heq : (fun x => count K W (V x) 0 1) =ᵐ[P] f := by
    filter_upwards [H.vertical hW (-1)] with x hx
    simpa [V,f] using hx 0 1
  have hf : Integrable f P := (hV.integrable_comp_of_integrable (H.first_integrable hW)).congr heq
  have hef : ∫ x, f x ∂P = (angular P K).real W := by
    rw [← integral_congr_ae heq]
    rw [H.angular_real hW]
    have Hmap := integral_map hV.measurable.aemeasurable (f := fun x => count K W x 0 1)
      (by rw [hV.map_eq]; exact (H.first_integrable hW).aestronglyMeasurable)
    rwa [hV.map_eq,eq_comm] at Hmap
  have hct (n : ℕ) : ∀ᵐ x ∂P, count K W x (-(n:ℝ)) 0 = birkhoffSum V f n x := by
    induction n with
    | zero => simp [count,strip]
    | succ n ih =>
      filter_upwards [H.vertical hW (-1),hV.quasiMeasurePreserving.ae ih] with x hv hx
      have hj : -((n+1:ℕ):ℝ) ≤ -1 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
      rw [H.count_split hW x hj (show (-1:ℝ)≤0 by norm_num), birkhoffSum_succ', ← hx]
      have h := hv (-(n:ℝ)) 0
      rw [show (-(n:ℝ)+ -1) = -((n+1:ℕ):ℝ) by push_cast; ring] at h
      dsimp only [V,f]; rw [h, zero_add,add_comm]
  rw [← hef]
  refine rate_of_bounded_shift Plane hV hf (ae_all_iff.mpr hct) fun z => ?_
  obtain ⟨d,hd⟩ := H.displaced hW z
  refine ⟨d,?_⟩
  filter_upwards [hd] with x hx
  refine ⟨count K W x 0 d,fun n => ?_⟩
  have h := hx (-(n:ℝ)) 0
  rw [show -(n:ℝ) - d = -((n+d:ℕ):ℝ) by push_cast; ring,zero_add,
    H.count_split hW x (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg d),add_comm] at h
  exact h

/-- The all-translation ergodic shear law: forward AND backward normalized intercept counts
select the same deterministic angular intensity, and give the correct length on all real
macroscopic intervals. No ergodicity of vertical integer translations is needed. -/
theorem ae_rect_rate {W : Set A} (hW : MeasurableSet W) : ∀ᵐ x ∂P, ∀ a b : ℝ, a ≤ b →
    Tendsto (fun n : ℕ => (K x).real (W ×ˢ Ico (a*n) (b*n)) / n) atTop
      (𝓝 ((angular P K).real W * (b-a))) := by
  filter_upwards [H.plus_rate hW,H.minus_rate hW] with x hplus hminus
  let F := fun v : ℝ => if 0 ≤ v then count K W x 0 v else -count K W x v 0
  have reach (v : ℝ) : Tendsto (fun n : ℕ => F (v*n) / n) atTop (𝓝 ((angular P K).real W * v)) := by
    rcases le_or_gt 0 v with h | h
    · exact (dilate_nonneg (f:=fun r => count K W x 0 r) (fun _ _ h => H.count_mono W x le_rfl h) hplus h).congr
        fun n => by simp [F,mul_nonneg h (Nat.cast_nonneg n)]
    · have hm : Monotone (fun r : ℝ => count K W x (-r) 0) := fun _ _ hu => H.count_mono W x (neg_le_neg hu) le_rfl
      have hh := (dilate_nonneg hm hminus (neg_nonneg.mpr h.le)).neg
      rw [mul_neg,neg_neg] at hh
      refine hh.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      simp [F,not_le.mpr (mul_neg_of_neg_of_pos h hn'),neg_mul,neg_div]
  have diff (u v : ℝ) (huv : u ≤ v) : count K W x u v = F v - F u := by
    dsimp only [F]
    split_ifs with hv hu hu
    · linarith [H.count_split hW x hu huv]
    · linarith [H.count_split hW x (le_of_not_ge hu) hv]
    · exact (hv (hu.trans huv)).elim
    · linarith [H.count_split hW x huv (le_of_not_ge hv)]
  intro a b hab
  have ht := (reach b).sub (reach a)
  rw [← mul_sub] at ht
  refine ht.congr fun n => ?_
  change _ = count K W x (a*n) (b*n) / n
  rw [diff _ _ (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)),sub_div]

end Law
end Process
end Erdos101.StripErgodic
